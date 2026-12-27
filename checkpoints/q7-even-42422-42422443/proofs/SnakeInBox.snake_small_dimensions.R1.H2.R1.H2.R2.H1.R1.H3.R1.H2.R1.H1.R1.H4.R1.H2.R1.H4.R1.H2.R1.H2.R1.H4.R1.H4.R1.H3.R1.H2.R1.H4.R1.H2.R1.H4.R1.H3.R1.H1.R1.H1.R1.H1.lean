import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s31003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 8560181053094384680996) (lf 57349)) (node (lf 15503646887) (lf 15033630816) (lf 15503646887) (lf 15503646887)) (node (lf 16040714443) (lf 1004393985495842824) (lf 16040714443) (lf 16040714443)) (node (lf 16846315699) (lf 630578715964833800) (lf 16846315699) (lf 16846315699))) (node (node (lf 1188959098322862084) (lf 89620399390736) (lf 8560235103986494619698) (lf 1188959098322862084)) (node (lf 1482805) (lf 1008926173499752538) (lf 1482805) (lf 1482805)) (node (lf 16846119115) (lf 105014769303572) (lf 16846119115) (lf 16846119115)) (node (lf 8255332443) (lf 7453331357280361742344) (lf 8255332443) (lf 8255332443))) (node (node (lf 10805715085) (lf 13087703092) (lf 9003056058540317540434) (lf 10805715085)) (node (lf 138001260109995) (lf 123157785346106) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 1004400584578973734) (lf 15906709733) (lf 15906709733)) (node (lf 17249050873) (lf 945832893065134092) (lf 17249050873) (lf 17249050873))) (node (node (lf 12684861595) (lf 1135024766928781398) (lf 12684861595) (lf 12684861595)) (node (lf 13490495621) (lf 1117002670965456950) (lf 13490495621) (lf 13490495621)) (node (lf 62129722712141) (lf 882810542942093372) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162411) (lf 134148203675668) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3514795) (lf 945847186716295206) (lf 1204359)) (node (lf 10994736874783047434250) (lf 1008905282778824756) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123159128375440) (lf 945860934235734024) (lf 123159128375440) (lf 123159128375440)) (node (lf 136905641205941) (lf 846751500763037704) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9597722763) (lf 107212853936156) (lf 1062957271447273528) (lf 9597722763)) (node (lf 64325255864341) (lf 138548935098396) (lf 64325255864341) (lf 64325255864341)) (node (lf 794719) (lf 122609103093780) (lf 794719) (lf 794719)) (node (lf 14020102025499227553852) (lf 8707809033486695284744) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14161436819) (lf 15033983072) (lf 14161436819) (lf 14161436819)) (node (lf 68723570810909) (lf 15034024032) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040927463) (lf 1098969576328912934) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 7453376395475658784780) (lf 3318163) (lf 3318163))) (node (node (lf 1269911) (lf 95667175669776) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 1008923977697722454) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 945863686705791044) (lf 7584211023) (lf 7584211023)) (node (lf 3522871) (lf 1098987168514752532) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 882798990016839722) (lf 4630618117)) (node (lf 91277957943849737030778894) (lf 1135009370880311354) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728709) (lf 1004392886252634124) (lf 1728709) (lf 1728709)) (node (lf 16712130791) (lf 8560027915313891016712) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797105876965343236) (lf 13423108248) (lf 1099008059235991608) (lf 9887797105876965343236)) (node (lf 30239992635415) (lf 1135017067730141212) (lf 30239992635415) (lf 30239992635415)) (node (lf 876647) (lf 860285396368900132) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 1098955282677137420) (lf 1056863) (lf 1056863))) (node (node (lf 14429642899) (lf 107214866579514) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 123159932829786) (lf 1564735) (lf 1564735)) (node (lf 1621361844068098150) (lf 882810542271004722) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293453) (lf 846766893925957652) (lf 3293453) (lf 3293453))) (node (node (lf 12953329817) (lf 8855247882485865283600) (lf 12953329817) (lf 12953329817)) (node (lf 1044945627757707400) (lf 1135026961187029068) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13577380161132323242088) (lf 1044943978019749958) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195205) (lf 6567806592340562624548) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 1062947375842525234) (lf 2617434119)) (node (lf 32439284441139) (lf 138551888117884) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951382) (lf 909832137485139980) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 7305712368694143107080) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222795) (lf 13087506460) (lf 7453376426261984362564) (lf 11745222795)) (node (lf 66524816023607) (lf 100067638165556) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925315) (lf 1004413778584485924) (lf 1925315) (lf 1925315)) (node (lf 2023647) (lf 8560036924712169029644) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 117660831105100) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 900819993112264756) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 108864469516344) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 97860293378068) (lf 3359007) (lf 3359007))) (node (node (lf 1315106070263537698) (lf 864776900563173404) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1053955576127045770) (lf 9298167939321234718810) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 1044950569250971730) (lf 1990771) (lf 1990771)) (node (lf 3342667) (lf 891802890870915108) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 90119) (lf 3342681) (lf 8707773020082839044132) (lf 90119)) (node (lf 15637733541) (lf 810743600639279150) (lf 15637733541) (lf 15637733541)) (node (lf 8781650092016033906830) (lf 74771019005960) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 630578718380752904) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 145136608681988) (lf 10939924496) (lf 9003074055346641010738) (lf 145136608681988)) (node (lf 64325255864371) (lf 1117015863091724384) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843419) (lf 12818251796) (lf 1843419) (lf 1843419)) (node (lf 16980599019) (lf 9002857859474782650376) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 13423345728) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443613413) (lf 1004406082137194534) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 7231970430594467725324) (lf 17249018081) (lf 17249018081))) (node (node (lf 846764701413228684) (lf 1135030264486920288) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 56630687948871) (lf 1008916280579457088) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930637) (lf 1004411581171810364) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326251) (lf 945859281344233492) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3260771) (lf 7231970444888118886438) (lf 1335435)) (node (lf 129204361715851) (lf 837769596450062390) (lf 129204361715851) (lf 129204361715851)) (node (lf 131956429357200) (lf 1044909887320743944) (lf 131956429357200) (lf 131956429357200)) (node (lf 16980549813) (lf 1044909887320129544) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476787339) (lf 1597592) (lf 1044943972181000248) (lf 11476787339)) (node (lf 64324987297813) (lf 810733699934355484) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843423) (lf 127556167467028) (lf 1843423) (lf 1843423)) (node (lf 16980599021) (lf 9003074032256896827400) (lf 16980599021) (lf 16980599021))) (node (node (lf 1243022085866012676) (lf 16912769148) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 103916399665309) (lf 13825065036) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040911047) (lf 882798991828877354) (lf 16040911047) (lf 16040911047)) (node (lf 3383707) (lf 7748542315054057996300) (lf 3383707) (lf 3383707))) (node (node (lf 1237135) (lf 13422952464) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 1008926176720978010) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 1044942872669577284) (lf 16175194347) (lf 16175194347)) (node (lf 3309881) (lf 1098989367538040852) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 7453331375972059414570) (lf 9463472261)) (node (lf 11745419407) (lf 963875883574804544) (lf 11745419407) (lf 11745419407)) (node (lf 16376283332) (lf 765688908842614796) (lf 16376283332) (lf 16376283332)) (node (lf 16577880247) (lf 6936723444023752441864) (lf 16577880247) (lf 16577880247))) (node (node (lf 79174300680324) (lf 113262785134670) (lf 8560172059089269456956) (lf 79174300680324)) (node (lf 93696104730989123407855638) (lf 8265069172313467502620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942115) (lf 122606552809508) (lf 942115) (lf 942115)) (node (lf 909407) (lf 6936714439023520940044) (lf 909407) (lf 909407))) (node (node (lf 7896026202252887867526) (lf 13422395427) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516143) (lf 138553498501216) (lf 516143) (lf 516143)) (node (lf 16712016103) (lf 1004411580500721714) (lf 16712016103) (lf 16712016103)) (node (lf 3457297) (lf 1044925280483049492) (lf 3457297) (lf 3457297))) (node (node (lf 15101075617) (lf 1117002668415320080) (lf 15101075617) (lf 15101075617)) (node (lf 50033081278475) (lf 8265105228598277226574) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723048) (lf 1062958370959122502) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342661) (lf 7748398213060121411620) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 7453367409167124955186) (lf 9597689991)) (node (lf 92487031319406406334308386) (lf 123155503644748) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 189124053827670) (lf 1044940126306500620) (lf 189124053827670) (lf 189124053827670)) (node (lf 113643749955258445950943288) (lf 8707664918298619166728) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892968591) (lf 89620667269148) (lf 8560235113882099269700) (lf 13892968591)) (node (lf 1531963) (lf 12080218164) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 1044940127917113380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445859000902036996286) (lf 8707628891700623392780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 131954482479180) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 864790089602433076) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 111057050353720) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 909824986230177812) (lf 3522847) (lf 3522847))) (node (node (lf 12148056197) (lf 1116978479696379932) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 122606687084582) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986896947) (lf 1062972121699680338) (lf 7986896947) (lf 7986896947)) (node (lf 3359055) (lf 1062939679261130788) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 9003056033251550101540) (lf 286739)) (node (lf 1351817) (lf 1008901984243941422) (lf 1351817) (lf 1351817)) (node (lf 16175079631) (lf 860290892048072712) (lf 16175079631) (lf 16175079631)) (node (lf 13724936103172250566708) (lf 7748263089678137262088) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10268844169) (lf 927831143100301328) (lf 945859281344233528) (lf 10268844169)) (node (lf 29140480991253) (lf 100066027552796) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794205) (lf 122608163454996) (lf 1794205) (lf 1794205)) (node (lf 16846250171) (lf 8560181037701221892104) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 1638595) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026781) (lf 123158187999296) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547813) (lf 1004413778718703654) (lf 16443547813) (lf 16443547813)) (node (lf 17248821441) (lf 8560136003903971360780) (lf 17248821441) (lf 17248821441))) (node (node (lf 221199) (lf 810731505474502672) (lf 221199) (lf 221199)) (node (lf 12027664488512300269574) (lf 117661166649420) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788191944845590604) (lf 1062954528037240892) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162419) (lf 891820483057057812) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7453367402570055188518) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 927841588997636150) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470512453668972421186) (lf 1098983321566609416) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147507) (lf 6272631650169745866760) (lf 8121147507) (lf 8121147507))) (node (node (lf 13624500363) (lf 100065759117347) (lf 1044946171204288568) (lf 13624500363)) (node (lf 134702859460773) (lf 9297978754052024352796) (lf 134702859460773) (lf 134702859460773)) (node (lf 1843297) (lf 129749620613140) (lf 1843297) (lf 1843297)) (node (lf 17249050813) (lf 76969572204556) (lf 17249050813) (lf 17249050813))) (node (node (lf 3691175955) (lf 1116999921649516590) (lf 3691175955) (lf 3691175955)) (node (lf 139101174472885) (lf 16643981388) (lf 139101174472885) (lf 139101174472885)) (node (lf 15503777959) (lf 1044928579018416170) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 8707809035685718540300) (lf 3211529) (lf 3211529))) (node (node (lf 2214830097) (lf 123154966773776) (lf 2214830097) (lf 2214830097)) (node (lf 110514274869385) (lf 963883575726948428) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 1098986074036666436) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 1099005860212703252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3195253) (lf 7748542331546732412970) (lf 13221601413)) (node (lf 1433745) (lf 1116998270905679936) (lf 1433745) (lf 1433745)) (node (lf 5839151127) (lf 122604942196748) (lf 5839151127) (lf 5839151127)) (node (lf 9150697582724241866934) (lf 765686707202113544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154255887) (lf 119859854901338) (lf 8707755018878469062716) (lf 3154255887)) (node (lf 135801968418967) (lf 100067235512366) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990885) (lf 882810541331480612) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 7748371178268217606156) (lf 2105583) (lf 2105583))) (node (node (lf 10268885128) (lf 117661167542358) (lf 10268885128) (lf 10268885128)) (node (lf 1564847) (lf 810743595539005486) (lf 1564847) (lf 1564847)) (node (lf 16712016101) (lf 1098976173398679602) (lf 16712016101) (lf 16712016101)) (node (lf 3195157) (lf 846767993437601812) (lf 3195157) (lf 3195157))) (node (node (lf 352291) (lf 8265069165716397735952) (lf 352291) (lf 352291)) (node (lf 99740291233316286277107722) (lf 9298140911126400680014) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974511) (lf 945866978798223434) (lf 1974511) (lf 1974511)) (node (lf 3260743) (lf 7305712384087305895972) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 9002893911361545863218) (lf 11208351879)) (node (lf 100617462112403) (lf 981897978665713742) (lf 100617462112403) (lf 100617462112403)) (node (lf 23086432352) (lf 1062926485121916940) (lf 23086432352) (lf 23086432352)) (node (lf 1153058410315284712) (lf 891787497708126216) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1224988445433233416) (lf 981891931620196380) (lf 8560199086184591867974) (lf 1224988445433233416)) (node (lf 94905178124558541550665754) (lf 102266795671606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 1062939679261450276) (lf 7047258181) (lf 7047258181)) (node (lf 8658067553) (lf 7305712370893166362636) (lf 8658067553) (lf 8658067553))) (node (node (lf 1286173) (lf 138551552344140) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 1008916279774150708) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 127556167467064) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 1098976173398310932) (lf 3260709) (lf 3260709))) (node (node (lf 30239724199943) (lf 12215058486) (lf 30239724199943) (lf 30239724199943)) (node (lf 1495254455082893324) (lf 630578720997998600) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 111830139851395719213236274) (lf 1062977068226936936) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3539279) (lf 8560136017098110894116) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 7231925408891845099558) (lf 1204357)) (node (lf 127554490237064) (lf 109963243618356) (lf 127554490237064) (lf 127554490237064)) (node (lf 15101141137) (lf 891817738707189768) (lf 15101141137) (lf 15101141137)) (node (lf 139104933028069) (lf 738665108095533064) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885787659) (lf 981891930814890000) (lf 891820483057057848) (lf 2885787659)) (node (lf 33538930286613) (lf 113260167282716) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980385949) (lf 108864469516308) (lf 16980385949) (lf 16980385949)) (node (lf 68727732084845) (lf 8560199052099731406856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 14362632278) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 1638476) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 1044957720237375526) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 7453367388276404027404) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 981868291314892816) (lf 1319063) (lf 1319063)) (node (lf 118211393167559) (lf 136352864600140) (lf 118211393167559) (lf 118211393167559)) (node (lf 138554573168874) (lf 1004411581708681284) (lf 138554573168874) (lf 138554573168874)) (node (lf 3326259) (lf 1062957271447273492) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 9003056034351061729318) (lf 2483101701)) (node (lf 25841409253391) (lf 1135007171857055798) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602707) (lf 76972189450252) (lf 14698602707) (lf 14698602707)) (node (lf 7986896951) (lf 7231862342004387381256) (lf 7986896951) (lf 7986896951))) (node (node (lf 42333143932939) (lf 107214867202106) (lf 1062964968028782648) (lf 42333143932939)) (node (lf 134153036538020) (lf 963880281889751068) (lf 134153036538020) (lf 134153036538020)) (node (lf 843877) (lf 860278799299035172) (lf 843877) (lf 843877)) (node (lf 16980484285) (lf 909804095509004300) (lf 16980484285) (lf 16980484285))) (node (node (lf 10268893319) (lf 107214463926324) (lf 10268893319) (lf 10268893319)) (node (lf 1135012671898730676) (lf 136353267253326) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 13282196226605860044900) (lf 105015306289202) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326217) (lf 9003074034455920082956) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 6641611572038928285712) (lf 6509830161) (lf 6509830161)) (node (lf 15638012101) (lf 981902372551442508) (lf 15638012101) (lf 15638012101)) (node (lf 8855513644349823500462) (lf 1004413780866187334) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506497) (lf 7231871364596804927524) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 846774590507515954) (lf 1006706695)) (node (lf 1974465) (lf 119860190445658) (lf 1974465) (lf 1974465)) (node (lf 135804116164759) (lf 882782499154460684) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147497) (lf 9002776794681489833992) (lf 8121147497) (lf 8121147497))) (node (node (lf 5301723143) (lf 131954482806896) (lf 8560235109484052758588) (lf 5301723143)) (node (lf 1107989974220062870) (lf 113261375242286) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990887) (lf 891802892548751396) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 6567788564747913576460) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 136352865214584) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 109962840342574) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175145161) (lf 107756703440952) (lf 16175145161) (lf 16175145161)) (node (lf 3391773) (lf 891806189405683732) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 10470227996) (lf 1400995) (lf 1400995)) (node (lf 129206509461643) (lf 8855446079352376918102) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974509) (lf 1062960569982378058) (lf 1974509) (lf 1974509)) (node (lf 3195211) (lf 8707664933691781955620) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 9002902918560800620594) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 981902376712224854) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12765570287405265141786) (lf 90166329114644) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140754200461544) (lf 1062924286098341896) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 9731956877) (lf 1135014318951071772) (lf 8560235117180634153034) (lf 9731956877)) (node (lf 138001394393267) (lf 136351656640566) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693605) (lf 1099000915631702052) (lf 7315693605) (lf 7315693605)) (node (lf 8658034753) (lf 846753699786588172) (lf 8658034753) (lf 8658034753))) (node (node (lf 10477894764999764770828) (lf 981902379597906006) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940561512599404548) (lf 7896134304032744914996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772246187) (lf 129757338239032) (lf 15772246187) (lf 15772246187)) (node (lf 3227943) (lf 111055640920084) (lf 3227943) (lf 3227943))) (node (node (lf 10847144907794593103878) (lf 1245260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339946054) (lf 122604673466376) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16443662515) (lf 1099005860212703327) (lf 16443662515) (lf 16443662515)) (node (lf 3277139) (lf 7453367401470543560740) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 8707755005684329529380) (lf 90117)) (node (lf 8486322024707295297670) (lf 16107372656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197967) (lf 860280996443275272) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 6051162634893771505672) (lf 16309182643) (lf 16309182643))) (node (node (lf 1188959098322862084) (lf 107212585435152) (lf 9002956961756329164850) (lf 1188959098322862084)) (node (lf 33538930286643) (lf 1117012564556841050) (lf 33538930286643) (lf 33538930286643)) (node (lf 14698504347) (lf 122606955347988) (lf 14698504347) (lf 14698504347)) (node (lf 8255332411) (lf 7748479262460251439112) (lf 8255332411) (lf 8255332411))) (node (node (lf 1187981) (lf 12215148598) (lf 9003074085033454960744) (lf 1187981)) (node (lf 7010609527555859234970) (lf 131953878499386) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 105014500982822) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 1044912086343680012) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805813389) (lf 1008926176385433690) (lf 10805813389) (lf 10805813389)) (node (lf 15369543813) (lf 900825491073138746) (lf 15369543813) (lf 15369543813)) (node (lf 68726792478797) (lf 882808887433527356) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244331) (lf 882808885621522452) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3162467) (lf 1044926379994841126) (lf 1335431)) (node (lf 10994736881380117200906) (lf 1080962876816883764) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131955221397648) (lf 945830694914506760) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712114357) (lf 891787497707831304) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403029131) (lf 1245219) (lf 1098986069003108408) (lf 10403029131)) (node (lf 33538661720085) (lf 6641611578635998052380) (lf 33538661720085) (lf 33538661720085)) (node (lf 778331) (lf 115461539381268) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 9002956938666584981512) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 945853788618670227) (lf 16107462768) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106115557187765) (lf 16107765872) (lf 106115557187765) (lf 106115557187765)) (node (lf 16577798375) (lf 1099000915765919782) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 8560181039900245147660) (lf 3326211) (lf 3326211))) (node (node (lf 1269903) (lf 98965710602256) (lf 1269903) (lf 1269903)) (node (lf 8486466157489772093634) (lf 1080981571735781462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 945863680263340100) (lf 7584210991) (lf 7584210991)) (node (lf 3178809) (lf 945866977925742612) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 891806189405798442) (lf 2483200005)) (node (lf 11745452199) (lf 109964048924736) (lf 11745452199) (lf 11745452199)) (node (lf 2007251) (lf 860278797688422412) (lf 2007251) (lf 2007251)) (node (lf 16712130775) (lf 8707601867903835865096) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887797112474035109892) (lf 13423370392) (lf 7305793462074738245692) (lf 9887797112474035109892)) (node (lf 65424633258023) (lf 1008892084881031196) (lf 65424633258023) (lf 65424633258023)) (node (lf 942183) (lf 1004400584444756004) (lf 942183) (lf 942183)) (node (lf 1007735) (lf 6125057699778824273932) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 963877535123947578) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 131956025983066) (lf 532543) (lf 532543)) (node (lf 1621361844068098148) (lf 882803389875388466) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326221) (lf 882795691481792532) (lf 3326221) (lf 3326221))) (node (node (lf 15100813465) (lf 9297969740255699828752) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 1135030259721961548) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 1044943972181205062) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 765702100364902436) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 1098976173398360114) (lf 4764917767)) (node (lf 63225878454323) (lf 113259898847308) (lf 63225878454323) (lf 63225878454323)) (node (lf 1108007568553853078) (lf 909804096918732812) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131065) (lf 7453286321284087955464) (lf 8121131065) (lf 8121131065))) (node (node (lf 13892706443) (lf 878300893853155356) (lf 8707755023276515573828) (lf 13892706443)) (node (lf 66524816023605) (lf 102266661453876) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 945860936114782244) (lf 1925283) (lf 1925283)) (node (lf 2023615) (lf 8707610877302113878028) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 119859854393420) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 9297978767246163886132) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 108858027065400) (lf 7315742763) (lf 7315742763)) (node (lf 3408159) (lf 846774590507466772) (lf 3408159) (lf 3408159))) (node (node (lf 1315106069256880132) (lf 109961633005596) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1053962173196812426) (lf 9298276025712291807322) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 1044957723190165586) (lf 7852679251) (lf 7852679251)) (node (lf 3375437) (lf 909817289648832548) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155655) (lf 3359067) (lf 8560235096289913225252) (lf 155655)) (node (lf 1368201) (lf 819750799894036526) (lf 1368201) (lf 1368201)) (node (lf 15101190345) (lf 105012487716872) (lf 15101190345) (lf 15101190345)) (node (lf 13724936103172250681396) (lf 6936606350433440595976) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10268778631) (lf 109964250185744) (lf 882808885621522488) (lf 10268778631)) (node (lf 33538661834789) (lf 1117024659184746608) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980386011) (lf 6375800852) (lf 16980386011) (lf 16980386011)) (node (lf 16980598971) (lf 7453367386077380771848) (lf 16980598971) (lf 16980598971))) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (node (lf 9224227823600260169882) (lf 12885524544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 882796792805621798) (lf 15906676933) (lf 15906676933)) (node (lf 17249018049) (lf 7305757406889440149516) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 1135043458626453624) (lf 270363) (lf 270363)) (node (lf 56630151012359) (lf 1117002671636545600) (lf 56630151012359) (lf 56630151012359)) (node (lf 110016824881924623630630988) (lf 909830485197799484) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359023) (lf 1044938474622779412) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3309923) (lf 7305757421183091310630) (lf 1597579)) (node (lf 129205167022219) (lf 864791194214334518) (lf 129205167022219) (lf 129205167022219)) (node (lf 1728595) (lf 1062954524547579912) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 1062924286098046984) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624270987) (lf 95667712540707) (lf 1062958370958917688) (lf 13624270987)) (node (lf 103915996995749) (lf 8264952078723155656732) (lf 103915996995749) (lf 103915996995749)) (node (lf 1827035) (lf 127550328922132) (lf 1827035) (lf 1827035)) (node (lf 16980598973) (lf 738667307118788620) (lf 16980598973) (lf 16980598973))) (node (node (lf 10182836931262867980292) (lf 109964250431534) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 139100906021045) (lf 14630469708) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911015) (lf 891806191083634730) (lf 16040911015) (lf 16040911015)) (node (lf 3408135) (lf 8560199054298754662412) (lf 3408135) (lf 3408135))) (node (node (lf 1564823) (lf 9664299024) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 1117012567778066522) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 1044957722250641476) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 1044950569250865172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 7453367404769078444074) (lf 11074084997)) (node (lf 16040452263) (lf 981890282084319296) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 860285394758287372) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8560036922513145774088) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771571798154) (lf 117657945423907) (lf 8707746011679214305340) (lf 85771571798154)) (node (lf 93696104730989123407757334) (lf 8265105201110486532124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106994141370981130044981282) (lf 860290893927120932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 7231862344203410636812) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 87971199107208) (lf 13423370316) (lf 87971199107208) (lf 87971199107208)) (node (lf 1581247) (lf 136355548954736) (lf 1581247) (lf 1581247)) (node (lf 15638257865) (lf 1044940128856637490) (lf 15638257865) (lf 15638257865)) (node (lf 3490065) (lf 1062939679260966932) (lf 3490065) (lf 3490065))) (node (node (lf 1335331) (lf 963849490866470928) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918146) (lf 9150548944137946316878) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200706664) (lf 1098987173548294214) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162439) (lf 801730897383931940) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 7748515314347014651954) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 136349643374668) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 23086235734) (lf 1044912086343999500) (lf 23086235734) (lf 23086235734)) (node (lf 136905775554793) (lf 9002812823478508863496) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7600842263877932630150) (lf 107212853313564) (lf 8707809066472044118084) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 131953475846196) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 1044925280483532836) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 801717703244398604) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 136347495530531) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 9298023803242437673012) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 122609103093816) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 945853783786012692) (lf 3178789) (lf 3178789))) (node (node (lf 15369412773) (lf 1134992878205894684) (lf 15369412773) (lf 15369412773)) (node (lf 59928551710733) (lf 14965792824) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255332435) (lf 1098993770618060882) (lf 8255332435) (lf 8255332435)) (node (lf 3408207) (lf 1098968476816965668) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 9003074047650059616292) (lf 77978150488493595035746308)) (node (lf 1908901) (lf 1116988375301029934) (lf 1908901) (lf 1908901)) (node (lf 15101190289) (lf 882810539452432392) (lf 15101190289) (lf 15101190289)) (node (lf 16712114419) (lf 8559919828922833928200) (lf 16712114419) (lf 16712114419))) (node (node (lf 110511187435657) (lf 927848735286345744) (lf 1044938474622779448) (lf 110511187435657)) (node (lf 64324987412517) (lf 102265050841116) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980336797) (lf 107764957872148) (lf 16980336797) (lf 16980336797)) (node (lf 16846119099) (lf 8707754990291166740488) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570224147) (lf 1335372) (lf 5570224147) (lf 5570224147)) (node (lf 68723839311931) (lf 131954281152576) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369543845) (lf 945860936248999974) (lf 15369543845) (lf 15369543845)) (node (lf 3162371) (lf 8707709956493916209164) (lf 3162371) (lf 3162371))) (node (node (lf 778255) (lf 819738704729260048) (lf 778255) (lf 778255)) (node (lf 12027736546106338197510) (lf 119860189937740) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135039063399416036) (lf 1098981670956818492) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227955) (lf 909834881834975252) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1089541) (lf 3260777) (lf 8560172046994641551398) (lf 1089541)) (node (lf 1053944578863022218) (lf 1008906382290452534) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470404365078690807826) (lf 1098953083654496264) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147495) (lf 6567779555349635563528) (lf 8121147495) (lf 8121147495))) (node (node (lf 7453250302387237781643) (lf 100065759223862) (lf 1062960569982206008) (lf 7453250302387237781643)) (node (lf 103366241173668) (lf 900822190524940316) (lf 103366241173668) (lf 103366241173668)) (node (lf 1585337444088922144) (lf 129757338238996) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980549869) (lf 846753699786293260) (lf 16980549869) (lf 16980549869))) (node (node (lf 5838659591) (lf 1135014320159031342) (lf 5838659591) (lf 5838659591)) (node (lf 139101174472861) (lf 119860592590926) (lf 139101174472861) (lf 139101174472861)) (node (lf 9076870068535266164902) (lf 1062954526829281322) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227913) (lf 9002956940865608237068) (lf 3227913) (lf 3227913))) (node (node (lf 4362346525) (lf 131951059927056) (lf 4362346525) (lf 4362346525)) (node (lf 15638012103) (lf 981897974504865868) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 1098986069003329604) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 1099008059235991572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3277173) (lf 8560199070791429079082) (lf 13221798021)) (node (lf 1974447) (lf 1135012669415194688) (lf 1974447) (lf 1974447)) (node (lf 7986667543) (lf 860290892316508172) (lf 7986667543) (lf 7986667543)) (node (lf 2039929) (lf 7305676339897124077576) (lf 2039929) (lf 2039929))) (node (node (lf 5301739535) (lf 123156242301024) (lf 7748542341442337062972) (lf 5301739535)) (node (lf 855784546461073558) (lf 102266258800686) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876163) (lf 882795693293994020) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 8560027917512914272268) (lf 2105567) (lf 2105567))) (node (node (lf 87971199107208) (lf 119860190797914) (lf 87971199107208) (lf 87971199107208)) (node (lf 1581121) (lf 8264952088618760306734) (lf 1581121) (lf 1581121)) (node (lf 15638241481) (lf 1099000916571226162) (lf 15638241481) (lf 15638241481)) (node (lf 3277077) (lf 1044926379994693652) (lf 3277077) (lf 3277077))) (node (node (lf 417827) (lf 8265105194513416765456) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 9298276019115222040654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177961) (lf 1044946171204460618) (lf 16175177961) (lf 16175177961)) (node (lf 3293511) (lf 7453286336677250744356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 7453376416366379712562) (lf 13355835527)) (node (lf 133602945179827) (lf 1008919576429985870) (lf 133602945179827) (lf 133602945179827)) (node (lf 1794139) (lf 1098983321835044876) (lf 1794139) (lf 1794139)) (node (lf 140754200477940) (lf 909801896486043656) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1224996691971784716) (lf 1008913529384468508) (lf 8707773038774536716358) (lf 1224996691971784716)) (node (lf 94905178124558541550600218) (lf 105565330604086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258149) (lf 1062972118612672548) (lf 7047258149) (lf 7047258149)) (node (lf 8658067521) (lf 8560090967907697573900) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944730714125) (lf 963883583041880142) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1008905279020564532) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 127558314950712) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 103358120001556) (lf 3309861) (lf 3309861))) (node (node (lf 56628540203047) (lf 12483493946) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495254455082844172) (lf 74771018711048) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16577896691) (lf 1062977062656868447) (lf 16577896691) (lf 16577896691)) (node (lf 3162451) (lf 8707709969688055742500) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 9002812839971183280166) (lf 1335429)) (node (lf 1400875) (lf 98966247669812) (lf 1400875) (lf 1400875)) (node (lf 16174882961) (lf 891787499385962504) (lf 16174882961) (lf 16174882961)) (node (lf 16980582645) (lf 765686706262409224) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033271307) (lf 1116999919636250640) (lf 909834881834975288) (lf 5033271307)) (node (lf 64325524332597) (lf 123155772080156) (lf 64325524332597) (lf 64325524332597)) (node (lf 2072733) (lf 108858027065364) (lf 2072733) (lf 2072733)) (node (lf 68727329366077) (lf 8707773004689676255240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (node (lf 35738221977629) (lf 13826064462) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274535) (lf 1062940778773078054) (lf 7047274535) (lf 7047274535)) (node (lf 3260675) (lf 7748515293456293724172) (lf 3260675) (lf 3260675))) (node (node (lf 1319055) (lf 1008889889079164944) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 963883583377424462) (lf 113812943986823) (lf 113812943986823)) (node (lf 138554371817700) (lf 909834889686761540) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359031) (lf 1098986069003108372) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 7231925411090868355114) (lf 4630585349)) (node (lf 61026049810471) (lf 864793393237590074) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 122604941901836) (lf 16309215443) (lf 16309215443)) (node (lf 7986798679) (lf 7305649318299359805448) (lf 7986798679) (lf 7986798679))) (node (node (lf 42333143965709) (lf 105563317338147) (lf 1098993765584617528) (lf 42333143965709)) (node (lf 1499191) (lf 981894680399265820) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 1004393987374891044) (lf 876645) (lf 876645)) (node (lf 9445872513900345131196) (lf 945832893064839180) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282175639) (lf 1135014320561684532) (lf 12282175639) (lf 12282175639)) (node (lf 1135012671898730652) (lf 119861129461846) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860044900) (lf 122607492333618) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178765) (lf 747687700647411732) (lf 3178765) (lf 3178765))) (node (node (lf 6510092321) (lf 7084360451406527102992) (lf 6510092321) (lf 6510092321)) (node (lf 13490495625) (lf 1008923970718318668) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 945864786217418822) (lf 1974385) (lf 1974385)) (node (lf 3522881) (lf 7305658340891777351716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 882803388063350834) (lf 2617319431)) (node (lf 1974417) (lf 123158725328992) (lf 1974417) (lf 1974417)) (node (lf 135804116066455) (lf 891817738975625228) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926621122665) (lf 801715504221143048) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301985295) (lf 136352529318008) (lf 9002956967253887303740) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 123156980039726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 1004411579561197604) (lf 1892547) (lf 1892547)) (node (lf 2056415) (lf 747674507715854348) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 138551888470140) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 927851486078681134) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016073) (lf 107764957872184) (lf 16712016073) (lf 16712016073)) (node (lf 3473693) (lf 909820588183601172) (lf 3473693) (lf 3473693))) (node (node (lf 1466531) (lf 810733705034629148) (lf 1466531) (lf 1466531)) (node (lf 129207314768011) (lf 9298167937122211463254) (lf 129207314768011) (lf 129207314768011)) (node (lf 17248952553) (lf 1098989372571549770) (lf 17248952553) (lf 17248952553)) (node (lf 3244363) (lf 9002812838871671652388) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7748542335944778924082) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 1008923974476496982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12765696389844703002650) (lf 122606552645652) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056315) (lf 1098953083654176776) (lf 2056315) (lf 2056315))) (node (node (lf 1187983) (lf 11678277678) (lf 8707809069770579001418) (lf 1187983)) (node (lf 103916399583387) (lf 138550679928886) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564549) (lf 860280998456541222) (lf 7852564549) (lf 7852564549)) (node (lf 8657969249) (lf 882782497342423052) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478020867438799962132) (lf 1008923977362178134) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1459221259480481796) (lf 8855446060660679245876) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 134153237332024) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260711) (lf 115454224302100) (lf 3260711) (lf 3260711))) (node (node (lf 10847144912192639614982) (lf 13825671246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339945998) (lf 860277697908342792) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 1099005867393450088) (lf 16577880275) (lf 16577880275)) (node (lf 3293523) (lf 7748515306650433257508) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 9002902910864219226148) (lf 155653)) (node (lf 1368229) (lf 16644243576) (lf 1368229) (lf 1368229)) (node (lf 16040714439) (lf 860285394489851912) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 6124949611188743929864) (lf 2007157) (lf 2007157))) (node (node (lf 145136138895364) (lf 734172510832263184) (lf 8707908135768241799218) (lf 145136138895364)) (node (lf 31339638579237) (lf 1135026963066355802) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410684874907) (lf 105015306240020) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 8560136001704948105224) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187977) (lf 12214362166) (lf 1187977) (lf 1187977)) (node (lf 9224227824150620029098) (lf 136351925076026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241477) (lf 122606687027238) (lf 15638241477) (lf 15638241477)) (node (lf 17249050817) (lf 1062926485121597452) (lf 17249050817) (lf 17249050817))) (node (node (lf 12684894365) (lf 1135026965952036954) (lf 12684894365) (lf 12684894365)) (node (lf 1026930679425286276) (lf 1117002671233892410) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930661) (lf 891817742196850748) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260715) (lf 891816085010481172) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3195235) (lf 1062940778772758566) (lf 1597575)) (node (lf 102816082649227) (lf 1116991673835913268) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429406352) (lf 1004418174752014344) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980549861) (lf 909801896485748744) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476770955) (lf 1335448) (lf 909835981346619448) (lf 11476770955)) (node (lf 64325524299813) (lf 6715425576528734748700) (lf 64325524299813) (lf 64325524299813)) (node (lf 778327) (lf 115455096930324) (lf 778327) (lf 778327)) (node (lf 16980599029) (lf 8707908112678497615880) (lf 16980599029) (lf 16980599029))) (node (node (lf 1243008891726479364) (lf 16644333688) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115557187741) (lf 16644636792) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638257863) (lf 122606955462698) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 8707754992490189996044) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 102264245534736) (lf 1564827) (lf 1564827)) (node (lf 7896134315035445444742) (lf 1117010368754810966) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 1004418178778546244) (lf 7449927727) (lf 7449927727)) (node (lf 3211577) (lf 1044946171204288532) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 909820588183715882) (lf 4630683653)) (node (lf 11745452175) (lf 105563317436480) (lf 11745452175) (lf 11745452175)) (node (lf 16443400389) (lf 1004393985764278284) (lf 16443400389) (lf 16443400389)) (node (lf 16712130743) (lf 9002749773083725561864) (lf 16712130743) (lf 16712130743))) (node (node (lf 702640716170477700) (lf 10939990092) (lf 7453367414664683094076) (lf 702640716170477700)) (node (lf 65424633159703) (lf 1134992876326453276) (lf 65424633159703) (lf 65424633159703)) (node (lf 843811) (lf 105014366765092) (lf 843811) (lf 843811)) (node (lf 1007727) (lf 6567779557548658819084) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 981891933633462330) (lf 14429642887) (lf 14429642887)) (node (lf 516155) (lf 131956428636256) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 1004410480989077554) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375377) (lf 891802890870751252) (lf 3375377) (lf 3375377))) (node (node (lf 12953329809) (lf 963880281084444688) (lf 12953329809) (lf 12953329809)) (node (lf 50033081294923) (lf 1135043453861691468) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792662171752) (lf 1044957722384859206) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260741) (lf 7305676355290286866468) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 9002857882564526833714) (lf 4765048839)) (node (lf 32439284424723) (lf 117657945423948) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 945860934504169484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034793) (lf 7748434226463977652232) (lf 8658034793) (lf 8658034793))) (node (node (lf 11745222791) (lf 109964250284060) (lf 7748542345840383574084) (lf 11745222791)) (node (lf 1405189058262908980) (lf 105565196386356) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1990851) (lf 945846088077295652) (lf 1990851) (lf 1990851)) (node (lf 1958111) (lf 9002758782482003574796) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 123151745384483) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 9297996781644673400884) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 122608834625592) (lf 8255266891) (lf 8255266891)) (node (lf 3473695) (lf 882803388063301652) (lf 3473695) (lf 3473695))) (node (node (lf 10773348927598900822020) (lf 981870490875019292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478159274122) (lf 14965792788) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 1062964973599031378) (lf 7852679219) (lf 7852679219)) (node (lf 3391821) (lf 945846087204667428) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286727) (lf 3391835) (lf 8707809048879858073636) (lf 286727)) (node (lf 1908903) (lf 864786796167823406) (lf 1908903) (lf 1908903)) (node (lf 16174932169) (lf 74773166489608) (lf 16174932169) (lf 16174932169)) (node (lf 13724918087124272316468) (lf 7231754255613330292744) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13490004103) (lf 89619861962768) (lf 891816085010481208) (lf 13490004103)) (node (lf 33538661834773) (lf 1135043455740772472) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101288605) (lf 14965735444) (lf 15101288605) (lf 15101288605)) (node (lf 16846315707) (lf 8560172030501967134728) (lf 16846315707) (lf 16846315707))) (node (node (lf 1812111379) (lf 13087801408) (lf 1812111379) (lf 1812111379)) (node (lf 1548349) (lf 113262583201856) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 1004410480183771174) (lf 15906676901) (lf 15906676901)) (node (lf 17248952545) (lf 7453331359479384997900) (lf 17248952545) (lf 17248952545))) (node (node (lf 270351) (lf 702645114417414160) (lf 270351) (lf 270351)) (node (lf 56630687883271) (lf 1135017070146060352) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314408036) (lf 945860937725395004) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457327) (lf 1062952873400696852) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3342691) (lf 8560136018197622521894) (lf 1335443)) (node (lf 837765199679471754) (lf 109963377836086) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63227757748243) (lf 1062924286098661384) (lf 63227757748243) (lf 63227757748243)) (node (lf 9298276040563618513076) (lf 1098953083653881864) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11476885643) (lf 107214061895726) (lf 1098987168514752568) (lf 11476885643)) (node (lf 134702859460787) (lf 8855247889082935050268) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827031) (lf 127558314950676) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 747674506507747340) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1243022086335799300) (lf 107214061273134) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 139100906021021) (lf 15033172044) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 909832139498405930) (lf 16577781959) (lf 16577781959)) (node (lf 3457287) (lf 8707773006888699510796) (lf 3457287) (lf 3457287))) (node (node (lf 1826967) (lf 113259361976336) (lf 1826967) (lf 1826967)) (node (lf 13490512069) (lf 1117015866312949856) (lf 13490512069) (lf 13490512069)) (node (lf 16175194319) (lf 1062957277017636932) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 1098993765584617492) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3424627) (lf 8560172049193664806954) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 1008911879848591424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151175) (lf 105012756152332) (lf 5839151175) (lf 5839151175)) (node (lf 16577781943) (lf 9002758780282980319240) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771370446980) (lf 117658684162134) (lf 7453376421863937851452) (lf 85771370446980)) (node (lf 93696104730988573316399126) (lf 8855419025868775440412) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892581) (lf 846766896274964516) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 7305649320498383061004) (lf 2105595) (lf 2105595))) (node (node (lf 87971199107208) (lf 113263121031246) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564859) (lf 138554572243056) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 1098976173398417458) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522833) (lf 1098968476816801812) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 1008885487811264528) (lf 303139) (lf 303139)) (node (lf 99739700883462732043010058) (lf 8265123242996786741326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194349) (lf 1098987168514957382) (lf 16175194349) (lf 16175194349)) (node (lf 3211591) (lf 6936777502612443775012) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 8560172053591711318066) (lf 11208302727)) (node (lf 92487031319405306755432466) (lf 138548666662988) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 189124053827670) (lf 1044957718492545036) (lf 189124053827670) (lf 189124053827670)) (node (lf 141303956283625) (lf 846751500763332616) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187857) (lf 927848736091652124) (lf 8707908145663846449220) (lf 1187857)) (node (lf 32439015923739) (lf 136351522422836) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 1044957720103157796) (lf 7315726437) (lf 7315726437)) (node (lf 8658067577) (lf 6936777489418304241676) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 136352529055820) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 109963242995764) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 115461539381304) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 1044932977064558612) (lf 3195173) (lf 3195173))) (node (node (lf 1026919682161262724) (lf 11678187566) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551661581) (lf 107764958093380) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 1098993765584724050) (lf 8255332403) (lf 8255332403)) (node (lf 3457359) (lf 7231970443788607258660) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7453250308979743342630) (lf 1106053)) (node (lf 15637717129) (lf 819754098428919860) (lf 15637717129) (lf 15637717129)) (node (lf 16174932113) (lf 882780300131205128) (lf 16174932113) (lf 16174932113)) (node (lf 16980549875) (lf 8707493781512778776584) (lf 16980549875) (lf 16980549875))) (node (node (lf 13490135177) (lf 963877532305375248) (lf 1062952873400696888) (lf 13490135177)) (node (lf 64324987412501) (lf 105563585773596) (lf 64324987412501) (lf 64324987412501)) (node (lf 2072801) (lf 107758515421204) (lf 2072801) (lf 2072801)) (node (lf 9298289549712696230074) (lf 9002902895471056437256) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570256915) (lf 1597516) (lf 5570256915) (lf 5570256915)) (node (lf 33539064504349) (lf 136352327729216) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074085041038983332) (lf 1004418176765280294) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3187075) (lf 9002857861673805905932) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 864774701003046928) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 123158724870220) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399416036) (lf 891820491177246788) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277107) (lf 945863679390810132) (lf 3277107) (lf 3277107)))) (node (node (node (lf 872488965) (lf 3309929) (lf 8707745999584586399782) (lf 872488965)) (node (lf 8633913991695749628042) (lf 1080963976328511542) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512451469747699730) (lf 1099000913752653832) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 738665109437841416) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 107214598766646) (lf 1098989367538040888) (lf 1155085)) (node (lf 134153036538034) (lf 900825489059872796) (lf 134153036538034) (lf 134153036538034)) (node (lf 2105569) (lf 134153237331988) (lf 2105569) (lf 2105569)) (node (lf 139104664527037) (lf 882782497342128140) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838921751) (lf 878304193998700596) (lf 5838921751) (lf 5838921751)) (node (lf 139100905971869) (lf 123159127523406) (lf 139100905971869) (lf 139100905971869)) (node (lf 1908841) (lf 1098983323848310826) (lf 1908841) (lf 1908841)) (node (lf 3260681) (lf 8707908114877520871436) (lf 3260681) (lf 3260681))) (node (node (lf 6509830173) (lf 136349106503696) (lf 6509830173) (lf 6509830173)) (node (lf 13490512009) (lf 1008919572671742028) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 1099000917779185732) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 747687701855387684) (lf 3408193) (lf 3408193)))) (node (node (node (lf 882795696314450053) (lf 3309941) (lf 8707773023381373927466) (lf 882795696314450053)) (node (lf 16174669969) (lf 13423018060) (lf 16174669969) (lf 16174669969)) (node (lf 103367511432038389123694614) (lf 846753702135431180) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440393833) (lf 7453250292487068925960) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301723147) (lf 123158389784672) (lf 8560199080687033729084) (lf 5301723147)) (node (lf 1107989974220161190) (lf 105564793733166) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876131) (lf 1004410480049553444) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 8707601870102859120652) (lf 2105535) (lf 2105535))) (node (node (lf 10738671752) (lf 123158725681248) (lf 10738671752) (lf 10738671752)) (node (lf 11806492703664705601592) (lf 9297978763947629002798) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136905372803273) (lf 105015977410616) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293461) (lf 1098969576328445972) (lf 3293461) (lf 3293461))) (node (node (lf 1351843) (lf 8265123208911926280208) (lf 1351843) (lf 1351843)) (node (lf 129207314800843) (lf 8265123247394833252438) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177961) (lf 1044957722653294666) (lf 16175177961) (lf 16175177961)) (node (lf 3342663) (lf 7748434241857140441124) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 7748524321546269409330) (lf 11208417415)) (node (lf 133603213615283) (lf 1117005967487074382) (lf 133603213615283) (lf 133603213615283)) (node (lf 67626072694859) (lf 1098955282677751820) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905708437736) (lf 945830694041878536) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1224996691971784712) (lf 1080971123422527516) (lf 8560235114981610897478) (lf 1224996691971784712)) (node (lf 103916399648939) (lf 13423263798) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 1098983323445657636) (lf 7852630117) (lf 7852630117)) (node (lf 8658034801) (lf 8707664920497642422284) (lf 8658034801) (lf 8658034801))) (node (node (lf 18143888187405) (lf 1117005970372755534) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221259950268482) (lf 1080962874132234292) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16846250187) (lf 129755190755384) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 107756703383572) (lf 3326245) (lf 3326245))) (node (node (lf 56628003266567) (lf 12886147136) (lf 56628003266567) (lf 56628003266567)) (node (lf 1695823) (lf 105012487421960) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1062977070374420584) (lf 16846332147) (lf 16846332147)) (node (lf 3195219) (lf 9002857874867945439268) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 846767993437749286) (lf 1597573)) (node (lf 32438747488267) (lf 927840489486008372) (lf 32438747488267) (lf 32438747488267)) (node (lf 16175079569) (lf 1004411577682149384) (lf 16175079569) (lf 16175079569)) (node (lf 139104933028021) (lf 801715503818244104) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2885902347) (lf 1134996725959720976) (lf 945863679390810168) (lf 2885902347)) (node (lf 31339638464533) (lf 131951865233436) (lf 31339638464533) (lf 31339638464533)) (node (lf 138553499271324) (lf 122608834625556) (lf 138553499271324) (lf 138553499271324)) (node (lf 14020102025499227619436) (lf 9002920909869565952008) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12013756563) (lf 14631067738) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311925) (lf 14362935382) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986798631) (lf 1062972118746890278) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 8560172032700990390284) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 1116976280136253456) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 981897981886939214) (lf 127008023060679) (lf 127008023060679)) (node (lf 138554573168868) (lf 909834883244310596) (lf 138554573168868) (lf 138554573168868)) (node (lf 3424567) (lf 909835981346619412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 7453286339975785627690) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 109963646271546) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134419) (lf 860277698176778252) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 7453223270889304653832) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887580933094851559428) (lf 105564056256576) (lf 1062977062656868408) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 1008916278163537948) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 860280998322323492) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 1044912086343385100) (lf 1056891) (lf 1056891))) (node (node (lf 14429659287) (lf 107214598144054) (lf 14429659287) (lf 14429659287)) (node (lf 1135011022429913244) (lf 123159664394326) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1621357445551800420) (lf 860290894866645042) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195149) (lf 801730896981164052) (lf 3195149) (lf 3195149))) (node (node (lf 10805813401) (lf 810727102864588816) (lf 10805813401) (lf 10805813401)) (node (lf 128106595131529) (lf 1117010363385823308) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946281) (lf 945864779774967878) (lf 62129856946281) (lf 62129856946281)) (node (lf 3547567) (lf 7748380198661611896868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 891810587452309554) (lf 4764803079)) (node (lf 131954281660560) (lf 131954818351216) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553951430) (lf 891789698409218060) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034805) (lf 6936777487219280986120) (lf 8658034805) (lf 8658034805))) (node (node (lf 9731956871) (lf 138551552573564) (lf 8707908141265799938108) (lf 9731956871)) (node (lf 35737953558581) (lf 131953073193006) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892515) (lf 909832139095752740) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 6936723446222775697420) (lf 2056383) (lf 2056383))) (node (node (lf 3959644179) (lf 113254932774947) (lf 3959644179) (lf 3959644179)) (node (lf 17248559293) (lf 1117002670428586030) (lf 17248559293) (lf 17248559293)) (node (lf 9150666052579048063176) (lf 107758515421240) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490077) (lf 945849385739436052) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 819740904289386524) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 8855446081551400173658) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974505) (lf 1098989367538212938) (lf 1974505) (lf 1974505)) (node (lf 3260747) (lf 846766893926121508) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 3539327) (lf 8560199075189475590194) (lf 1122313)) (node (lf 8929061900174174208146) (lf 1080981568514555990) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12765696389844702937114) (lf 105014500835348) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615707) (lf 7231970428395444469768) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940489) (lf 12080930868) (lf 8707908148962381332554) (lf 9731940489)) (node (lf 138001394393259) (lf 105565599039546) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564517) (lf 1004396186532397094) (lf 7852564517) (lf 7852564517)) (node (lf 8657969217) (lf 891789696731381772) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478020867438799962124) (lf 1080981571400237142) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953940561512599404548) (lf 900825490804703286) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941613) (lf 134148203995192) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 127550328602644) (lf 3309863) (lf 3309863))) (node (node (lf 12282355879) (lf 14362542166) (lf 12282355879) (lf 12282355879)) (node (lf 12322920488879339913230) (lf 738665112055087112) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 1099008064269221996) (lf 16577880243) (lf 16577880243)) (node (lf 3342675) (lf 8560172045895129923620) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 286725) (lf 3293529) (lf 8560199067492894195748) (lf 286725)) (node (lf 11208532105) (lf 16912679036) (lf 11208532105) (lf 11208532105)) (node (lf 13893165199) (lf 1004400582565707784) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 6567671468958578475016) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 145136608681990) (lf 878287698908119056) (lf 9003056040948131495986) (lf 145136608681990)) (node (lf 31339638579221) (lf 1080987066072694880) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 122607492284436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 8707709954294892953608) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319057) (lf 12483584058) (lf 1319057) (lf 1319057)) (node (lf 9224227824150620029082) (lf 138550948364346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241445) (lf 860290894061338662) (lf 15638241445) (lf 15638241445)) (node (lf 17249018097) (lf 1098955282677432332) (lf 17249018097) (lf 17249018097))) (node (node (lf 12684861581) (lf 1117015860944044067) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 1135017069743407162) (lf 1630279) (lf 1630279)) (node (lf 62129722662989) (lf 891816086688284732) (lf 62129722662989) (lf 62129722662989)) (node (lf 3309867) (lf 909830483788398612) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3228003) (lf 1098969576328593446) (lf 1204363)) (node (lf 129205167055019) (lf 1135006072345428020) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080987069697294480) (lf 1044940126038065160) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 139104664461493) (lf 945830694041583624) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624254603) (lf 1245251) (lf 945864778902454328) (lf 13624254603)) (node (lf 64325524299797) (lf 7084360458003596869660) (lf 64325524299797) (lf 64325524299797)) (node (lf 778319) (lf 122609640030228) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 9003056017858387312648) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1243022086335799314) (lf 16644595832) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 139101174472891) (lf 16913072252) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638257831) (lf 882810541734133802) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 9002902897670079692812) (lf 3482023) (lf 3482023))) (node (node (lf 1826971) (lf 105562780467216) (lf 1826971) (lf 1826971)) (node (lf 8486430125394151096454) (lf 1135024767264325718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 1044942878508122180) (lf 7449731119) (lf 7449731119)) (node (lf 3277113) (lf 1062960569982205972) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 945849385739550762) (lf 4630814725)) (node (lf 16040452267) (lf 927847086555775040) (lf 16040452267) (lf 16040452267)) (node (lf 2007237) (lf 860280996711710732) (lf 2007237) (lf 2007237)) (node (lf 16577880279) (lf 747672308692598792) (lf 16577880279) (lf 16577880279))) (node (node (lf 702640716170477700) (lf 13087473740) (lf 7748515319844572790844) (lf 702640716170477700)) (node (lf 93694038668630720082395158) (lf 7896134290838605381660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942187) (lf 90166329278500) (lf 942187) (lf 942187)) (node (lf 1007711) (lf 738667308461096972) (lf 1007711) (lf 1007711))) (node (node (lf 14429905047) (lf 1008913531397734458) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 136354475212896) (lf 516151) (lf 516151)) (node (lf 136904835915977) (lf 891817741525762098) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408145) (lf 945846087204503572) (lf 3408145) (lf 3408145))) (node (node (lf 15100813457) (lf 981894679593959440) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 8043744299713359953998) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200723052) (lf 1062958376529264710) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293509) (lf 7453250307880231714852) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79187223900077411688054791) (lf 3391869) (lf 7305793456577180106802) (lf 79187223900077411688054791)) (node (lf 92484965266054652776169490) (lf 119856968712268) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8120967255) (lf 945832893937762316) (lf 8120967255) (lf 8120967255)) (node (lf 8121032761) (lf 8560090965708674318344) (lf 8121032761) (lf 8121032761))) (node (node (lf 13892706439) (lf 85767007526940) (lf 8560199085085080240196) (lf 13892706439)) (node (lf 1405189058732695604) (lf 13423247412) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1990819) (lf 1004418176631062564) (lf 1990819) (lf 1990819)) (node (lf 1958079) (lf 7453250294686092181516) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 123158389325900) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 900825490670485556) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 111063492804664) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 891810587452260372) (lf 3490079) (lf 3490079))) (node (node (lf 10773348927598900822020) (lf 1008892088639291420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710789) (lf 122606552866852) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986896979) (lf 1062964968028889170) (lf 7986896979) (lf 7986896979)) (node (lf 3457357) (lf 1044925280483213348) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 8707908128071660404772) (lf 155659)) (node (lf 15637733513) (lf 963865987970154542) (lf 15637733513) (lf 15637733513)) (node (lf 13893181585) (lf 122604673761288) (lf 13893181585) (lf 13893181585)) (node (lf 13724936101522781798452) (lf 7453115184498247565320) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268778629) (lf 107212048007184) (lf 909830483788398648) (lf 10268778629)) (node (lf 64325524299827) (lf 98966515908636) (lf 64325524299827) (lf 64325524299827)) (node (lf 2072795) (lf 105015977410580) (lf 2072795) (lf 2072795)) (node (lf 16846250203) (lf 8707745983091911983112) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 1638563) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026805) (lf 119859653066816) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 1004411579695415334) (lf 16443547845) (lf 16443547845)) (node (lf 17248952513) (lf 7748479264659274694668) (lf 17248952513) (lf 17248952513))) (node (node (lf 778273) (lf 10201726992) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 1135012667535753280) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429734148749317144652) (lf 1044940129527726140) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506479) (lf 1098981670956531732) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3178857) (lf 9002857875967457067046) (lf 1597587)) (node (lf 1053944579064422562) (lf 100065759297590) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63228026183699) (lf 1098953083654234120) (lf 63228026183699) (lf 63228026183699)) (node (lf 2023543) (lf 6125057697579801018376) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 107214464548916) (lf 945866977925742648) (lf 13624369291)) (node (lf 134702322573477) (lf 7084369465202851627036) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827023) (lf 129755190755348) (lf 1827023) (lf 1827023)) (node (lf 17249050861) (lf 801717702841499660) (lf 17249050861) (lf 17249050861))) (node (node (lf 1237015) (lf 963877534318641198) (lf 1237015) (lf 1237015)) (node (lf 106115557138589) (lf 16107044940) (lf 106115557138589) (lf 106115557138589)) (node (lf 16577781927) (lf 1044940128319766570) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 8560235083095773691916) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627507527822) (lf 119856431841296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128106595147973) (lf 1135043458961997944) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 1062957271447494724) (lf 16040943823) (lf 16040943823)) (node (lf 3506491) (lf 1062977062656868372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3178869) (lf 7453376411968333201450) (lf 11074117765)) (node (lf 1581231) (lf 1080969473886650432) (lf 1581231) (lf 1581231)) (node (lf 7986667603) (lf 76972189745164) (lf 7986667603) (lf 7986667603)) (node (lf 16577650871) (lf 6567806576947399835656) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771571798148) (lf 117660831645782) (lf 8560181066288524214332) (lf 85771571798148)) (node (lf 100617327796375) (lf 98967723868206) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 1004406082002976804) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 7453223273088327909388) (lf 2105591) (lf 2105591))) (node (node (lf 10738671766) (lf 117661166649379) (lf 10738671766) (lf 10738671766)) (node (lf 1564855) (lf 138555109113976) (lf 1564855) (lf 1564855)) (node (lf 136904835899593) (lf 1098983324385181746) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178773) (lf 91263223513108) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 7896134284241535614992) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 8855419053356566134862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194345) (lf 1099000917913403462) (lf 16175194345) (lf 16175194345)) (node (lf 3227975) (lf 7231925407792333471780) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 8707746006181656166450) (lf 13355786375)) (node (lf 102816619602099) (lf 963883580156198990) (lf 102816619602099) (lf 102816619602099)) (node (lf 23086432342) (lf 1062954524816015372) (lf 23086432342) (lf 23086432342)) (node (lf 1153058410315284712) (lf 882780298319167496) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10035172900632860393480) (lf 963877533110681628) (lf 9003056050843736145988) (lf 10035172900632860393480)) (node (lf 67623924949035) (lf 138550545711156) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 1062954526426628132) (lf 7852597349) (lf 7852597349)) (node (lf 8658067569) (lf 7231925394598193938444) (lf 8658067569) (lf 8658067569))) (node (node (lf 8043618171440365453450) (lf 138546787221539) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 963880283500363828) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 122609640030264) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 1062947375842476052) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 12080840756) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 860264503768612872) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7718199347) (lf 1099000918718709842) (lf 7718199347) (lf 7718199347)) (node (lf 3490127) (lf 7305757420083579682852) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 6936777503711955402790) (lf 1138821)) (node (lf 1908873) (lf 864790094702706740) (lf 1908873) (lf 1908873)) (node (lf 16175079625) (lf 1004410478170505224) (lf 16175079625) (lf 16175079625)) (node (lf 16443662517) (lf 9002641686692668473352) (lf 16443662517) (lf 16443662517))) (node (node (lf 7379382255801213173892) (lf 981874338628845584) (lf 1098981670956531768) (lf 7379382255801213173892)) (node (lf 33538930286629) (lf 13423050780) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843357) (lf 122608700391444) (lf 1843357) (lf 1843357)) (node (lf 2072701) (lf 7748542312855034740744) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 13825761358) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860085) (lf 138551351017536) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 1044940128051331110) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 7305793435686459179020) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 963853892805378064) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 131954818023500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957302051044) (lf 891820484734795844) (lf 131957302051044) (lf 131957302051044)) (node (lf 3309875) (lf 1044942872669356052) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 8707908129171172032550) (lf 1409359877)) (node (lf 1433647) (lf 1116992773347541046) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 105012755857420) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 6936714436824497684488) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944059559947) (lf 102264782479418) (lf 1044950569250865208) (lf 15944059559947)) (node (lf 134152566751396) (lf 864776895462899740) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843361) (lf 134155384815636) (lf 1843361) (lf 1843361)) (node (lf 16980549821) (lf 891789696731086860) (lf 16980549821) (lf 16980549821))) (node (node (lf 10268893331) (lf 98966985867316) (lf 10268893331) (lf 10268893331)) (node (lf 864795044787683484) (lf 131955220676686) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 66528037642343) (lf 1098971775352168490) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293449) (lf 9003056020057410568204) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 138548129792016) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147913) (lf 1135020364117164108) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040714415) (lf 909835982755938374) (lf 16040714415) (lf 16040714415)) (node (lf 3473729) (lf 6936723459416915230756) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3342709) (lf 9002920928561263624234) (lf 1105927)) (node (lf 1581201) (lf 117661167190102) (lf 1581201) (lf 1581201)) (node (lf 135804116164807) (lf 882810539720867852) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147509) (lf 8707628889501600137224) (lf 8121147509) (lf 8121147509))) (node (node (lf 3154239495) (lf 131952335323248) (lf 8707773033276978577468) (lf 3154239495)) (node (lf 1107989974220161174) (lf 13423198254) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925351) (lf 891817740586237988) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 9002749775282748817420) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 131954818703472) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 9298023799943902789678) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712081641) (lf 122608163455032) (lf 16712081641) (lf 16712081641)) (node (lf 3326229) (lf 93462246801428) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 8855419019271705673744) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 9150566962934502342742) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952557) (lf 1062960575552520266) (lf 17248952557) (lf 17248952557)) (node (lf 3162443) (lf 8560090981101837107236) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 8560181060790966075442) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 1135020365996589134) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 50033349713947) (lf 105014366601236) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754200477928) (lf 1044909887320424456) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1224996691971768328) (lf 1116999920441557020) (lf 9003056051943247773766) (lf 1224996691971768328)) (node (lf 103916399648923) (lf 131953610063926) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693637) (lf 1098968476817285156) (lf 7315693637) (lf 7315693637)) (node (lf 8658034785) (lf 9002812825677532119052) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537050976269) (lf 1135020368882270286) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459208065340948484) (lf 1135006070465986612) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16846250155) (lf 129749620613176) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 108856349229076) (lf 3162407) (lf 3162407))) (node (node (lf 56628540137479) (lf 1638552) (lf 56628540137479) (lf 56628540137479)) (node (lf 61028197556295) (lf 74773166194696) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 1099005865245966440) (lf 16443662547) (lf 16443662547)) (node (lf 3227987) (lf 7305793448880598712356) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 882796790993584166) (lf 1138823)) (node (lf 58827831894059) (lf 963869286505037876) (lf 58827831894059) (lf 58827831894059)) (node (lf 131956429406408) (lf 909832137216704520) (lf 131956429406408) (lf 131956429406408)) (node (lf 16712114405) (lf 74770548949000) (lf 16712114405) (lf 16712114405))) (node (node (lf 5033517067) (lf 1135014318145765392) (lf 1044942872669356088) (lf 5033517067)) (node (lf 64325255864357) (lf 136349911810076) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826911) (lf 111057050353684) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619388) (lf 8560235080896750436360) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14161240211) (lf 15033720928) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 14631370842) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 1098983323579875366) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 8707745985290935238668) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 8264843985735028801552) (lf 1826977) (lf 1826977)) (node (lf 118210990497927) (lf 981902379933450326) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 1004413780731969604) (lf 1957999) (lf 1957999)) (node (lf 3506487) (lf 1044943972181000212) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 9002812842170206535722) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 1116994972370796602) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 738667311078342668) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 7748371176069194350600) (lf 16712130803) (lf 16712130803))) (node (node (lf 81000833945388945089052676) (lf 107215269855296) (lf 1099005860212703288) (lf 81000833945388945089052676)) (node (lf 31339772698647) (lf 1117002669220626460) (lf 31339772698647) (lf 31339772698647)) (node (lf 827459) (lf 765702102982148132) (lf 827459) (lf 827459)) (node (lf 1056879) (lf 1062926485121302540) (lf 1056879) (lf 1056879))) (node (node (lf 12282159251) (lf 963877534855512118) (lf 12282159251) (lf 12282159251)) (node (lf 1135012671898681500) (lf 131955757547606) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1621361843598311524) (lf 882803388063408178) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244301) (lf 90163711868948) (lf 3244301) (lf 3244301))) (node (node (lf 12953329821) (lf 8264952072126085890064) (lf 12953329821) (lf 12953329821)) (node (lf 15638012041) (lf 1008926169741606988) (lf 15638012041) (lf 15638012041)) (node (lf 70926084186217) (lf 1004418178912763974) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178821) (lf 8707610890496253411364) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 945853783786061874) (lf 4764852231)) (node (lf 1466419) (lf 136352864862328) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 1004411577950584844) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131113) (lf 7231925392399170682888) (lf 8121131113) (lf 8121131113))) (node (node (lf 13892722831) (lf 10940022812) (lf 9003056046445689634876) (lf 13892722831)) (node (lf 66524279136309) (lf 138550143057966) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990891) (lf 909817291058266148) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 7231871351402665394188) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 113262784528460) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151776) (lf 7084369478396991160372) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925227) (lf 122608700391480) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 1098971775351734292) (lf 3522845) (lf 3522845))) (node (node (lf 1315079680977813508) (lf 837755302798901276) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 981897982089117834) (lf 9150593986731289870426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105585) (lf 1044950575089516626) (lf 2105585) (lf 2105585)) (node (lf 3293515) (lf 882795691481956388) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1188959098322862084) (lf 1335363) (lf 9002920932959310135346) (lf 1188959098322862084)) (node (lf 8929061901273685835922) (lf 1117010365533585494) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698569931) (lf 122606686879764) (lf 14698569931) (lf 14698569931)) (node (lf 8389615675) (lf 7305757404690416893960) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940489) (lf 12080144436) (lf 9003056054142271029322) (lf 9731940489)) (node (lf 102816351084699) (lf 113262180548666) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 860285396503117862) (lf 6778560549) (lf 6778560549)) (node (lf 8657838145) (lf 909804095509299212) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361549) (lf 1117010368419266646) (lf 10537361549) (lf 10537361549)) (node (lf 15369576645) (lf 9298023804341949300790) (lf 15369576645) (lf 15369576645)) (node (lf 68727060930667) (lf 134155384815672) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326247) (lf 129749620293652) (lf 3326247) (lf 3326247))) (node (node (lf 12282290311) (lf 14630977626) (lf 12282290311) (lf 12282290311)) (node (lf 13893198023) (lf 1004392885984198664) (lf 13893198023) (lf 13893198023)) (node (lf 16846315731) (lf 1099008059235991647) (lf 16846315731) (lf 16846315731)) (node (lf 3539287) (lf 8707745998485074772004) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p31003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7a1eec36f07b90b561a782d485b30d3c16c42db869e0b6a185c34d06150c161a6830486070d34181420383ae080a119c1d9046509de0ed827684f7076c13d443f86e210fa1d4c36d07511196256846488c712b42314461895a1182169c34f05a50b5e1a782d684ff076c13f427983b609e213ec1db04f908d60ec823487570db41d543a786da0e9a1d1c36d07450e961b683a487c30dbc1f043e386de0f8a22ec4ad08b9117e256845e86bf0d2c1af44878956121a8f3c36d23cd471e0ec91c6a28f12b48a3517783b645da8a9c34f22a548060289114a3ff140c31647638ec606528fec04506f547ee09591f98f060dea8fbc11123bd47d626c862c8f3b21743ce51f38c1a47c61bd91ef8f8e21528f6c10f23bd47ae2ed8854a3d301b403c83c0a3cf01e429883aa81cb0394070803086f70d8c1bd51e5869e191409d82d68ebf1ef43af51e38d160c122d5c227060916a62d585a909d147861a7813b05a5216e42e885aa3bf0d8c02281290f060dea8eec37106d611228edcb05153d47661b7857909d12c1658a831116090c1e1a68306a3af158c04c84cb044220b43c4c7b10f1114be13f8031044a05ac184452b8a5e14ac374426b83a609aa8eac68b060d474e382835ea3a3146402e853f239f02148e6c8350e6f205439b51cb86960704198835ea25317243c5d1290f151c96068823e8a3b14742f482c3099607ec392882c86130d3418451c9869a1a2c18451c78af202c411951c5893210a20f6c1d50a220abc0f651c389e214fa2dac5b50b6213a2237c44d08dd47060e88099044546fe205849ca37b28144fe846714b546ee278837a944b28ac5128a1505c2285a8dcc6d70d9a19da8dbc6ef0d3d46d609e8460a36701041be51b1869a17d42fc8304a35f074404f8222a34f07548d3437d89ee0df238ac3ed09ee158c1b181d10132010438a47c7902a1f1a8d6c1970342054a8d5c5110c5946a60888043055245243aad13f0251176e40a87548b9f176c2e786e8a34f013c0f647838f921d5e3d887568ef3135c26c86948e93133c26886948c730d2c38881c906bd04c60dc86fb0942168c1a480d105d2205c40e8873108e1d843c588710e9221148d2823f01e603d42e385c90436146c02d8099006a158c27682230f0e1e0c40a88590e3e209c3bc8013099607ec0988639032a1b2c0ab867b061146962d1834901a208f2421c86710d2210a1abc6f306ad468e25086fb0965468627a803922c9467e27a869b0b21467627c856303a202648b4822122421daa8cdc5e5021e04a413591998f221d3a8cbc0cf0e021ba28cac36d095e12b41d55193813e08823c8c8610f2105565968589169105460a8819902a94646090843e85930d1c164518f8e621f028bec34322f90de601d8378a31b029c1ef518b90e61e2a0bcc4a1096605e43acc8190d1321a43ac4687827a054a067c6890d0e13a2065c0cb002e033a8c4c0a707c1461e0c880f2a30b056c23e5183814e0f8a8c0c5010ada165a8bfc4a1037645f425987b9103f208440f517d83760d6a8bdc68502be0bc28bcc34d0d2216a437451778c06048413d516b899645ac2c841e589e607928bac51f00ca0e528b9d107010645c63b6873190c61cc233cc103019119d633c86cf0ce945be41d876ea2db1f2c3df437586c60dd28b5c83910c2208a8b4c1cd007e079a8b3c5610b1d4576024915ca2cb07348b1c2a503cd45861b1837ca2bf07040a7515d81fe03228adc3790b2245663e1883b90b220ea8abc2a522a31a6c3074781a2a21e02390c7c70e4245563b991068e2b088c3c087150f7e0df28a9c64f028e0b5a3ebc7d722a321843df514f8fae21843b541e38082074427f81e2a29b13ec022837ca2970444095514989fa0aa40f351478c9e051c230514586d2178c0888436a2871a7c3a3c0f510ce21a43a35141825644fe3b88753907e1d4a89ec195101a21a43b1513b8cd619b4374513980a20e1289bc0a5018944d61b7857901620f82899c2b105563dc23bfc6910609001e00380050efd44c62ec912f89361662891c79110c2213a3bbd1230eed44b61b583ad07fe0e1426783e0a25712bc2db84088eff179413547258e4a1dfa3e9c8150fa544a64398840a24f21843eb47cb8e2a1f2a892c7cb2247218441747e7908e1f9a890c8610f011f663e687d8a23f04f40d747f9905e213c88e471d8e3a1fe2418c51907251c6638c8830a23b14fc2618608a22b141488a5033840a40ca3cac71d0f29446e1d68f228f9b1c643e651198cbe14fa88bc7d710c220e288ac36b07720e123efc7210fbd444e43087768f271e4c888c8590f05443e0ea81eca21b146c29f5109903a1ca642387488b3b05040a280308b33167426785988287050c09f8030827304e409b803086b30d0c1ac47278b461bec25180d1037212cc40b881d0e521c9c4058749108a11f407983eb0b8d28ae884910d05be28aa886ca5122130b8c16e8a36a167442485983ed213544261f583e9214143161f690c4a20f07340f1428f851e441c8848ff5050a4192885c66714d50a3e147829b05060a5c7ed510985120a7c7e65107a20e0a3e884828f054a3f2a884cfeb0516418a883cfdd20b20a4c84b407180e201d40d75105827605421bbc36306ed380e7019105006a00e475551059c06386401f8e009c0700dc01e80431c05) (ReplayFast.packedGroup 6 0x186c33952bd8e1219ca90dd21b06b54aee0ac867f05e10b2e31e813505954ae627f837a8ebf0c643af52b78b42171a0aac1551689440e95b90bd0cc6440a95bc65f0cce4302232c14708c94ad633e91b2a567119c52f411f82c2062208dc11f023606ba958c589169d4abe503858914054ab621c845ca55705941948188a553059418452a783fa0932946c13525194a963d687b4a4cb0294932527ba4f64582932c56f04610cb61969264a42f06ec90b522f8d0a48ba935c1b10dde02ec935516583621d2c3ae9164a54702ec0d89251221203ca950c1350c7a06543cf82c8a4d349a4079529f8a1218b294ec05b03f54a6e0da9250a53304fc16952978fda207294ac26122f54a4e3d5917aa523051c23151a9a3521a7a8d9c6f123654a3e8d484b2a51b18f4164528b902e12ca944c151011e04e40a752878e5a1fc28ebd20301e905ee07a91d702f51d7e0ac867f0ebe05f288ec13d22394a16179847d0f621eba941c71910454a0621c9146a4ff030493ec7430f9149ee29f92798e321f0293bc52d075149d63d8815b0cfa0654228847aa4e704ec0a7527180961434887525389664424929526f901a20628bed21b22f949b61ac817d0eba1ee2921d24306f549ae2c4925682c705840b18030a40f481c2e352698e521d82933c80d0fd549960b291c88e4f057c3428726907b1d0c41e52638c8e1ba2930c3c524bf169c1fd45fd8bfa1ba211ec5a70479497629f925b8e321db292cc6910611495e06885a322ad49560ac831102f948ae18f922aa4a7034407952518de212ca8c3c31f230d493e06880f30e5220748d1524d8ade08ba88fc4ad223d492e37983590d42492642987b4a48f1fbc41552358b461bf491a5237832248da922c1e724871dd43e45241a34a462c3a2523f8d0a0f1423e523d81b60ff28c3c1b3230d48ee3498486a47304ec16b520f8b42483a91bc359243603ca91ad21f246748242e352258b121bbc0ad867d078a1a84912847c8ebf1a843af886ea46305f48eb80f2a45f057c23e522d82760b628d9d1b3096548ae3798358a45316841fd52278a620ea2912c7b110d9488e8b4916f0b21172e3ab88088b8b172c35f85c4a44306d4259521f8366487637e8358a4371d2c3dc52198376461a90bc6ff06b1485638992138e9e04a2908c81f0f1d461e37f9186a41f034c1fd520d908a1722905c0a701991d660be8759096548263dd884aa40f12cc902c81f1091480e3f48744a3e7169c11f51d78e521d6a8ddc71d0f8946ce35091a990a620628cdd1a32327442407a518786b21ee440f84b2a30b1f1c3b2517f80d201ac0d751738e3e1d928b2d18702f9456e0ca882aa2af03cc2e3874d1095452627d91f2a23b0e64231487d8cfa20c243dc0d301e904c61a681308a5f076c297487983a2475a43bc36322b521d6277911c8a3b073c28e487383a6466a0bcc1b502f121c601c91728ff313bc3fc4869806e04a2433c4fd22ad218e1a1917e8b570d442d5486187da46ca42ec03b23751c961a4872486af0d0c1ab4859839a46a21bec36306f90de61b18378908f159c8c9483189464612410c365106120560219148902313f48b241e5839a0792133c1d304cd077e0e681de86b70d0c1ad423d869208f2111c1d1044508860e8822087a70d9c1e944b3894212ca1c7c365071d0e561b2839485970d1c16541fb839e07ea0fcc1cf03f108fe1a4823e879f0d9c1e742cd868e0b32163c347058d09061a4824083c307340f041e7839a079a136c1d304d909a60e9826886ab0d0c1aa47bd808a0dda21ac36908690e461b2839087270d941c9439786ca0e5a218c369086110ce1b4843288f3128c23c447d894611f21fdc4a707f51cb63de872c8f771ef43dd47a18f7a1e823a6c7bd0e99065641081948ebb20843ae47ef90421fba3d8c82110211d2e410874a80271ec400947758f621dd23a1c7b10e851ce63d887388f331ec43cc471f902a1c7a403c815100d1d0640a87408ff720543fd4723908e1c8a422c84710891fb642387ec8f1b211c3c645f190ba17c2429c86910cd2036434880c8fcb21a43f247ad90d21eb2413c873104d1cae439872a901721cc40547e990e61fa23d5c8730f551e6e439879a907f20fc4294805907e20123d3c83f0f4d1f6e42c87da8e7f216439f480390c6200a3d2c8630f491da643087688e27218438947f390c21fca365c8790d95213643e86ca905b21d4365482b90f61b2a414c8770d95209e43886ca8be321342f844cb9052132a412c8270995208e41284ca8ed3208c2654767905a132a3b2c82b099506563b381948ec31d940ca472d8ed20652395c7610329019e39580668e471cb403340138e46004a38fc71f00251c6e38d80128e2f1c5c00947138e26004a8b1c1cd09ea458a178c34505e10bce1a282f288f7128c23d4455894a11521fcc4a707f10ff625383fc879b0d9c1e643d186ce0f421e5c367079510de1b48436a3c70d348f151d38696474a8dac4ad236947660ec91d8a3ab0d348ea51a38372468a8bec6ff22f946be2b391aea31b0dbc8c651918c0646428c1c36f230545361b1914ca2d313e48b4517b868a45ea8c4c36f231145d61b29174a2730dac89c477f869a1dfa126c351049910262578408845b0764116423183b208c2117c1d9045d0e161b5838487cb0dbc1f243df86de)) (q (ReplayFast.packedGroup 6 0x4cfc62d8c19088e2a4499f8c99006e370437181ab08c61b541a7834b0cde372c277865f14fe28dc528863d026a22ec215931908aa351c3ff82950f424c5c16548bb99320d2c6e5865f14a20d3451f8351142613bc01b8dbb0222178c45d86090ff22a3442a88510fe6125439b8719151202242a18727086d22ee1a6834b0d2e0c4c9948d84916f00e40f248ab835606740a6476180ba021439787cb0a320b341ca844d1bd513166b0844d1ad909065488c47070a0834548933f048232a464c83bb17ea00d402e8519010a1cbc3e58395089a328c2228cb5059b13bc32f91d084832a4410586e315224cfc0d5846304820b1e60c8c27033a06ac0a686d50dc6111c2208c310cde308432f844d14fd09060ce81ab029a00f43718a91267e118c1a686d5069e0d2c9a188b700ba0214397873522421f2c3a99355098a0424086810b048204b414082770cee28ac69c42418daa0d041a786e3069605d40bb88ab11760b1c33b8a25048220846748d4b0556363a120c4a701b6169c45887610f1e1e7c3d787ed04820b3492f86c305e246ba163c3411ae20b1c41088b10f3d22ee1a789f09163129c06d819491570d444f644c58f960d9401e8341069e0d441a58125025205d40b980b90e26131445588cb116222ec1c980db094a0b749505355807a021439a8753021e22cc05c8124916f4cfc1028cd69167043c0e9834d069e021439787350e261d4c45988b704c204a29a2c99305c226529a1d33f069e0d449a2820300ae00849a184f3007a4d4e04293518e621db48835343807a0d341a78dc12686021425c87310eda079c140829104ee352a9a2c517268a37049a1c05d06ca00f4042872f0f960e542268ddf263211149a18d4aa68b136401e84f3268a455402e803d269f1cdc0425345869a0d3c9a68d4704f209fc140810925f5311e99f834d069e0d4400a8017003200cc026805300a20e0410184d709b2145c293827f188e4d146e08c9919ae351c9a6c4f32697043c14892daa68b4d146548bf518ee13cc02e91070ed61dcc3b687cb0e6e1c641c980830a7a4d261fa80ed0b76108a9a2c34d069e09fc9a28bfb184e3014279829103be1dc441f844718624d1e2f2931ca68b0d941a6834f04fe01740d586d5033a1b8c223814d0cde4d1c9a18ce9268a33d29a3c6d50dc619bc6a58d4f268b197c52f5343839a0a44087934303ca079c27e8df6a6871dac3b987130bb602e40954c47869a0d4411a8c69186e316c6258bef187a311c148805d07c207941fa876b0f962082630c7fb0ee5311e6348c3718b6312c6308bef187a311c1b281d30522043c02e809f03ca4d0638f8772a67f0d3c1a8933d8a6201e4101533ba676199c3318df6a67735c432f8d7aa673010c14e92faa66f15b48c15335812e4cce00f80c6a48b0d441a585d90206097263ed24522c12a465488c7ca663177420f532f807213fc976532d81361dcc3a080c2a6570ffc89a53278a320e3a96fc47f230533fe03783a89973027c2b383d095232a4465c804319fe4b7c1408755264d4ca60c3833aa64f2a4465c92df05024b3a992c5d50b314c8e0c3834d06961adc19d532181fe025a98fc1e70ee220fc98ec65f0c19345e0b88d16a637041404b4d1386322bf267fc111021e344c67f9319869a0d3c090c1210c0609fa1dec3bd1a3f01341c24d178d2e0cea683c1e70ee220fc3c9c6630c19163641d858c8007000c00282230f2609b2681c351069633ee2ee825c9523084c5488c4319f64b7c0d5834d033a340c15782b119fe341c1758211029627ca681cd171a0606ac36a819d0dc6347c33886610422052c5024c43869a0d4497e4a919a064b7c0d586d5033a1b8c1a58a910562347c62182131a2e19c4330821102962942621cc430426345a621cc4325be2a4463e803d0562347c1558cff1a060a0427793169523310c68192df069a06740d2834f0696341c98c8c7d031205dc5488a93152a0b8418991db0c3a2a8298ccc431a0e340c1a686d5033a06941a786e3069631f40c4817715222a5417091db042619c2926c34d06a2493298bc5e5021e4c4c98ac26b25b21e5a989c2e1261d4c468f58128a61f04a48f5860ca5c7144c8d352df98fa4b7c683930f25c54b7e96f8cb903561b540ce834f0dc60d2c98082130422052c6818a250d6e19c219bc34d0696061c19b530f869a0d3c153828d1a3e33fc986c5f904f14c2e28691a6a613026406153078ac6470296fd2df19fe4b8c1488c7ca60b011c981d24303c94c061a6834b06714bfe32f8aeca5fb029411652fb825244fc0f252f98a324bd602e8394a5c74bd497152f780864b6a97ac1ab033a053a979c51923854bc627f92ef808e4bb692181e6a5d71f1c1bd52e9808e4ae2973c52507514b962f7811708694b8e681834f06962894971855b14314b8e1a7834b1a062894970c6d50dc619da96fc34d069e09e413b85f9021231f468f82a900864b7627e92db8eaa079a96cc5db02514b5e0f3860d25ab20fc3b852d38d6a0ce2968c5a30b8d1c8618e8356868b0d1433f88268c03011c39083748bfb18042fe46a18cfe1a82967c04303bd4b3605d81b102f94b2e2879138a593036c92f52c78e3a132a947d28f0d39062e40f87b10966062c23e51a98cfa1bc40da9251064246a2962c03909fa0a7c961c085258345c40f352bf8e02) (ReplayFast.packedGroup 6 0x159c2398dfd266e376a9bbc25f26ee0a0498682a919254dde0f08c5706a20d2c3b6871926ee304c9c085bb26f54e0610e937f8a3614f29bec5bb06a20d2c9bdc0fd04b94de61a683510ade37029bbc07d0a6a07749bac21d26e707bc10c53718eea07828b7d16f0b1d4dbe1a8834b04b94db6333853ea6d713e401c9106a6cf4d9c01d803518ad4d9e609804117dd4d9628c853ca6c71e1c3a09308a6c345c49674a91822204a210eca91041a08729afc111069a0d3c98c827f0bf237aa9adc10f02224d4e660931919c54d3e04c809b1a4e497c6cd533f853e079a96dc03b06f6463c04152d38ba6157210eca91040a087269cc7cb0f7e0dea05cc0b90e252d763c09160898b194c512421d843a1314459c8b309e613c466848b39b4e13fc67444c5843a2a442628b5d25a622cc9778da691672a4410e92d3098a2d7469c88b3098a2d7497792d291672a4410e88b325b6079a459c76d0e322a4499f821d1b2a14644595347899a135c2cb53058e3214ea69cca91043a4b4c69c84c516ba4bbc10e8db10a1218a4548933f043a365428c93050eda1c6429e85bb0b314c161a7835103ce00e4609859b00da4d4a96dc03926c14b4e69c84c519a24b4c67451898ada4622969d33f19ae0d3c1a892d317f601b41018cc5099a135c96d88350f8e0dec0228c76a5b71464979853d0cc216ec67a86290b254b4e02e836310ba371e3e487390076021269cc4c51a722d746689365198247b463b4dbb821e04a26a3c043258534e62628b5d25de4cfc9b58d949833137c3164b5d869a0d2c140936516ba33446a08d47051636c49698d8096bb0a049b2935d19823314140834d06960a241418cf525a6332a262cb5d098a0a049b28d47183233a41498d4a98330a049b2933f1a72335c6778cc10bca306269cc28126ca0a4c14f8d389a8f33441498d40898b2d7499f84c51b2a369c66885190416304c01c81e70eda1c64459c53f0cc2356a262cb5d267e13149af88b31a8e33bc0238d7503ce19843b6871925e5351e45985e525de30661058bfb0a32074c1b1935b19ba497c65e8563269e1d92262cb5d098a4bbc67444c586c64cfc2628cd71a8e371c0e68047263236ec2f181e70ed61dcc3b887c7107e21741be860f1832372e2c18768898b4d9c26292ef19dd131698c851906c60d341a7835125de338c2f184c50406135c26c827f004e08d463b8cbd008a07442b1918506f513161b1834d069e0d4402b801f004201b413f8bfb09be217411a87bf197a07442624b5da67e0d341a78b5d25b64d8c1409367260a0084036827f0bf236c46e58c3119ea00ec9a381e6a60b4d8c1409367267e4c146ca8cd126d7324c0f080430ee61cdc1058c1326d301740425305869a0d3c1a8820309b209fc0848281260a477c63b5367a67e35046a38cc1008e4d9c0f25363a67e4d8c98693651982011c8839367a68e082c6025365869a0d3c1a8827904ee13640108202a61b0d341a78db1261a35029b1c34d069e351c9868dcaa5b70d341a78da719d237dc6a580470bf209e413f828102124b6c6544b5d96ba369c459cce9041622cc6134dc1814a08d2459d33f116637029aac09901812d765ae935526ba4d861058c1298334cfc1a783510a2e1464101806d183131f60238c7ca6ab2d741058bfa96bb4cfc5ae93551b2a4d7e66b935d808e490c8835355a6863344677935b26aa33729adc03b00ba0f9c9acd16126af1f2439c8084a6ab14641b281d324be32f42b1934f0eca17bc2218ce2a6a7135c101534f80764baa9a3c03b04814d0e02e931f80724d4a950c775220d090602e8240a4bf0d341a88b858af202c411a4b5d9b62372c67a88b3808e01749a94241a69e1dca10ec24106fe0872262c51906ca131210eca91048213ac28985050a1e142c1a8834f099a080c036834d099e007c268802104fe015c10e44c58f961da441085670ac60fd41f08dd6843b0d341a88235267e08746188c2b1832309c5fd8c03180a158c1b285190cbe07342f282c7a50614fa10ed33f0dc606ac23182c726761b54371866f069a0d4411a81ab033a2e945ae8b85089a13146748d2f1a9600e410e814d116632a26b0c5630ed11316262844119c5131601c91d0858f370466b8d471b9600e42f28293263d0906548933f03561b8c26284631ac209041c2804d058d09061208d85812a22aa120cd61098a09046c2525d94d229926c2c3bb184e1b5437186772216302a6b0c20d1521295600a8384947f176c09544c584822a4451f807d14aa0ee44558441267e1b5437184c51ac219dc8858dc09ac311346ef92e1221529560ce807d0356053452a4a6994d6119c5344c4789ae0f8251fc07d115609043718a91267e06ac2318a64946f043c14a876191960b2e8f5886884832a446238385041609041dc88ab05961d845fa8c27146e111c6184a378a3213bc32f853f105e20cc3f9883f1196301498c8c21089a04442f18434919713bc14a93468ec3311c1c2820b077222ac02e92e1088e1d846548cb50a3213bc32f853f105e1f2c1ca844d0882328a3b0c05d006e021439a8753100a1d841a7834b267635c42378a2b1bbe21a498c810f1a951d8601b805d010a1cd43a982cd0ec231cc98c8d4f021e4d340948cf50502469a45dc395098610d23ffc4350f431c743e8445589e649740f242cb9522))) (q (q (ReplayFast.packedGroup 6 0xe4a994c2a722a205dc42a85db22954c8e28d929ca62b146429f531388260e9a976c3a91d294bae6ed838ea48b022405d8124a30720846edc7a1086536461f583ce9a7b1ff4647c75702511d563aa9168990b0fb48b044658c9e119225fc4cf099a0ffc1d3801f07c1000e00184bd03c21dac8908791097d000e13480030f2a1dc40ef44bf84d2099c263800f04450cde25f81f31b220cdc64292f105160a446474c8589fe011c6428d3d05464bb2660c6ff09650cde6c884bf03e6376c19b8c4b186e330463943379bb60adc19b4ddb89fe011c9918dda9bfb13fc02381e69bb7312c9a58c3699831794148810f1981364625f81f3043a35046498d911b830af46ad4d91821e0a440218d911b62077c087876b0f2209ac2f784431b41364627e85e503ce09ac3c8876a9983010c27e8cc103cd36369158d6d8e561eca68bc1b324d9337608180ca99830d341a587730ee2176c41f812b1a2e183a640c117190132be27f8047220d32062f7843698a70af41724b6b86262b9242fc7bb10bd12fe0f98cd1097e33125b2c4bd06f52d5637c835a95f70c7c58344bf9982087415e84bf097a2bec63b810f008a4c5257dc28718ed12fe63b8cc1043a0af40878045050e12fc67181290e9e1e4413585e5088633d251fc4c304d512fe1438045021e087415e85ef04d64bac3cb41f3869a0d3c6ed81f3187a12fc67a85f904fe00640138678897f376c0f984bf187a28fc1408cd115f631dc1a6834f04fe00640848027008a2d545abc7c506f52d560228753025605c40664afba632338c2f1828106c6137c2688dc1197a2bec6778b5516ca183c42787f3086e11cc8c18cdd0ace2d5a5b2c69727012d5e10e81cf0ed2146c67485d50b2d2bee57d8b55a6b631da57dcc7709be4c6467185e305022bec42a860f0d2e2d5257dc5e315f52d561a6834b0d364ca46654a3fa6320d341a7827704f2006408480270bf20cdc51f4b058766157257dc7fb0f8e10dc8a6847307ce460c66e4a3f99ea338c6688c77008a178466582a715f628fc9c08cee95f71a5c3078855019a176c0b8914a83e70d341a781f304ee09e400c84d1221d28fe022834d06960a9c34d915116ca2dac42a8311147d07ce58284bf26320a041558caf03e6356c6448d6d1aaa01148f8915083e732bc1558281160a31bc25f9319043a073c0f98c571b42360462183690bc64544693884f0ac61da428d82131b4d07ce140821d039e0d8c0f98ca3186e323c2f18c430d3632043078563109e1da4109851b195107ce1b186d50afa1b7435d8281069e1b8c0228d8d1b22178c0888b571886084c3388d2f1b1e1a6c8a88b55109e2d3c0f982e115f52d5e088804518a64c448a84b55869e0d441a58b5726262d526c8c2131bbd363636a857d0dba1aec140821d039e1b8c29a851b0cc219c46c885e31b1a379634d8b4e9b230d8c306884f10aa21443b487c70e3245342c0853a995f0a0463784bf1bb64e2c65a935f23bd2c166378b0518e649146fe4c6f869a0d3c2fc82af04f12c1625f9319069a1b54371834b0c0a4cdc9bc8caf18de379402281110bc635d41509397055636441098671160a37c29cbc34d069e09e426891a6a6f349149bc8c4ca71f444c0fc5379869a0d2c9bc82ab0d720ce29bcc19d034a314c0c48605069a1b54371834b042631a4338866123b52c163308b050c1a47ac09553378c0a06ac36a819d0dc6356c10982111b4e19c40a58661140912fe6ed84bf09de13ec6d3821319a112fe6ed9319069a0d3c9c584f1266e17e413f8279055e042467184bf18ed4cde67a82131bed12fe02284f109ee12f425f821d039e0d341a785f904fe09e40108281055e33a461e8cef26f232f4094874f0fe610d421b844b08e64cdc66e809f0e26016c0328bfb19ae14941db83a8a717097c668930d055e36c26edc25f1bb613fc27e930d0502324c021935f270b1d549674ddb9bb64e14023938f272e30dc9cd93851bb64e3c9cb8c3726324e2c6325397a7424e5a9c5c04727154e6e9cd92eca74f006401380c8a743011c9d082a925d94e9602480972747007c06453a1808e4d7c9cd81e70ee6176c095939f82e2032a99ac04926694e7600c8027018d4e6e1a6834f05020a7413c85f91af54e668b091590b1d4e5e6548c892726323c14b8217265e2fd29cac5f9055a09e29c9c18701954e3e9c78103186d4e3e10e938d01da4e140238ddb053a079c3b985db0e6e4e1c9c9938ea6bf04249af5393a63203f45488c20a7231ae42cd538f843a011c076829d03ce1dcc39b938718d2085c5f7538d820631329c5c2a927114b4e28092d2a70b376c6d38c5719264e14681538983ce04443aa538581da097c9c28043043a079c3b98737270e03f4609538780b601fa9c2c28127070aa498651518bc645420f9c21d039e0d341a7834b15e62bf40f9821f0ed14e0626884df0b3537061a683511b814df62c49156a6f717742ae537780b60212981c6610c19376e9bb8ddb186e011c1b1821d0a364c0c5fa805b10ba1efc3e487c122261dd438c81fb03ca470c16f8c88a607011c10e851b06f61f0438c937d0a79376e9bb80471bb64c0a98dc01900424c6a6edd377008e087428d9319069a0d3c1a88281055209dc13c8109004e178426f85f9046a31cc69a8deb220e0d8c10e81cf0ed61fcc3b484370ac6) (ReplayFast.packedGroup 6 0x37d49768e4d1b5611046f1844d1b8a0eb420f8e5708414bb653b8d730db61b4c2548a6d25da1aec30d8a68a5db29b46b986b72491393672683e71ba949b606a80d90e2529de25584af1c4a37549368a8514ee0f14536526d9c4a37543598d730da612a437084af24da47ae33791eb078a4b76539846714e947ae25484ab150235cc36986e10cde47aa936cd7324931b4c25486e10cde29a291bc5d90b29489e28891a6a42712b42558e2aa41b2a048f5c46715054756094919da3d6183a100c2d705b209cc10084e89ae735cc6d584af095a3aa453784ab14f229941e28e4d1ba935ce7548d730da612b437084471bf619c48ccc66314fd3aa60d6819f029d3a760d6819f0126054a11ec0db04793a560da8e3d9c7a12ca749c7830249396623588030f81395e72b8dd50bb237d41f5810318d9395e25584af07ba0f7c72684cf002e36ac20d83849ca706b40cf814c9c9b12ac257918d1c4a31b41f68df49c7738ec1ad4e458df6468c71ed2050b9138ee90687b68e4306ec37f867d063a1c84718d2490d3d38be9a88088906720fc4194e2b86e2464262fcc5f23ce3112712c4ab095e388e2b683dc9c3701bc1d24d07817606c4377831f246e49b2640c31f063228ea5f9c4b906f5252627b93988fbf01e4913463b86564752319c7070ced0e2e08785e5052a04a40fad19904d905ce93c853c826713c49b6406783ea01340298e1902e6019c7228053009a386408885e30702005c00a86331c8604cc3fd87df086e10d4239844b07c638f46c8844d07ea4efa099c053009a18cc72184f51c3204442f183810066005c00a836910aa2094720863b1c7a0e2c21a8133089a149471d438b87d6158404d87f70e3a1f6c6c883f512921c6c3b2851707164ef231dc1110bc60f8c2398d3d086d18ce31d885500a6013470c81110bc600cc3198e3727661d3c3f984350266113471d85251c822096277931c8c77014c0268e19070600cc2ed93b3272238da0fac03303ea05cc31d82a925b91c8e03281f88c7705cc27e85e3009a00cc70f829f1a0d07d6026811102e607d414f8e1e8c671ae41c1859a83eb178c27e8033009a04440f384fd0ee220fc31d406782e6178c0268053006600642af84df00ce045c0888e1d1c3213f40fa876b0ee2448441f86330c7718343318e1e8c670a04152827d1c420ba417a91c11c3507d627e910680cf05cc03385e3070201340298033002a07d470c8e25039a13f404d8c2f09ae157c1b487f30ed21c4c21a844b071a388a0fac1f502e517ae2ec859883eb2164029804d09ae178c01981330ffa1d5c71a82a1025104ce1c0804d00a60054640843480cf157c2f18381009a014c0198019002a0da42b685790bd61c8c12f86331c32390c718811109ea074404c9329104a4704110813300ce1da2099c053009a3864019921280cf0da43f98713086e10d409980d703ea0e348bd87ad00cd18ce391825f003200cc029804d0bd615e42b6855f0bc60da40e684fd0c76079c08881150ed61dc45fb8bf31c56386c8908769107e219c8ce91c10c1e18342d2867f0dda18cc41687ad05e11c8e0268e2f0c76045c0888e1c8c7713f400a80190066014c02683810bd6178c2b6857903ce1dc441f860d0c1e1bb40e6855f06d21dac3b487f309ae10dc21a84a3089619f41d48e4d0c761134729463b8c76073404c919d0e260d242d2813301ae07d41c687230d95393672b8e9301320e343894e2f802a00640198053009a0e042f585790ada135c2af85e306d238647218e311c66044427a81d1013220941108237190210d43fe871d0f32004c265826b03ea0aec1018e2e9903112c2268c80904b135c2af83690f0e44443fd871f104a10d4225838d190117ae2f58e4d05260a5470c4e4d9c3a0aa471945eb8502137c13e82e90bd63864722c2a11c6932061d48e3a8bd715e42b682a909fa38ac70d9307224230ba0b9c04d00a600cc72281731d5213e42f58c2f8ed6441a2f5c04d006638b408880531c8a05cc75484f927563a2474a8e9d0032005c89087f30bd60a041488e6b185e0f8c23984370bc24f0a617c4df0af209f472c82e9260d17ae02680331c5a04440298e4502e61d547544173809a3a5474e80531c8a07347168111185e30cc1c180330036006400b836b06d215b41f1847325da44843f98437190210cc26384bd0bc239ac9d584e91d124edc72c80992382088438982e901ae3934099827d1d4e0a049d687730bb604ac0ba8173032a1ebc2f552ed809a014c7228e2d00664bb43b581de9d2b0134716811100a639141c08033002a4f1c97d8ea72426026c0e6811106d21fcc3898e4d271212f474a52fb82224bea2f5c5eb0bde0bc29e3c04d00a6391471692ed853a39ea74ac435089611349764e4d8a4e149472680651d2945563a09154a78709f417482f527854f1629283a6a7874c1c72c423384fa137c1195141a28245a29e0d14b086e1fcc3a753bf874a38ea9dec3a71c75388e1d48e22a77710d49dcc00b07294ede35c93b0a76b197c23453b3854e05dc8a553b18ade166a9d7c56f0b2d4eb62799106a7570a8c0bb93a9a282079a9d0c6092737162429c53978cbe14e29c5c57907c5496e92d9106a69315841f58d9126f24d242c7537981360fac060535f85d209fa9a5c51b00b607e26c8c09b0ac2364299bc51900ba)) (q (ReplayFast.packedGroup 6 0x373c5348dfb1b7246342238c5f179600f4988931c9b7f12b42578d1523ce36fa941c20b1a1d49f68ca8057010949e625684af183a479c6005247895a12bc6b291e71a09317e25684af18bd4466889872e879f12b425783ce9d3b47ac659c7cb2771328625684af1c35320e39c87d49877016c9614be3895212b45e9ca2108ce287a3ccc09318761e6465984a9095e17645e94bc58a1644e212ac25501911e660498c3b17c607e463d81cd19061e6465b8bc50f7a4e44279836710461c640498c3b02061ef40fc8c7b09e64e4425484af084a197c2dd8538990715842b18ca118da320a3ccc1f918f6024c61d87bd0f32111c64b47998f322f8e9068ca08f33011c27983e722c21f243b3c775275907e63de911903f22f8c6598447192e13c42218ca70a224e4402784ab095e4634650856107ce443c1b48281055e321c64681d30bde045c3b387650f321f1c1358379057a2fe41038c7e97c7111c64b84f10886329c1b4851127224c2c35982af0b32166c64385bb0abe074c2f792830a792f4e0818424978b12b425585e30bca329c7158c8683f31ef488c86d30dc219c465b8c8d0cc213bc02784ab095e46346508367248e32cc2b08bc5030e032c06680a5190607440fc8c9707ce2e6474e8a6a83f311040fc8ca6978b32cc65b86db0da612ac2578c910d761a6c5e98be3078a2f12923ccb7191a19842779391009e4c2c1409247030e0ad49098ca70bc6126c2cc85bb10671834419853aa48f1b6c36984a9033e069c255849d019a1ae40528c9106be0c248ed5119812630ea6eac5610ed135863e5917497cb07442768d609783040c89b42c784b61662049c0931c4a32cc04987bd178231b4641856303a24e44276836f058e1104653836903f10b1e25684ab192e11241b1886123221efc1638c869783024c3de8cb318da320c2b1809909da111c64b804110ef0fb443b4a658afe14e243bc8770d2e29925dcc5e30c192ede02d8870950749e41bd4a65895212ac24e817122c249f4061417b836205ea52ac4f106f5196e1088cd4885f041421043cf8a36146405fccbb23ce336a049cca1012602fa163c1d30ed217bc2f28ca7088632da049c2c7192e01043de84f107d245843df87cb070e4e445f284a9095a127c25584af079e197c32c8665196e110c653844d17720e545d88bbb172211dc23a805f00c60fdc53283c11056024c0ca81b913950f3e64b80410f7a13c48b087c10e324e4425484af0a7216ec20f8425020a0f02163c7bd0da61b842238cb70cde197c2208bbd089a329a05fcca10f7a327432d80bf192e0b1c659850b075a12b42578a5507490b1e25784ad23ce31fc6ea8bf900b600d42208ca7039e026c1b3939109da1584163876b220e395c63d42c78e2610bc3b441f9a722111c65b85e30cbe0b1a05fc7bd19420fa402084f10cb64e448b087c10e3202fc34b81f919661acc88c8cb683f31f0c41d87bf224e1f1c64e83e909e212bc25691e718fe073c1b393910ac236442c587650d022a0a05fc0bf095612a40cf81a7016a062424e40bf99420fa402087bd09e245843e087190f7e449c3e38c9d0cb612bc25691e718fe073c04d836727222f9424f80bf0eca0f3c340853f0a7a1bd42d081f8950712bc2568c9d23ce31fc9c88be5093e16f42df81f98f821c643df91130a7e18c441587ef07fa036406d81f8817f0fa402087bd09e245843e487430cb6026c25484ab0ac215941e3849d061a12a42578171017e2ed49238bb68cb7327404d80b50f7a12a40cf81a70956196c0b88189061a2a0c64b84f100820fa424d9161177e2f043df87c9224e1d0c1e880bf0ac21594923c1b923652a0e6ea87bd035a1b4c0cf86e109562a0a32dcc9d0f7a06b4369819f0dc212ac32d8c971baa2a0e0a68447196e19bc32f8a828cb71ef404d84a9095613c402083e922c21efc89383d10ac232cc32d8cb70d66127232dc3e90f7a12bc2568c9d23ce31fc9c88be50da6127c37084ab0c0a196c32f866f17f20ed45d5465b89de016c01a809b22c21efc3e09113224e1c640fd81f907a20f3429f853d0c6e036c2d185650cb6491c1fe5391895a12bc28d851918fe479c64e53898cbe199c6bf4db9895a12bc28d85191a22479c6dc5287a50e0fea9a8c4c709824eea6e7c4ad095e146c28c8bd79a1a479c6cc4bcb895a12bc69191e71b9d2ef625684ab095e2f5c5e583c517794c861218202a5f70bac8d752ed8ca6470a025c5110096443a96ed30924fa0df2924c0492641483625584af231947ae3e587f3086a10cc26183c5071d4676032851f072539362f1919d22951c6e38e871a9beb01bc8ca4de387ce0dd26eac4ad095e01bc1d883a48f7b3aa43de4dc5825236ae3a987c506ed35ce1f4916099db0eec68f4cad895a12ac25783df07ba009c26f843e991f323c3e44c6d895612bc058857907c929de2fc827c8f7b29dc34b8d73095212ac24e817118da492422384431b5632b46f180450f7a04447494c6d895612a453b8697093a05c46b98dc51c4a37546fa8447088636ac6568de307d201140888c6d024a1d4c3e28dfb0c464c2c95c8cec9bf712a42558dfb078a48326fdc4a9095e4b726facd730da612a437084af23d537166b98df51c9a36ac2238441195a37ec6f18859089a33b46e28e5780a6144c1d6838494ef35cc25484af14ee) (ReplayFast.packedGroup 6 0x473404153b3892e10929d5c11b087d4ea60fe82d8a73307f4916539180764e421dbc3b700de4f129c8c083231e0de2583c60705c6425a18bc317063a0c3c583431795fa0c5c58b53519e1a0f9c784534da69a3fe41f58ecaa69b0fb41f38ecea6730fa47895329814a032298ec01f012d4c5e08c827aa6230c24954816b01994c0e03783a682e705cc8b052ed821e21da963c0ad046105860b08122a4f713c493d5141807e45023aac03f0ea94b0e1509316a57713bc9814d73808a35ca8a8c2a722a14ace27a9328a523010c9a64d47853a351a439c29510e5378e27b8de29a231484688524f8372493a945c03f220d017e021805e8d6b142435a5283808235ca93ec4f123f904ce28d8132a4f300f49d948b1869222c2930c0db24c148fe0af923ea32b13fc8ca525580724eb2915c3192575472e0d9922aa353070c34345ab8d2216aa430c36310c121761b1885c908f07444234815839a205268cc705239500260048d18a32b011c8b0519186720cfc0b2830a9d3b13c41bc4e4d89fe31f2110c0990ac60882722c4fb06f5373e23f83e29a47193c9484d158a42148c3744c53850a314a1dec50507790e9603b83a49a2315a428084e89a1b14a41d34d0980e606ba680cd0105260a447d04d019ece0aa483c4003843a35c46978d4b05d60af400148cf8bfa09f2466c8cd119e13a24c6c1b3036e263267ec5af09d1218e37f886298bf034c2d083fc988b1c043374be98d1609bc195830703420b4a5e5c1bf06bd2ef63118674974b1684722417d82b605f252dc1b924a105f60da817c939706cc92a494f85c22a22465c0430552393243bc5e504d50536223814c8ccb1fcc21a45e7889a4b920a6c0090416067c0d6814d0c060e1c29a83c10da612a425686e114ae296c33b92b288ef044497b43f78bf218b2031c0432751017e14e81e68013002402f8ba51a19017e29a87990a6a017c27880090c062fa41b283cf095212b424f84af06f61efc3e487c50f961fcc3ab883f100a0fdc23b8d15089a10cc4a78b9b17420e549368063024a11bc332815b036a14e6395928a88ef12b425583712322110c5e543f7895a12ac088810f1a2a38ac6804009895a12ac29a8bbd1a1a13c400483712322340402f837b0f8a20fc3cc88cb0886348a02fc045008e07e465d4009977a34342788603079e345422680090fea1c743e687c5072a0036000837a8013180c68a844d0a6a21dc6888009188a024c08884350866179c34084770c0621dc68883cf177a34342788535012600f46b987bf0f960e3c1fb839500be018c3e0871907d20e1c1e08be9095212bc00681050849003625484ad17760f3c24f85bb083614e44e586650372456a004c603089a2ef468684f10a6a21dc68883cf00123a743df837b008a1e62004c603070e14d45de83c101fe113468684f110ee34445f48365079e12a4256849f095e0dd43df87c10f96449c38c8395071e4d44006800900c6017c1fb876907a2179c3408477084a272c5dd85bb037214e40ca866510552f2e68088cb1a452ef643b8d110c061b4c3708535088e19bc5e5844118be2ef243bc60306ca0f3c29a8c6d19fa07449068c450126389468e84ed0ac621dc22384411a463454088844d0bc63286963843490ef31b467e8e251a3a158c9068c450132024c01e88771a192e9630186d3095a1b8429a84470cde2f2c5d2844118bf113468a4bcb8cbe348a53fc7d30ee5296601b93688c07180c2778bcb09e2111c5eb46039b9e49e429a8ca1017e07e452c80530a2600dc30187510e320f3c29f8667248d180e30181290502443a52ccbd706c6373c93c885d0f8a20fc29a8ca1017e07e46848a7f14b2232c5e54a5994b22f5c1b18dcf24f221743e487390eae14d465080bf03f2180c01b91df024a0a0462f84d924f934265eb83631b9e49e442e87c90eae14d465080bf03f2180c01b9195055e17e40928c5f9b9e49e465080bf0a6a07e45eb836310ba1f0438c91a91a1205dc9138c5ea353328405f83cf0d6e4bb48d5519597962f5c29a8ca1017e07e4301919494b32f5c29a8ca1017e07e43018a59179646568ef82a1248d29663028bd706c6373c93c885d0f921d5c29a8ca1017e07e43018037035a12a4256819f095605341e08a5714b629648ef81252566186c8d48a60817f12b425780be994314d48ca879897af12b42578bd68c0704440878ca11b7e180c53f4d09895a12bc68451959b9e49e46fd9246a27f44fc6a44dfb89e60a7499c800b1a8d1d9e3b388369b9f29a49414d0f80864eaa650c4ad09560424088843f1b7d1ad635a859494d30ed465043cf8a6a145c28d85191b9e49e46fa87990a3614646e7927914d2343c6fd8207079d37ee14e92469b9f146c28c8dfb14fe491c5348535050a0a1c6e74dfb80fa29a414085190a36145c0d686d3095a067c37084af0a6a491c0a986771bf6199c52f8bcb0bf246548f38447078146560d686e11a1e0b648ca802104f529fe25684af14fd37ee5348535053e0a846e7c1f9079d36e630d833e9b131cc43a84d49808604a2684cd8923ce3422534c5350f32146c28c92470cce1b8429a86d30cee06b4256819f095612bc0a788db14d204440878dbf232229fe6a491e71a0129a60d6819f029e146428d92470dc214d436986770cce12a42568a7f095612e426184af23be)))) (q (q (q (ReplayFast.packedGroup 6 0x14042ae54758c8218fc27454738aaa18caa38c32f179502261eb8408810f02240008086a8df0ac4913546d86524aa296ec3ed25b951ae29686e8a8d334542ae546783ae0932a32d1c704990d660db83588f17168c2e3878b047d51762d392c928ba08fa90dd21b01e5244648789110061518e2fc827e96d72b8c5b58aeea8c315d41ee545f847a4b24a2ec7ef0f1d48ce0a687bc88ef1bf49198354825b13fc23b4127825a00140935341839a016c74ad34103bd170637d8e9483230f142d086ef0b1219f42e088490f621fbc23e819107f5516e088810f20d5516601b837a919713f44655387806e4e1a8a8c4f522a14ace01e92b2a89f1734a27544189fe51023dbc68b0f6d506e157941a84e71924139443b8c8e10ea91ec5a72479515e01d8e44a8ab13e494553e38c9e4f8a93ac4a324e94a1e2539286a5b3044496c4d0d880a3432a29c6b90d660ae29e7d3cf140951462b883dca5ab01bc68641e183c24b543084d619ac21efa8f8c4fb008a47c430852078df6481aa24c65f08a951165848863164116e629484050b714876a248b10a41348749049444953b2a74589544f8a16501a8b9c06522e551368b881dea88f13fc02392429f77016c02e8fbaa88313dc278900ea1db13cc27c84ff21d950fe08781111cc950862f2860ea7cf178c3074e3d8df638f29e4c2e114614b0601c92c0a78f04e40a95149808a4522581c4f903cd189e15986b7056d14560f586270a2927a6a1f942080eb1b4436f944d00ea0246048815093bb07540f4803093974f1c50247b786560c223aec9dd13d101d65818075066a0cac186825713ea096c12b848f28821edc42287b90f621d743d9859f24320d0c54d8b450dfa272c5a385c316822c0432c84a327cd272e5968b4116021a144e583eb106101d603a93c8a84350845264b038832511a54ecb031539511e12b80750db21b4424a862909361aec1868a43287e51043dc881f19822c829e4c6d90da24f22a20d43f140a1be41ac494f929e28ca9e1c1b313c5481645f88da94bb07ac2cb460187d2171627f860085af0b84517414ba40a171203ac105020e096c12885690b2e07ac280814b00ea08620a5c25104b615a42cb9413081e052c12b8a428297126c08281072882096c12882570ad2165c0f593c30a02086416b807580ea052a16bc5690b2e504c207857d0b3e1b7ca1f8a050df2511c16b8a5d0df20d64a2189e2a88f15a42cb9413081e2814a23943f0ad215f42cf85972826103c50286f906b629763db88450b8e2972a24d4491535513630e8672a897482490e4b0386222c0aa24c31116010806a048200a88f0b8451654458dfa171aa21c31113e5510612d82510ad2165c2099412a87f50840d989e6a87b14241fb543b834206a40598138a87315c420083dc8eb306e405d8758a86f01940fd508fa11642541f3908ea86b1d5c41b54339ee641641488fdca52f4a5c25940ef81de12ca373c62d0dcd01d609d8074a7cb01949f254318092025a9a2d34513390e861d0807a99fb1b7c67e85b2a85f006c01480c6a85b0e6c03d5333802a4cca4eec9e105c2277245fc8bf05c222d2559d0bd1e060fb484f4a8786262aca53eca8b150e119c53e542b87d23e62a14cf4b052a3f62a13c5f904f550961498f6e81bb037403d5423946a0b8452746e589f2351a03ac0750dc950860dd81b513c1507e69191bca8271334a09541da12e3dcc14a905892b30b8c50c495592b22554233895097030b8c5c05413899e16e2583c4f727211b9e18e8b068dcb1b9c36c86e50da2504aa0dc5f92355506605180a1035d03ae00a801701d5505e19d82b2a82b02b40d754138a56080aa08c015221d18ee04a815085af09bc31d81a105ad033600a801f0199503e429876285b704bc16d540d8ae608ba89bc04f226d4f2631486baa47f14a49e44ad981a22b62549c4d909be16e2416c4a7247e1a14416430f861e2a3c1888ae2861f0c6c1878a92a81718b414752c7860a4b1c18347978e6e1e5aa04c1d703b60b521a2c3450cfe0c64432869e905b203441645218a421572a03c5690b2d33f61cc843a8b6716cc67e427584ea0c1a99cca9d063e2d3286bd0d72672432aa02c321152909ce0fe827305a9500e94b83f8a8030dc41b6845ca7ff156c33b48a9914a22a42744927924a249c2744921923e2484274443b887611729fed23f24cf499c93053fb93ea0b8c4f753f98222018a9fbc31f15354fd617a822ea7e702ec54b53f1804e008407553ef828e0b6a9f6c05d25f2320c04153eb864609fc15b53cb852a0aa47eb5005a7961c8a680cd0120094b06960807e9c5f00e471753e9a1663c1477d83e71dfd4f9e3428826a7cb147c1cb53e3828e0b629f0c0471df54e3e9c7876aa213008404b458d8b1a1dba077d10901dd1c8e28f8722a7bf43f479a83e921d90d5e0d9831f06ad4f7601f915526a94f6e17a82b6a7b3010c88353d7855239329eac2f506754f4e4ce899105be264a9e8ca2315160b7c51a5005a00a3d1414a8fd0a77f013404b50099ffe3b541f490088eef1ddc29e4f2d878a3cb257cd3bf15f20b7458a53cf94024f3623389fc86f30f9c1bc53cb8efa1f4c8ba53c9880a01e41d3531d802e4c729e3c2e113e14f0e36886df0c42154433853bf85be0b8c57953bd95de162457453bb9e6e3af414a8ef2a773) (ReplayFast.packedGroup 6 0x420415483b9258203b42ee842886ff044409183eb088e0dfc4108ced07720eb47358e631cce39842f183e10a3211341fa8e95086920861bf844702220fac8a088210bc604442269129086a1e8497c514186fe0eb42238111007a0fac839907907c611cca6387fd0eae1ce4922437f888e035c091838500ce0dfc1f5914110b241fca6a9078a2833f4ca6a8fd086ff04441f5805d104202e41bf8fd29043017483f837f87c60f84226847307ea52c4219412386d60fac26a850f0a0a0e0c1bf81230062015c410907f210e498c1f183e1097e420c23983f520f20444226918290430dac1c184d5024600c402b851307d6450490a88150ed61f2c220837f0a0a41ec84083e1097e0fd44109074a42b48547ea514186d60e0c26a81230062015c1bf85050a1e144c1f5842b01723f4c1f183e1097e11cc1fa92da817304441b4803d039a0aa440a914101721daa091c37f0a0a143c28984eb099a00f41f58441024641ec7e9907d256341fc2f1865f055217fa091c02102120f8c1f0847302460fd40a083a925b64ac4841908720f2146422692eaa5b73f5c7e88fd5299214642268e959d2a1fd2958c2a9102a1dac3b8876d0fe620fc38c94c7210241d46e0c65f0a323702937c2a90ea9498e6e7907ea42b373c7e94e2f807a38bc7e88fd500ba113497c81110faa475e3ab8739024a02ec040512987720eb483e90771b9e0f841f1805d21020fd42398111089a52c421b4e2f89da00f492a87731c5e176c39b80bb010a002c0924e958f9a0e3a6e0d39b0c2136c6322922c9b5b06c405d92569b4f168c89491a49b431c2ca5b48778d724c020fbc791039e179408787690e2607dc43b4d9b84c241626cac4ad24c536062fe827e9ab71bbc9be4d418bc6044498742f787d20dda0c6c2f704fd03de0888d0f054612f49e040f181e2063407b4d2783420c1a68bc6f302b6345a668c3c518ad324e06991d718bd315e259926f08f909d6346827498a7016c27892da8297052c8d14bcb8e162f2a621c22d01525052609c61d0ce9231e3228676918b231c462803097db082c9f14af394d60b8c50d4ae3822e521a569cf350cc23ce2568c56d07c524262a4855109d1241626e84d50ab923fe4e589f4909b13fc279909e8f4f4ac45a5477d89c2134c2c9477b899a0ea21a0c4d7099e1572176c1d928cd09ae2ab863284cb09c416941f182c6062206bc0530a260e12030c77b19a21df403080d7269e00fc64981f11a824c34154890883e308741a7829104d62b840e7826504c207c447f8e9484d70d3c1a88acf04c22b4206bc77b066d01863bd833705021dec668803f03be2b4c6a094dd0ed61e443bd8cd1007e4d3c1a5834f15c62bcc482835115a22b4c6a082810efa08740e78bed068209ac9a08713097a1a0c2f48c1300ca035c0308d951ab61e9c69382ed19251e9e3b59127069a0d448e3924d045e366c6d684d71b220fd41da930285db1dc43d382ed0476314c37c884d00c605d43964ae395a635046e0821c95a7324c1408909869e0d340908da10ef633440f9803f02224e123bec77b19a208740e7834d069e0d443be8c93066e010c9a78ad3121207c4571828103be1dac389810f022235040908da095c71dec6498cd1069a2b8c14893828efb0d341a78af08ef7087490a8d41042608446d38c131ab6146c02d82bd03f61dec3ca8c430efa5374133477d8efa356c90a8d4105020a249138db098871df46218d27043a084c6d3851b242a35046ad82bd0422304c02d81fb0ef61e54a6f82eb1b0251bc6d8828910ed1df610e82131b4e146c90a8d411ab60af41088c1300b607ec3be81cf069e315c9b3934f29be241438f54dfa42a3504a6ec10f192548566ad821d069a0d3c09081f318de36849a78db119260da4088803d054248541088c12a42b073c02d9214a9b70ffc1db54d9807a05dc06154d789f245bca2a54d587fe0f82a69c1b7133553462b18590a99f146c15e853f105e444c3c881fb001609aaa66c1d101321c4aa5fcd89010945ce0e79172875f12b425783af297d532e22692f8a9933cf47ed91451fa9531e2f1843682d3011c0228f3c824705a4091538fa71e441aa62c0d124d1530e321845ca983187c30984e8a97f14941d154978092525aa5ec2af060d52ee3e5838ea97314242c954b783820d7a1edc43908764ab422f86d70c9606842ce84e907b6121aa5ac1a3090d48ee0b6923aa96710e45df54b18f420e42a4dc4fb293552be3ba9454a95b16246d754ab8a46191c27454a988d25246a489498a94f10e45d954a58eea22daa51c041079a1f5c8b054a1894e128c04f856707a52cf625284a11679527e15092baa76b129425093b4a93b029c06448b7855222da1e6c4a709460f32a4dc37b237652662f184a3094a10c2a4bc0a70061525625284a1292711aca4494918fe62002a47c8050fa1523625384a30ac20f2a993c4a7094a4c9aa45c80508d50f3604d83cca913128c25281110865057602e8390813b448404e822302ba1c4aa43c5ef04d552163338542a90715841e85481806a020a6e3c05b1b8d51fe0298513221d517606d945ca8fb0d3c32286e8a71702c49c552d780f24b5a2a2c54d0a8a13a2038c07104054b5e29883a6a00b113480245ff89fa4b5a2fdc5ff0bf61ba2a3dc50b070951e62fa85f30dd147ce06d91f2a8ef)) (q (ReplayFast.packedGroup 6 0x1c7c7e794550ee61cdc1c9906d076610b21c9c3ed01723f3ca2a876b22420e3405883eb20d214d41e0932b07fe40ec1108237043247a41c991e68e3f02e41f6905b106e02e41f68213040a41b480c84ed0903146c9b6442da6d2419a210c3ed01721dd4a2a8fcf0e720e3472f8035040a4ddc80c438d81620fb405c83b5077e419c8368519071a13b441043a580ba0da43e58713085a4be21c9c53122a6080a058c3ed01720fac83480b109da0e4c1d284b70902419c083842108520fd42dd871f1cbe4cdc3e5882f0a7915e69f989a8890312dc1ff810708410e9605c83ed07d641a42bc80ab015e007c0308d45035e1e1c83383ff1a1a0e941d3845b09ae0f7424086e9096a177c20f478781720fb438f8e5f01620e1c411865f20e2110c835844d0f0d208e01a84ed23a11c7e05880b907da0fac834905b0cce0e4c276853f071b20dc3ba821107190e961ff83a48727146c28c90190726419a2bcc0b101720fb438f90190a3613b42bc88218a7e199c82d457981720fb42bc8e5f0e3e406402d8035239d1f4e210825b083d1e1e1f680b9006a419c97c87d50ec71ce49b4457981720fb41f59069020a15e41ef8489084115e61f680b907d641a4058871f203215e481d80990a36073c1fa83ff20ce01943b1847f1b9e137c7b2803d0f0e1dac2219071102a08447e7478786ca1f2c38983970212112c21f476381720fb438f901907d641a41ff906700ca0d941fa80b10af240ec04c851b039e41ac1088fcf007e51543b587cb0e262f9421683968af315e49958dcf20ce1c5c835823720091c7e05c83ed07d641a41c9906703de02c4102820b1f9e397ca2a87730fa614641b284ed07da02e41f59069006a017499b92f907ea517489a83df207611fc0e8809910f241ac216871e81630fb405c906d0162083480c44cb8aea12041f1439387fe4b5a058c0b907da0fac83480b10806208407d8422816302e41f68f6507d641a426590670a3e019441183f5072640ec2bc80b12716373c239945b20d611346ed83968e2f02c42bc823087270fb405c906d0bba0fb405c882307ea132c83380650a3e1c5c3c387d307251c5e1f680b920da3d9401e84cb20ce208c1fa809907d641a438b9307044208e43b1471780ca147c1b281cf0e2e1f341c947638802516c23f821728b604241fa80650a3e01846a28763085212c425a85fb087e0e4c22587ada9161f423b1ce5f007a03b43b180bd0e7a1cc49c347638216043469f8d4302ea05dc3b187ad22f62c7a411c0b907da132c83380650a3e0d940e78f65007a34fc1f59069226a40ec04c85631042108c07681051cbe0204397873322421f2c04e87130e7e08841c9810b017a08e411d8175250d208605c83ed0bba41b2265c0b907da41b40308d4507d641a41ff93c5003e01dc1ef8483035e12dc99843e18156100c1ef438da8aa3f3a1bfc4d909a21572120c48128c102e605c83e1071a132c06b837f04823cf2265cf6d077a38721c6c37f01720e321f0c3b906fe02e47b6838d89da11047b58011088e3dc2120c03f04825152008c44d0a320d9432f85e30996004400583950fa21f2c3e6883f105e208c532860886ff02e41f5837f075a3d9a1bfcf691ece048e25f83ff070a005400b8c47074d02e61f58123002e02e41bf838d070a141483b84bf20f90e361dc83ad20ed0dfe1f58123002e02e41bf803d09da0e341d68e6119410e361f58123002e02e41bf803d01ae0e1428783e1097e32847e88d010cbe0e321f0c03d25623f4a1c6c5e30bfd0dfe1bf8385088241d425f907a86ff11041d690748173048c00b803d08820dfc05c838d01ae0f8441083bb059a3992410c1110997178c28c84f5089a197c21a87f50fe61c6442793a087c3370426483b90776399a1c6c37f09ea11041b2812307d63f547e981110bc6113426480b1086a38cc7e0871d077a07442b184cb0a323f5a05cc37f08820d940918017039a0aa440a876b0ee21db43f9883f0e3220846e081110bc602e41f0838d0869370688a9080904313d46e043e189ea178c6e593e686ff1104223812307d641fc6a690830162044422684c9207e39ac1de8ced210e13ac28985191fb60dfca2a93650a7e1dac2df85bd0cb244843e587f3260e0e3c416843286ff14641f5882f22421f2c110917528ba0e3a091c4410246135c1f583e120f60dfc83a83ad104244b21bfc37f07c2111c841805d1c5e035c7ea92c520bd38be1f0837f088e420c01e8e2e87c30dfc09184cf09ae0fac1f08e4f070a00542648ca1074e0ffc223907e899304441b4803d0991393e0888369007a0eb465084c980ba113472784c909860e543ea87570e72004c09280b701013286223907887c30dfc0888123007a0fac27a85e324de32841f080d70772393c83b8e618cbe3504150905c9c9f044401e805d089a10d48eb87fc87c33f4c7e885791f82074404c83e09943133c26b83ad01ae0e147e98821802a0ffc1d343e186d2017422680130ffa10d21bfc123099e1104223855f07d633b47328e631cd60da408880670af213d42f18385225a393c1dc8e6103a2399c22685191941048e091837f19da0f842208e6487c30fac1bf803d088e110483d908307c20ffc83a882101ae38be1dc82cd210120861bf844107d641ec1f083ff20ea01741f18489088e420c27a8e2f242a) (ReplayFast.packedGroup 6 0x21ac1e8889b097621bc2268ecd05463ada437ced105463aea25dc36b06e212ec2268ed125e23c6a25dc36b06da3c5c9788ecc87a312ec1e84565a1ca113487044bb82ee0dac1b684bb089a3d147c884ff25de0a5c7bb44bb82ee0dac1b88f951e8e4bc414b8f7a87a306d41b683710f3a026c406804107d20ddc3df87c5224e1fcc41f83d1290612ec263856510de46cc30490db12da186c4b8486f889a10dc0888f84901b0dac1b68371101921ae1b5836d06de0dc44c1923b091e251c4b3898906321e7444d83e9101b431c22690c288a31e7c0b4879b08e61144435886f06d60dc490c87eb1019226e1b683711e161134787486f8dfe06d44aa8975081e398444d893112da02ec929486b82e23f04486886b11b607048e9849c90d700bc012802b003a368445688c91186103c435840d118a236405d924e90d7226c6d08882901b0c7c18d898b1276188c15c445188e605c43cd8169093a11443cfc4e509a6138426d89208f3b0db41b78371219a1134869445182b60dac1b881b508a21e743f5896c8f3b06d40ad879d121a1e7c6d080db12fd1e761e281b502b61bfc2598817101620343f4879c901b0dac1b8897f0fd7186c224479f9f8224346d089308f3b11f423c86c5089a0fe2228c4e5005e0094269802b09c2136c00e88cd118a0f1406d88ad1f821bfc2598c57102e1b143f4880b07f2113423c40db878a0d2493085a701b61fac943880d08a211e23cdce951e32236c0b4836d06e2119474a8f1928021b3c22f8199230606843ce82c903122282164cf1906da0dc422f81a906de500436f84091192068436b848711a218bc097818505921e6c3d9879f036a056c458886f11591e760b4879d1e3223523ced4010c5e0db41b884651d2a3c64367845f0332460c097818505921e741a381a906de1b7c20481a10dae121c24a886b092e23c447688f9094619f437688e51052105c2d088f490d73c64435887d805e0094015801d118921aea0086cf06da0dc422f81990c5e119474a8f19230604bc0c282c90f3e1ec40d4836f0dbe10240d086d7090e234446e886b119121be5aa8fc090d70f1443e418586da0dc478c8465116905a61b5837102d20a040c28e95225a1394269836b06e218b422447218c8a19ca0c2c1690502139426981850ca6477435b862c86af1c8449f886b10de1e743dd928d06ae25ec24b88ee927f19f4379869e915321bc3dd83568b9f139426984e109b623320c2c1690502139401784d309c2136c0c288a904f6173c4bf88cd183249cc0e0833e8b9f1394140802f04fa0be417a82e904f6134c1b691dd0d6e18b47ae85cf1ece3d647b5893f1dfa0a7475b4f6b86da0dbc7ce829d21493d66821829d1eb13d9e1b5836d21320a747c845cf86d60db47fb8fc51d9a1c54801836d19b619141a784d309c20cfc2ca835d0b9e231a7aec4d309c20dac1b8844d1ece3d747fd8ed11f921c5491b900c9ebb0dac1b78371053a3aec7ca8fa3127e3d727b3c36b06de0dc48578fe51e02411c84e893f81360fa42b382230f024652454c1691ece246a0c2c16905020c3427284d309c2136c0c284970922126c8ee860511523d9c4c088cd12f625e437892730cfa24fc34f88650f564a544a18325121a0b7439048a989ca00bc26984e109b609ec93988a89ecf0db41b88d731de20a7482e844d20bd3bc61b683711faa11347e84d7386da0dc47b5844d1ecd240642780050cc905a60b491dc85ef4a94915416992020ab41b5837120d635cc22681691f9e3bbc7b2905b007e516c548874f0ea61fcc3b88435097a017a0b4d06b02d20bdc9788f3c85ef0dbc9788ec51fa62a443c182f69ae70dac1b6836f20e6419c7e88f671de205a427f8d730f062a42835c36b06e241ac7ea8f6b1b82417a8ebc64505a946de3df9282a3370594181519389fe4a0a6fec2971bf9215e9b88856a3070d7c902517b8832223c74a89610386105c205927312d2257c49e91b701a60d1c09a940ea2df15545de5153807213e48b791069a4f09bc16a82d30dae349a8a0c2b1089144f66e38e9ca25b1adc224512b892a44a624b833e84d71914135511589a6007488750ed853e4bc21bcc4f706f142062d185a120fb24b4730895ea0f71b5c3668672a0ef147ca1b50758056007433c50698ce240ee36b86ba88a7168c903444f9056113c229913d08f540661e2926710f924562c48914a013464c25950058b42481a7ffc36d06e2129425388c91d9e25ca7fcc1bf0666474a7e0c24f12193c661b683711d9f04f422f4e958c865002730c5b71cc139960698e638372466a730c36d06de03a42044e5f81d244aa727c589240d38ce9ed82b89c5f4d348044e1d8d5e1aa43744ddb880e03aa6ebcdf107da31a26e7c3ed07d2375a2d6c5ad1d9e01047fc45ad807e011c78c452d8a5a190c67f456b8b5a4b522b4c5690ad61ba26e5c4ff26b9306632292be949f133c60c4a35949e28d26e0c29d25e134fe36f86d10ced340687694411ffe13b47fe4ca18e16231a527ca2305ba293a58fc14108c129962968643075521e6430804124fd210e04d80c0904701148b0417389e2146c0b948219fce197c7f547878d6652e238fc13d0c8611822e1c8430b8510b62f28289299d10868fc81268727193c9f7438da6c64c1a05cc691061502c621080b907da0e3472f80350162))) (q (q (ReplayFast.packedGroup 6 0xdc43028623283618e406c8981131625c423288bf27d2256c20b859281b3009431c890d003a122424a84d309c20dac1b6836f06e21bcc2e784652802117c90286d703420c1c06a93e90afa164c06c88a90f350096009836b06e2450488a401d8026134c00e8025221e0dac1b89140804b0614244849510d60094406879d113625c44b1804102b618e448686f301b622c46d5845081b718e448681b3092a25c424489630cfa056c25280db23ba18148bd894a81b724e44b884e509a61b9c4b6402590d606140e1802512e20c7c486871106bd009626984e10b36062a009c0250026062c26984e10b2e004c01285d90315036634e867f0cfa2512017c6fd0b9100ae37d85a101b100961ab8013094a036c12f802f004a00ac1b5801d06e2259c233896d118a252c8f2893d0c7a1fac4b3836b06da25c4378835b12d215541e0840d083601f44af888f01a606e4804435b92ce25c4378825f23ca24f41a3908106b6258c33e882723ba219430289150d390d6e1b5836f06e248ec248894111d60d14302844886af004c1ab8417092a1df40c58361092a004c1ab84170efa062c4b88419111e25a484086ef0912258c33e835b094a125c47581b102b649d4227435b81a6034483e418b86d60db41b8835b031615941f5871b1e350d6e1b683710b5a12ec1f48f31089a3c921abc94b00260d5c20e849509121df4445841312a6256c4ab835b12991c6e2268f168acb0dac1b6836f06e215920c5c3ed07ce062a2d6c36b06da0dc4875844d21c5107620e888a86af004c4358357092a25344ad8e61082224ac935895686af122400983570176062c1e28952830b061420b894b09121074208895306ae253444583c50176062a0c2c185092a12243be894b12a6256c4ab83570b1212ec1e2894d1cc2104c495926b11150d861a183491f8224b21adc3c50b1212ea0c5c36d06de0dc4790844d1e51061620c840b11062324012801d005e00ac46288d906de125c24a8489114223743be88d101761624796401392363c64009887c81b321bc41540d59e3221f2009c36d1236500436f836f06e2117c0d4840903421b5c2438185068e04bc78c8e9501b6004c38d818a8027004c48d80d5092a50041b6837108be1b7c1b781a90812068436b8487030a0d1c31783570832125c47888ed11ea23e444384a3078a1bbc2d0867d01a620ac3f7922881ab246c06d825f00260db4a0086df06de0dc422f81a90812068436b8487030a0d1c3178f191d2a236c46888c911b21bd42d0882d11720c1c1869225092a2372009c36d1236500436f836f06e2117c0d4840903421b5c2438185068e04bc78c80db06b6035420e88d11192220c0d8836b06de0f142d6815b09460d8400988130e5a034c44140d581b6246c1ad836d28021b7c1b7837108be06a420481a10dae121c0c28347025e3c6474a871a8027056c0e9883108f21b1408b92e5250e1ff406a80d900251c6e0e9836106d60dbc46a88db11a223247ff86f7036a056c1e292210b5a205c405872b08f2035406c81170e364b921adc79b03170db4a0086df06de0dc422f81a90812068436b8487030a0d1c3178f191d2a235445088db11a223247ff86f709360f1446e867d03161ee441585a7115a3f040dd82e106b51e6e20b8357892e23920b4c961130210744be9225082625ca06dc4e509a6138426d81690f36036c1ab88ef113223321abc0db10da0d5c475849b12e10d5e06d816910d621b443e88af0f5623cc1ab846711ed1eae0b480db10d621b443e88af0d2e227c8ee896d0c461eac49c48af915e23cc23388f71b42486448648af837a12444b3896323ba0624378867d0c0a059434f894125262192436c16901b621ac470889f10da226446d486d90da05a406d879d11c222c43d588af127606f46d08189121a059418989348f5722c4272802f0f5609ec5e5890d063a23740de92729163188c8ee489f88ce235444cc1bd0312224e0d0814e90db036c24d88e089770db41b78371097521ae1b6836f06e2125c24a848911d623c447c88e5082e102c47a877d11da16241e284bba1f61134879435786d60dc46d0890d063a238c311844881b705a443680db092a0d5c435895a81b7036c1abc357116205a444d880d00821e741bb87c90eae21b43298495091225c44b186ed02b6114206dc86d116205a406d84bb02ee227c05d849509120dac1b784170efa38bc97884190816224c44c83c51f25227e24a886b12e1036e18d83211f821064205849512e212542448933113e25dc4c281b102b6036a436c357116a22c23cec79d11360fa440644518cfa139426991dd08a21814316869f050221b409487b1022211ea45ac4670f3d22c63cd891a90df207c91043d1882e25421abc79b02d20dbc1e88357092a12244b0898112f221ac4378973078a4894786897d0176107444a486f9cc2104c208892f112a49ac4be486b863e21aa3d5cd7305463bc21abc35707a205a424a87ab10d718e448647ab863e0c6c4b8895b0976106405d889e86af0f443cd8169005e0094015801d0f3a226c40683e9092a12244b6897112c647743028623127223146d081c3121a49cc49e82dd06ad11461b683711f0a11347c443d18f360dbc1b8845107a225ec4bc923b091e250c4c0867f24561bc418c87ab10ca4774302869e87a311440b4836d06e2) (ReplayFast.packedGroup 6 0x3442d181b91c9e05b43c7823f234a15fc2c286fb0942483c62f836700ca0bc4130924e85e30bb4162c0d11cc509863d78195061a0bb41a481cb006a0e34984867f0e7620ac04e82f0830b247c0c2849711bd06164448185120e056413081b105da03440ca830d24610616176812f058a16ec0ca8237030a24a2162c12f05da2224160d26b122504be0978259124504be097891f032a0c341604201a59248f411e8cb90ec61f820b6c81f14b504be4918495092e09640978195067605b4409412f892e20b412c8195067605b417680d106921354271891d11be24a448b890b094619f40ad81b12396169c37983430f6604bc413862f058a0804481482d832a096419f481385da22344428891113a406444b480d80ee34223f5c6fb24411ed605d91648f5706f48d681888f4b039c01841b582b606d462b4255814a499412a93ae8c8f1174691864704f51e7e27e829f10ae4aea20ac0a700a20324285856d082a165a2a1c001001604a221bc111086d15062a184b90a811e7601b80848a5314a4a35479b841a0932009c01312111df600994c08e5b004ca4b43db80260f6a395c013295507c600981f082c7004c0b14725802651d238dc013278d1c3e009943a8403004c10046e78026277234ec01319f916ce00985b28d27004c68845b5802616d231ec013251116a600985a88a5f004c297459d8026465a067c013019d050e00981428273004c09c459380261672018c013006113a600984e889c32f4c57644d3802644ec2bb94c087270fac1f6903086df0cc4494402f8b4600ba181c3e92945063608e818c85e700fc40842ef89e6017a16dc1bb29a5099609f826482470eb409140e5802608dc17680e48587039ca164195832a126c18142bf8df60dba10fc09509a506560ca8495060506560ca81db03b20c0c8f1859309c2242c68c88a4832b247c25088df036a076c0ec830323c6241c0ac82f305da0d240ea81d7043e3edc7e6823b0472065449186fb0586240c31e82be832b076c0ec830323c6241c0ea8fcd05de0bb40eb8fb7047208ec349890307261284176834903b6075c37f92170f721ecc0ca82db104d1a4e1768239047612841a48692843f247c10f82570583486448542bf83b6075c25082ed0692242c90b87b9032a04bc169421f923e237c0da81db03b20c0c8f1890702b20bcc014801b1112031410f82bf0582098477642c185da08ec44480d109420d2417782c112061a4e16186ff0727096448542c189420bb41a481db03ae0e4c48c825912161bfc90b86e70f661a7449242bf803600a4062888911be075c76e82618176244a10fc2ed1112034448f84a1036a076c0ec830323c6241c0ac821f0d2e08dc0eb892304ba1bec31e875912060b0415f878b202e13e41309222857f18f448183030df60bb42d180d10942076c0ec91e3120e0d241618693057e4162349c4a10e56205c8d142c185da03441a481db03ae3b7477682c124d10bce17982ed04ae0964444891f124616b68d2878f0a3b207c8d142f3923e076c0ec830323c60bcc48544e585da08dc12e42f389c24862162c7b323161ee41a480d1036e1c94162819485e30bc428e82f28607076c0ea8303056623f2181c693121624a418184e511be472c3da885303b607540eb828f0e1e18148eb893f1206247438d816d120d139627289070d2624a4181890b03b6075c2d688fd0e1e1c6c8eb89028e370b746cd44e583b607648cd43039216076c0ec84e5063e0c0c0b288de8e1f139c0ed81d509aa0a04a0546e783b6075c8eb44e589ca242a16dc62f05b51a7631a88268d2716b447e84e703b6075426a828f0c5a3684452463d83b6075c16a82d30b9f1b3c0cc835e8a3b087c28e42ed91f6094417645ad83b60754159459391fa241c18a88de8acb186c33a45559e960a1c7ec4545908a1ca40ea81d70b4221ec2e484db80fa14d410c42ed91f60bb426d82530849134e0ea81d709a50b0e17782c10586456a272c313120d138646f8311120d136e47d891304a6094424a892309b60bb444489171252034c37792b71092212c3f787bb24520f1448e816d120e1384127890a89c30c4c1ac44db8b1224a2176c0e90b6e0bb2269c55b043112ee15e8ef487a3076c0ea8f6105263cfa0b6c16d07a1121e0ed81d90656478a232c5b10499114628d84f30a7d113e02281111d260dea1aac6f31c620d5220fc31d15891076009868d0d22151220dc51f22e50f460ed81d90d260c2a077c1b5017603ba07bc17701ed0dc637e8e3a86df06e492b436d8e0e155c338436b842e2ef21b0c7a50ed90d6e385870704b90d5e38493fe86870d0c0ad8d8c8593191416c418b80764d620c2c32704b905a6892931481ab1d6405d829902f100963879470803b0c7c68b4013a0ea0074012801308ce246a009c025003a12c400989550c76236a009c8b1222a004a012c36d28021b7c1b7837108be06a42048e951e32009423286cf0332460c36b81a1090e007446d88d111921bdc0c488a101aa06d4164815b04be334418386851171037e20f842901b7037c20440d98ab619d200ec79f092e1254244801d004a036478c863911de26044b08979121a0c7c0b4889507a2341c4be40d9803a125400984e509a6138426d80d923ba46ac74a88cc81b30dac1b88449004a007424a801309a613841b5836d06de)) (q (ReplayFast.packedGroup 6 0xda45f584a9093e12ac25783dd1ad615841f3914d0f7e1f0c3f987691076531c4ae88e712d625942c584750caa00aa26cc4cf09b214342898647030e00246288d5f1af2069c6bf87bd09de0f3c37086d30ce212ac256828b1a7638ac6b785e306d212bc1ee93e91ad64a0c2b087c70eca25bc303896a8c8f12ac254849c89b300240d38d7f08f733241f2c2a91919069e004828b1a760a040d686e1095612bc2fc81a7246607bc16c827b004e11ec3798cc90d6e1364267850f0a120f946af8d791ad60f9c2e244d98da61b8433b83f688f700241458d3b0bf20a0437081ad034e48cc0f782d90eb1069e004828b1a760a0436d81ad095212b40cf81a70a06053c32383f70d661adc92e84471af21bcc6af84d907ce11ec1844647801212ac256828b1a7638ac6b78c8d0dc2111c95f8d5f0426332427f84a90956113c0b8849c89b317e40d686e10c8e09e2145c00909b20a3414585c79992084c0fc44d98012355c2e38291052a00246bf8cc909b21ef43d382091a091e9e00484431ade0e8c3d344d980120a546bf84431ade0a44664814d09b21e9e2d68d6489b30024a378c51007a144429a80090d6e0a0436984ad0dc212bc33b862d088e13646af8df5075613c41bd8c0f00ae4d5a3d0c99b132e119c4ce45c7801232321e4c99305ba2652004c5c70426171c14087bd03f20a843d09233001251fc6da927d0f921ce410383c918691e862e381f905421ef414087a128fe36d4108878f18691e8637081ad03de0b642e381f9050e1ef4369819f029e19dc515835f088e1adc108941b180e35143c7cdc710b91d8e673844d017d171e3c785c72466140c2218281035a12b40cf84af0de6053c35b876323ce1e9c6538c7b193a0a1422687a1190d1e9e2e392330de61adc0cf81ad029e140c2218281095a0a741438ce7017e330c22687a187ee156c52b476398fe0a7465d45c7850206b437081ef05b21e3c2218763053a0a143cc8ca7190e17e413d84470042325c2e384ff008e327469c851c8ec71b840d681ef05b21bcc3c786b708860a046738c7b050e330c2fc827b00421e8428185c707ee336c32987628f4331ec3c782810de61adc37081ad03de0b641438cc3088e3354022819f029e1b4c3de8677079e199c515943d24f609643d38cf28f1f1e3c67c82a118f51e3e14e829f196d1d8e28e948f08dd1d6613d801903d91d3614a91ec879300dc0428a5907911cee08882a925ed121e08784868e3f1c7c022803b17f11c7e64b8037182d1bce379871f191a0a5c648471f853a0a8c6ab46f3999231ec14c8cce8d6b339c5488c7a8c8f082416c462f857a2b8a2e3c4ad095e171a2ffc0451b89171e29283aa8b5b113428e87a125c9169e27f829d18f916161e7939688430114210457f8a9613a22a2cc01184a1476226917489cf32ec6798cdb19aa31046738861089a3582272c03f0bfd138e27e829328410e8e25684af0a4a0e8a26dc5e30bca136c67343a387660e8a26ec775195d136e9098cc285e30bc45604487a29a0114647447b98da35aa1fdc04308a90f465798a448793016c30143a589be13442cb438d8e6e1e721bac05b00ba180a1b7c0152745087e02e821e8687178c2f28da52426351219ac15b078a0fbc3f187e910160fec362847c85e32a1c55a42c59902277c18989e0858350a4154942484c30ac4a5e423f94ea119c537421f889a044423588010f961fcc45d416982d24be2100c6470282117a0edc65f06ea02763e287c1107e1c6443a40239112008c47e8195043e0cd446f802303b6087c1008487120e05640ca833105da027411b825d032a0c3427384d509c6137420889210dfe1d64489421f83b624a2100c19511fa0dbc48541db813a243c206840b1112008c0ca82ed1246168c48f81db09ca06e472788e9065e24da0edc2c105d906162ab8674825f0aa47b040238046061409788a4830b139c26a84e309ba249a097c21f121d03ce32186728047008c16f81db03ae240c8f088a48047008c07982a907a103ce01181db03aa3f2c14a83d08047008c0ed81d520c63fac1488f80805b19f41aa402381e60274206802d004600a400d891081e70a041768237032a139c26a812f0c5a03cc04e890f0816248c44488df123e0bb406885a303aa075c73184db0b8104be487821f0ab604bc0c241cb80fa08620c2c1d503ae086403e82ed1102235c16288d2825f0274205809d004600a427184dd025e070c244844307c61c7c0a8814f0752085c0d48d3f081104be27181950d6a00b4011802909c6006c24b8489088e50bc1f188c503b6075471793e9050a0a747b28f6907d23aba079c33304b902760978185111202740dc86fb252d027609780f31112245c0c281b905da168c9078c5f0402498490382ed0b5a0f1c1e4836701a2072c8d18e63249e2e9440b803500ba13b428c880b0b2245ac41c8681013a0e9423d4201911204bc0798917241e061417686fb0b4614743c78849234a4b442e484ed04020fac9274201a9a2445c65c416d8872117a079c889030a06e409786fb05da03cc92b80d10b46171c424874b01ea00d4420918b0fde065418692b51c9e0bb4100891681e7245c07981b90df64a6c2a2881c81e7245c17680d10b4606e4727816d0f1e08fc8d2857f0b0a1bec25082f10fe21d3407a80f300b621fc13042f185da) (q (ReplayFast.packedGroup 6 0x2437441af801206ba0d6c0090bf64eaa0cfc6b90b31054e3928672829b00242b984d2805700fc01e8f3e80131b4c3708009029a110c339802b077e06b425484ad033e07e20a6c02b077e06b425484ad033e05340a981f9829e46f20a9c6231d520d0a0a6c233029900263cc814d047e054c22681f906ea1ef4004828b19f2197c26c437588860a2c67341f98f7a08fc0a9844d029a07e493e87c10e320dd42219233026635ba1bac14d03f21ef4278800906ea37bc90991ed1aa50dd60a6837309e2002432f91490bc211240a68009095a12ac21f810923bd08fe0a6823f0f7a13c430183750516336c0fc804506f61f0438c81331ac90dd6534802a851711bc0a6423f895e00ac1df84a9085d054e11f828b02a60e243de814d00124bc4670837503f10e260a68373070e00ac0048e25241a32b497882110416139a0a9c4ad09520e24754815323790dd60a684f1079e002493e91df19661efa11fc0090da612b437084af16f22e6c1ba802b012a08fa145c4a9095a0a2c1c48ea924b90e2601580090da612b4370838916de0efc33b43898da61b841bac6230ce50a2e0d684ad033e12ac1e2814f14f10536145814c847f12a425684af047e2f22145c02b095212bc1dd842e829b1b4c0a686e1095a12a41458ea90ce646f21a1c00914310a2e0158095051612a42578a73051605346da83430056002436984a90dc212ac25783bf076a1ef43378d9909de197c4c3837517be157c1e383dd1b3d0dd61b2860d109e21543b48807071211a2145c14d00561b4c370828b077e19ba145c02b077e0a2a11fc4ad095e08fa145c14d1b6a0d0c00484af0f7a13bc32f860d10a21c642c28ea914ea05346da87bd0cbe00ac145810513390a2e015807d1cc9082628f8768829b3aa42238d5f0056002425484ad029a46f464b81530f7a0f3c33383fb0cb5054e1df802a829b188c22384431b4a00ac00486d3095a1b842578be315da19dc1db8d99089a287a015c47b0dc20f94369814d0ce606b40cf81530056002425484ad237a4bc41048db5196e37ec21b420987ca00ac00492f109fa4b141d1800b06ea017497b87bd17ae0ebc64e414d888600ac01c8009088e4bc40048da5029a325c39a8753152105369bb936917ad00ae0a68c7b029a00ac1048443242611d467c4209829a2ffc01582090f7a335401b800919ce1ad408891f705161d3c25e87630cc900ae0a68bff006e00242208ce715221d3c3a887cb0fe61cc440193770056111c67c44d989b64522104c00919aa13c48fb8ce70886484c67c82091985127e3b6871926c911ee0a68bff0012127c23d92f1182d11ee0a68bff09fa00242208bf9184a010c2f1811109b210d42268c1d075e11ea26cc009095212ac3fe87f30eae213c8a593e702e21a5c24e449f986a111c60b814d08de2ffa136c5ef04d911ee3de83cf289111d66618c7b041233521f2cc8d181e05341f28cc888df002497843e5807200241f28d5f08de1cd43a98441152235ba237c03901024da4923443787721ef21f2c00909fe47dc6b78443242635fc1048d3a874700e461d420989f61d320c8c5e5057a4bb4891949e829b394c0a686d30dc2084c3de8671140a4e240a6c14d0f7a110c00484470e3e08245fc8c17184a2a440c8874f03de1f2c2a283a318390826223871f088608246538da507ca4ddc52c8dbe87cb110c00484a909561cd439c87530f92049ca2c817109ee12743598de8841305343de84470e3e0824145c00926ee1cbc39a87cb0ea6147454883a3193908260cf81ad029e111c38f814d051612b4257820903221cbc39c8c7f0f961f248f3837b193a12e422692f48413067c0d6814f051612b4257819118fe479c9b48c9c8323067c0d6814f0f7a002425484ad0dc212bc0888a9123be17fc3a784bd09ee1fcc21b8209143228745e98aed257e51cc5138191144508260cf81ad029e12a425686230c5246f410485590b323472145c4470012325c548874f0ea21fcc398880326ee2f5c23785e717c60abc6a2414d8886002429a81f9029a111c38f8c171b4a2a441ba94be829b0534221828b06ea21743e487390f390a2e0228009181e30940999435152108ce1b98448834f320c28e411580724ae48c7808082270fb42e240bfa4b614fa049c04901fa4ca2040c03926ed00ae5f385e3093e02fc3b1805d08de10d41c8846b01021974089811501a606e429c40098012069c6bf802b1aae0a9415385c6805700240d38d7f08f6084c00484ab095a0a2c69d8e2b1ade069c6bf85e306d20a0425787bd079e13bc0158093046633248d38c5107ca34940e884751af2388c6b5947f0ace357c3b491b688eb00240d38d7f09de0f3c25584ad051634ec7158d6f0bc60da45f2882f271214fa1f2c2f5221e0ce400b824f045908ce00481a707ca35fa049c009034e35fc3de84ef079e12ac256828b1a7638ac6b785e306d212bc34b86b91af208cc66481cd0552024c6289389231a18246b58dd5109d08ce00484ab095a0a2c69d8e2b1ade069c6bf84751abe1ae46bc802b0f7a0f3c2f183690502469c62888610f7e2f9469282f5221e005c00c823288eb00240d38d7f05023234154947f199100ae0d386e10da619c40048d7f051634ec26c847b0d7235e434b84cf0f7a12ac2568e2b1ade07e42898d5f0936044427783cf0bc6) (ReplayFast.packedGroup 6 0x252e24a85988b8f171c204494785020cfa254c1d9095116a636b863f0b5125161d9807a845308a412649438b6e397c0749464928316dc49fc0e90499173e22e85cf08bd24f628693ae927708cc25586508c9b193416a493989e213dc85e49378076011470f493582ee049a499c18719b924c62b98577051524be08c827e925b05bc00446118f8a197c32d460b8c2212f4305492b9b12049a435c86b1e0d24a6500886313e91fa63f48fdc924f046413e492592462f2c0654923838a1c2c1af491d923a0ea220fc41f16d22aa418f8b7692430464297441f883e2e3c1908ab6883f0c6c20f491f9fae4b94805491d8ef212aa48dc62b09d12466524846714a111e60ad847892070684481416d82da46f248bc34f02324a62444c6df111123b626691f4918f01148fd4119823223b2432c709118d19c637186d50ce1215e717829d0d47215c43283eb07da3e4a2cac50908f61a8c2ca40bf89e602fa45fc57107b915d6a1385f9023b047408c88bf04f10f3e54983ce8ae315c42ba47678ece114248acc4d07da35d2484c04712110e4e81a83931dbd244e362924a9223233c584490f87fe311c981490d8dea36b2445c2b911160ada485c03d1d9521b6020886c921300fc0218eb4920f0c7c5c14903833206220c8c2a10321121e14a848683e306540f848878356221a3cdc5b70f3523f602092dc8ad316bc2b448fb87761f8a1bac1ef06e90046277801081ef010c07b48f985460a947c048db91b62c522d4c25b004616a247bc2b7031a0ae247aca4b147628349fe8a46907320e416e8b8091e7253c52648f1949a288416e8a3291df286416e8a2c91db04740d7441b8bca106a07cc16701f123ae73783ed1cf123a62c98460912b0c445c345a98b522252473c8e71c1e0f9c70a48e787da0fa474d46f18de24a3a472cb2516120b8457a48e3a7f6281243fc87f046523862498b4091af2bbc46b8ae4862f0c5c5b548d591aa27d2466c8cd280a2c5a469c8d31621237e15b832b04fd237605783de91a323444fa48db953e0c7c5a748d986222bea46bc31f151d2356503831313e5234e9fb8b4891a3281c18f89d8919f2c9c18f8a96919b0c7418d8aa08e571b5c39548b582c622d21bac21d06e923260d080b302850c1618481670c8e0c12462c27b23211b860c686e091870cfc19d826f247121b60228eaa82830504436441d8e4a107245fc34d035d1dde28d87772645046e08d84489177135c1d54173808e05ca45cc2ad07ed22d62fe833a9163061c90548af8272053a456c577045d22a602e805b2055106e1b2841a914b4d441f590c49143148c328489f858a27aa44eca5f145a0b8452141498c86052216bca6b05ae291244dc45b0465225e013822c912b15ec274486d887a117a353c5010b2d0fee28186a707f51a36185868d10d9224628183cf0c59223e0538408911b089c19d488b84de0cea440c6df0da219ca009c68d0d22004a11fc34d046608fc440472b8af61caa444c6d711112106420846e85fb15dc17e48898af61932443c1190c8d210e00f8842910b00241d542fd85fa08ba358c37500e11aae35586b091073fac7e582951e7d21167f488451efd08068bb820091031a34274487f9b2a192c274487da2320212437c04f265121b634884e88d631ac4119486b8cbe3c0a432d42b1f4d215e75a8ebf07ce3ae21d3c4ab074d1936326864909d10bee11b82ed06a2089417d8139035d214e26f827e8aeb15d41194849888e19d2422c29120c1210e013814890830bec0d7483996fa0b7c5c546e18dc206ba2e3c0770b8d20c641886670cc6437a418d0970cbe424a216c66109de10b2416c65108e91dfe8e4827d05a5162e8f1877f0b15207e1b2836721991e9e3d38f10882b10548c448138e021aea406c18302fe06ba403c29d25ed1fc602893288fd3425c1548f728bf7515c32f85fb0f811f8e2858d1e8f7b102421247b38a16165a04ec65f013a515a3d7c2a11fe91e9e3308f148f330f9406445578aae1c1c8dc826b06ea080a080c163035d03e608080f9035d1d8e7618ecd0b5a3b4209fca7704f204fc16447598c4636e20a6c14d0ef91d4657c8ae115ca0b84576474da27e4b3a38fc33f27aa0ada379c021087d1ba605980308ccb0444548844d0cca1d3a370c11902911576a118a8a85930b2416c85230ab91b6e2208f7a8da713e427e8fb28d1f00fc8aa868e8d6b164c22f468f807e210a337d48f08d1196e40284688cab1584a6b41538efa054a323c3af04f5181e15e8872883b0d3420e82328c07113408885e30ffe14722ffcb25163a119c59045fd82d6059c01845fb8e3215022e3c45b24ed167605783e28b1707ac2cd45858c46054415c82150ce915a61ea868f296a10222b3c1c30ab304f40a74545864618e2072c0e50499090e12187168a730ffc8f3452b89de4432294c4fb23f9139e14a92ec815b02b40d741858c46061226dc1bf02ca0c940c444d996462c642c48b2689a70aa497844af8c8619da256c16b035d0026004880c8957002429444a98012134a23dc0090ad111d60048e1c88df0024621443780123602217c009119d0fee004946887cb0024a0c43cf801251e2038c00900e10f1e004947c876f002468a43af801217f208dc00902350e26004917e86eb0024295434380121672145c009227508fe00491788467)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a662e986a682930f1c0a4464b8c963b3a54bc4970fa52a3e10b815093b32a3c4ec4a9580fa0542549c20d11dd2a3e31d8a9686af190c1ab4a898ada1e1a543c09113ee10649e74a7987664f1253bd40905aa17e427442238ac6088a436c90910d90bde17b91ca805f512c01742df85020b7a537c34f00c223fc48a45078a0e469a535c20511dd29a62ec936e94cb032c52dd1c50b3129661c0805494a7020c8e6931494931bdc5244a518fe610ca525c09113f1284e12b82510832125424b825b1425292637d8b4a948f168c904477b8ef60e12510cabf17162eac00e8bae92f302444bc4a17812228844318a1692f327e44bc85b995b62cd45a093fd1601164e04889f6875f10649894315a6722c4a08dc449023612444068593087d0c3e18783150fd10eae22483c10b720eaa180c3af060208ca379cd13162d0eae37983aa9483146c0fd495d9c0e02c473446bb8d762572368d3b90a7d1aee36886d90d7520b61d29347105928ee09b814e8d871b0c3344a3387b21022474c4ab0751239e47388e89457026ca414a278ac62822160c2c12112404c1488fb294474fac15c4a1d9a7a451250cce051c0e10b470b4a1396462a5c5848ad71222136491a4311961a2a641888afe941f0ab43464a0d85464bda504c4f50b2245648a648d7919a235a496c0710431120e24188dc917724b41f590e6862b2bf418a8a948b73115c2dc48b5845a08bc452c01f11751b3645290d680f701ec45a45958dae1b342ca464b9c364c0c32591b490a70bd442993f48c1313bc30449eb93c2403c27a901093c313cc27784ed2025247648e8b148837043c20d46098cbe1822323c7690ff10b6e16d86471499121624283de92bb1aec4ae892891d33a3c74583eb1c1910f6013843d11d10806691820093bb032c0c1879893b717644c885ea8c8f06e44ca427784ee191a4d5c9a5134226b44d793fd1355265e20b859893231ae4067498d931a27824b8d3c9148d24fe25084a5094e2f221bac375040524ee333927a921f066c0d4814e8a8f1c9433b854702a5221639b800b010918562a586148a9b25c47c1441d8a9a1072396d3330e5920ce1da890e8f5f192c4cb44af8e1212ba114c0e104511e6e074879a827f17e409f41f7852a07da395c4ef10651ab636f872a883b1c1c20e43fb8d5a0fea3bfd3a903524a9a328c8ab110912b6256803087371ebc12e41db89de076a138c45b035d033e2cc84950ca20ae428685970ada1664a0380cf1276474c0cd87bc819f194415c81e9268e008c2cc850d019e4ebc15a83a512760d2c7fc870523a6032c1098211032e1dfc138839a9277194415c850d275e501c212825d040a24fa442d1ad07821a1c44246518c7619423bfc3c1084a10141cc893a8ca3166424a912f13ba1944127857d0efd243603e93728eff2bb448686f7143626444ed8a231b5a2822328c9dd0b321c141a59347074a0a6c286910f28fe49c42cb93af003211ec3bf86510892115c10983c08eff474c0cb8199040a1dfa4eec59d0a1a4ebc2cc8495084a0974102894091f307f412e47e9861e2b922cec29b13dd02ae2ce80ab15a11ebe0fe93e285371fa44ee829b0f5e3d0214dc29b05323d323f4c7e911f23fac1538f3e92db1b3c4b649df876610224eec29d052e0a7c7c7439b80460e6c1e049bf841a47a4101496395da258ca0e499da68a02ec3ae499b877605424cbc39d08b91ef63de84289327070c08c498b875a348a4bdc023075a25ec21247bd875a1ef24c4c0192211261e01f92a084ef0d3413b498580de0ed4686472d80464e7439640f9869a03e24c1c03900fd25fe508897f142524ae495808493031b14903497f88ce283a486caed16a62aac5bd8b73121a26fa4becf6525ca3e52483c03b008a386244ac7df228e4cf2178c2f1112a241c174831905e125ee3d2840892f3218c47a47a581c61e922dcc47b0b7208ca4bbc5b308451ba608c843688ef168c23b41f180aa07c21cdc4250736101c1ff86e8912b22545c649758d9e1b5c36f887e86930d24a624973817603c24b8ceb307d23e1a4b7c3e91f5125b636b86df0dc621fa2cec56d0b39047608e827a92d748448f9492d87d20fb487e42e385c62dc248ed219168d0b8e5d682e31711189602d851b0c49008648e801f004224b24b4c9b112cf02ec54d48ef82a223ba4b2c25b0195258e4b182a105123d8a4b1cf8f050e4192494c0cf0d7520e600481af015200c2170c83905c102b605480ac85c32bb45b082e116cd15e62bc8b1887930f244c848ef9252105c4fb457791de290a180c3010aed256643d8ad901e916a632085a881cf051407349499486256452f488f8142223a1d0c3ed12910b7e4f88a0505be27ba073c0e7074123ae4758e08929301044a4496189224e2a4afd15922c123260d488c8815702ac0d745339442257c526423f8dae14cc11f495f85c62a224aec6d70a65256e3119226925324a44fb49539486188c47749298bba08641e0840d12a609644948957a79e4f8c47f4955809e52724a9d4730cea29945de8511282124a612c892891bf237c15c4625a39e14f230ac6150c4a13a244fc27f02422c7a063c3e5018d16362c69106858b0b1444f8a53062229024a8c43908ae22fa4a7c49701952536359859886c31a5431c42e785ce0d840f346958bb2067a2bbc5770d29) (ReplayFast.packedGroup 6 0xd1402c8fc70426021c03c901500b601647e3809101da414c28d904504ae51fc825803b058d021e7ad8079202a03b49c387350ea60a0404381031dce24d4824408780f2405402c8fc701da021c15882ab208a415c81e8f5b057a4e1c3cb84e6810f01647e3810b00b23f1c043947f2095021e03c90150a36016c04880ed007613c4041872f0e72444c41b93230a7e0aec3298257144a411203cc059040a3f1a02cc05908ea414a02cd0451eb60a7402180592096025c80a82ef0ee6176c1058e5500f2415c2228a9120a101e617780bd0ee101661a28059209e017427f80ed10e10166076805907660ed48298e55208a021c7ad4059812e40542988079075e040c77384ff04b603b422b8b97172a1bec0828e5502264e4402c82510f162d6223ac097041a405222bc097202a48fc0818ee707da415404b90150fbe096c23a845704a2225223acd2d08ea1662043c08705dd025e08281ef1caa00e4822809720ae111c82584ff26ee1cc43b6805f1eb510160bb89d8868b041472a423b889a05a20efc28125c5042e1099052817b1d4c01b82a1152211048284097a08a03b404b87730e6e405402d8982812f13f401c933e810f45c4043407f80de0ec404b402180fe3f6c0109071008e162c84484f92486077a010c07f1fb6162c84484f903be1db438c876b224202f480d81cd1aa235340858ef70206480402890870a361cfc83c812320fe0d9c2b087691ee2010c994903f108e46bc3418021047616ec29d858d0dda18c41a28829272617c414793f880431cfc83c812320fe077c3b5912102163bdc0818051265240fc8d782e9013e162c8448561075a44e48938d4f0852108c1fa840507a611cc24b8495096e12d43a480c71136008239fc1df0ed61f2c39f410b80fe3f6c2c5908909f2077c3b7883b0ee61d043b591270f9600fc0858e6b07764d2483f812320f21cfe05e901b08821474841410b90fa01fc7ed803f0b16422427c81df0ede20ec3b987410ed6449c88980bd20364d2483f812320f21c8c11b810b0e2e40fa085cd4d00fe3f6c0ef876b224e21f401f87730e821dbc41d858b211213e49a4907f024641e47b89113017a406c391836500b602c4890930726124f74a668239047622c40ac81b102164a1a2c5c1df0ee61cdc3b580bd203601fc7ed873f11f639ac01c805b0b1603b4041458b817a406c47d8e6b00b601fc7ed80390bb2142c9d7903f082a3bdc43e842307ea3dc44589079024641fc1b3858b299922c605e901b0f96467243ec07f1fb60eb41dc9079098a421a20ac5d919ba16640288bc5082a4e9ca27849912f51cfe83880bd203601fc7ed873f210e085c735804703be1dcc39b93768e7f077c3b68719017a406c099906283bf01fc7ed873f1dee00fc0ef8f71053a418a39fc73f210e01fc7ed9201195e41c239fc07f1fb613cc9ec8f708e670124994450789e6127c92a44c589e64d0a086c645188902f603f8fdb04163dc483182b7053a05444f7407f937e02f403f947f20e2043477b804f2616422426285070e6513161f388b120fd04361099087042239ac102807f28fe41c403e80bd203623bc89e83ed033e422205ec0bd021a2f2c4ec807f1b42248c4c784c5042239aca3f907104261cce1029087227a406a262c0bb124a3bda086c07f017a0844735863928fe41c4109820504ae0964843901b227a10a4067908901620f9c77b895520fd02f605e807f042239aca3f90710076131411b82052036016c08644c580fe51fc8389063042239ac10982050076421c80d88ef00b6146c12e80ed01220b1e041872f0e72444c41b932323860aec262407f8426421c83182111cd601fc84482c71dee02c4102901b227a41c406b80d902a2442a2c5c1110882420a163c1031ee20a04065817104220814735901b006e016c495407f856a01fc77b81d1a7261ae416340bd8426421a03fc5d900fe084410982051cd6421c80d803500b60ad405e825d046e043643e934a817b0cc42cc407f8bb2252c81f8d511a9a0844102825704a239ac80d805b021a419401a809101da02644fa807f0e661cfc05e858b2885043602d8035012203b404c81d1061a44cc9c388a7140627d44f6872f0e6608e4389873f0216043405e81b31ada487a4dfc2111cd5252e2ec856f14b924b61dc80d689835154a6b876d09824c1218cc09922221cfc41d930701860c64a68487f90fe23a2494ca7f24a920860ca87010a92154449441ff806207fc13f47e98d9e40ea334c6f90cd1171e02d931e8b1b13e42c6424984920862284c5d309ab4d1c96944ad842229aa0b6c03f265a4a2a055c1a90b8d01d62ec894b0bb202ac03a8428815717640558598823b20843338663202102ae28085090bb201d433a899080eb1764285850d0a0213340828251043207bc10e8075081e0f044df8599282612b48f340758bd6125408e85eb020a041c3e980750a1a140410c81ef043a094428486750122133426a892d267a068406d816d0155135603a85090a0219d404891bd095b193c23a411d8bb21664354819f2262142c28685090a02135426884cf020a095c08180fb020e094410c81ef043a19d414d805515da20c43f492c7023a046416781ff09592aae18d89d8925b09444964aa985a21ba24a1c94304b92a8646b8830953f0814081825d274e039254dc3b50851)) (q (ReplayFast.packedGroup 6 0x49543b587730ede449c3a0883b09ce3e8433391d080af3ec402b81471e9a136c0eb8051000232d4081949d0fe20324065836f082a3ea47af80a11f6649543b59121235e211c174823704ba3fe40df879902e61334268820302ce0b3c15b93bc82e701f489c83ad0455051e0a38fb080af01f47d880011f02054433a8667151500062ec8fb30002015c7cd8a6b1e9a05cc1d4c1131d8105ce02b800114d63d347c08f9b04a617647d981731ebe1c5c97e8fa907ce393414d828505ea00820b9c05700022a4c7d88e2d14d63d3426d82531f3617647d9825b0b7632d42b191530a0e0f9c3468fa10ba2177c0658fa9002e376c0bf81830996071429c4057800238b402b8ec1006a05cc7af85d91f6616ec12987171f520fac2b094d71e9a084c102853b1f61079615e9323222620bca4241738bba3ec42ec8fb30ac6000471685bb00ae3b040b98f4d22a6141c1f586af1f4105ce0008e2d006a17647d985dd1f6213b41028f550ade163202bc2530bba3ec402b8f4d028f144c043858b00db19d4502405784b601441b780011c5a16ec65a84db0a0e3e84298933d075a0ea40a389dc800305cc0378fa10d4e23ec341800104223d3410b8fb102e601b47aa806f1f42146402b84f30b763ecc0f28ec1007e535c9c785630ac208dc24f41e582e6096c1b741738d0605cc7d086a711f63ecc026825b000208447a685bb04a617440f28ec129ae158c2b0849f9ebe1c5c7d441e58192032c4478a9682e7096c0f28ec100921a0c000943102e63e6c3bd80cb072b06f42ac41e58d0608447a685bb000205cc7cd812311f63ea432a8fb282e708447a682171f6216ec0b986a88003000428b8f9a8003085c7d882111e9a13cc2dd87e31f66000476083eb1f52048c7d0849f28a9000612d836f1a3e133402682171f6208447a684f304b616ec924872119fe3e8428c84411f5a11349b2882f106e1f2c3ba839500020792390ccb50ad704f412d89dc8a2f085c7d882111e9a13cc1b986a71f4215ac1088f4d00de096c01185171d82044c7d985d70e41145e1088f4d008e085c7d8806f04b616ec65a8049286207943b687190a7a145c1d4813d13b907960f2939305351a9e1088f4d1f36085c7d884f30b761a9c9b24733814e008c024872d00d204e44064721996a0fa47d484bf0ada0ffc120887e8d5f048c7d446a984163d52341c68307763e6a341c2111e9a1a0c353c8350f8e4ba2341c2171f623e0433392f30d051a361f683e71d8252747d44683876a3e8233cc51319d9191ea5787e08c630af401045f18092527212ac04f0bd633742868255095a501c7fc8a9e8b8f013c33c458d9eaa146c41b853f0b17199c7c0453b9eaa14ec2b7c73926ed14ee26d8f4d1eaa1f5406b8441075a3eb428e8fa089cf0eb409193491f51136e7aa84f30b8d0b3e1678f81050a0082262c3ff231110fe06c89da883b01f41f2c15113ed01ae52d857880d350c499a806900d620321d5d059203a42442d6908c86b7085c549936e82bf057c9424345a13a110c851427189322382126c04502561e0c8b0422b9c5a13147d0414d837a053c0a8834504e206a40a681bd24e60594048820f20f62204115830b049a0d6c443422b811e053483d83ab064a220413881a9037a0244011813905f608ac20e825c8757024444c873325510d160a682710652054410a82b8829b09c40de8091004605440a692ab00924ca4009946c829b06f40a79273035215d413881650122008c2a48503069a0534346427182a2023c0de814f24e619d48dc81a904e20d1431986410122008c09c838184561df21a2c151011e06f40a7815124e619d48dc81a904e20a3c44c84db01220bec12e428f81221cca138c16528da15d418541ff8342069442041c584e208ca0b5c2b512c5059e08c892f03fe0b3c1f240db82ce083406d41678aca1ae435781c501b6024412d8167040a0d14a2993fa82cf036c10286b90d5e071424a94530a75036e082825b01b615bc49e86a70431036e1d586b9032a041406d91c90342059c0b580dd00620e041e086b901b6096c1d281950d5e1aa434982130ab60ae41a6830527c62a1a06dc0db087e096c1d286b9092a095c2ad84e70b160d3c9f1828e8b170244512853b8536285a147c55b0122041c07d8927051e1382273c6b9057110fe06d8311820a086206dc2570756096c28694070b2e15b406d83a50936123c24a857d020a02444f482510426159408380fb020610fc90e8a9d200a0c4221fc09104b6501c2cb856d01b6157c35c869701da207c273897911fe0aec9f18917087e14ec2c58e891d06392433084ef0bc6073c28d86468b1722a4a40872f0e6a1ce4889883f106e4c8c817866110e914ee78587a71dba3c5483b91130ff1139e35c8d8f219e3a148168f1100ba147ca40872f0f96444c8ba929d08960aec41643ab89361ae435786a9091e0ecc06c81c5020a024412d8219074a4d1c12884e728fe0eac1a7834d267628948ed8d5489cf096c9a382b5075a112498c83aa838b07141af43ab820a096c20783aa88eb497c6b34457835e0c245548232875f00fc3b34345833e0ae4177c29b15d90b6627485b504510b1e35b8c44844b1b7c36b86cf002a00640a4410b8e161c8205ec97508b9018e0058062812f009c00b822501c9021e31d913880f3232444482d880b3) (ReplayFast.packedGroup 6 0x21640918e910cf24002034c06900e6081e091844121e9074e09190f680d3044493792b300e60f0c03480b10246400413c90ce82bf048c7cf4069822e074c2f184f506d200d414a8069292a21a46a0807710e60e2c3a7865d0cae160c34c834722421fcc3b49145245e057c3d882210b4a20aa0efc1df1da6035c2208f2f04ce3bcc2238ebd1e6e4eec27a82071e460ec470980371a82198c7814207822e179c2d687fd1dc21d5c43482071c25099e0ef8ed304ce111c79b869b0595099e0ef8ed301ae099c88d42cb9e2209e6155947e84cf110479784471d7a3cdc08884f50bc6113421a87f3109e4f9c1508f0280e710841f383eb00ae01cc78e81df8882111c75e8f2f10b23cda039c42107ce01cc02b81df1f2e0a7484f41df88420f9c02b807303be43bc27c8f970086079c3b985db1522110c87441df88420f9c03980571f2e0aa41338e8d19ba05c40c390c903be4682133c0ff01963e5c154804302e2061c864916303bf1dcc07cc5db024d0336021881525ee22143b9407380ae13e403984470882000488081030222111c506939321bd031e22090d880e71104039805710b2040c15480c70086458c9c990d880e7015c654807308823eac0668e290206077c8d080f883bf178c3b8883f10ce03e69c98f8a819b0eb489c84cd00a233fa039c05709f23e7c0398e2908823eac2f1844d019a1dc441f8f7d053e1e4a066c5e3019a3e2c8b1890110cd033607f939280e7015c7cf8421007201742208fab0bc61134039876b22c624cc7c540c78ee6176c051d39f024d01de08785e523a901ce3e587f307220f14218405788420f9c02b8ffd1f2e10841f383eb1e3a24cc864807310de413484f829900ee028c836810f05d646bc3c2879504ce0af481940a3809e07b203bc42107ce0fac78e8933219201cc877869b00ee08447464077819601f424d8151140d01ce1f383eb02063c72034c111054e0b2c8a8405788420fac298844700ae110403480d70cf20eb47148e9f1d4e3a44088844d23d6213c8a889331d0901a622084471e9239048088ce9201603fc67683bb0222178c266805119fe400422684350fe6213c8a893931fe1014607f83bb00d211040288ecf0c96261406384070ad61ef202bc42107d614c4028844700e632a402b8f4903aa035c22083ad1f563e7c22680771eda033422e86b508be080436786d70dbe028c05280a103320aac22b40cd933619d48cc8f7c80ef035c1d68f9f08823eac2d682051ea501ce1f58531088e077c2688513202233a426d90010882402c0888077279621a43a780730fe6112c48f4077888e4044220900b0bc60444674803700e6112c8a384350ffa1d5c4348125050205c413d8279262e03e49ce4073875a01443bd807700e6203406644db83be144c28b84412015077e01b83eb0a6244e422083ad03be402c26d900083bf44e41d68441006e111c29c90f521ee13d40ef8d410cc642a229cc1df00ba1e7439a8753024e05c466e45319da6035c33c8441075a384c7978ebd1e46145e01b84db822211348f5872f26d110862108f2b0afa22ec7d284db0cf2145c74c44db9f4a1084795857d1176401c26d844710b243fa28bc0d708820eb487c84c921e1141e108815089cf174421444218206032c27390e71f4a13dc0b8818721aa141c87f82a70841141e86a8507088643e2283c11121620a6446344e79f4a33740b884470882061c87f90f921aa1a6c27388cb01ae401a273c1110bc60a9c8a8884f10aa1fcc2ed843510d2113474c83b121e1136e22090f889971dcc02182a925b10b66048825b255d057e342815e805300a416c41ff834607fa06dc6b301b5127e2789364890b00ec9bb443d803210f212ac255082b040c20a407f809a01fa0b0c13702c102ae36f80aa81c70dcc436408981c60222240c0af090908a62d88228887f096c0b343f586a2248209fc503027d0ea60ec8838860b0d3418242cf9d8e171477d42038aa615fa0b9c1b1036626520b3c075275d031630f854f0ce900ce01980c51c05058e8dc8d3f0af5045601e94d902ee003c092400180023ecc0b18f9b02ce3d341d4820300023ecc0b18f9b022a3ec40b98e2d01fa01241058f811eaa146c346893a82e704540b9422b8eea495208ac1671e9a058c7cd8217041a38b408a8f5482cf080c0b18f9b00023ecc27b82111c5a08147aa82131f62059c7c0420382c63e6c023803b1e9a0844716406b809e040ca4e400182c601ac00082551d810006035800104263ec2000c00102c63e6c03582111c5a3a746e382051ea90006035850d02c63e6c00083e90b2e15b47d4406b80d6040c7608f4d00ea058c7cd80010b2e17142b6896e80d700040358ec1087e2992035c001087e01aa0b1c1630772075e0b18217083a38b20b1c1731c5a075c760820301fe4e9465a81731c5a075c7608203000203fc2148423018e3e845e28fb3092a058c115844d08823eb2115cba3172216245d3416388823b3a063c0ff00460134037877b00fe101c09e81c3223e058c063420382e61a0c71641d782e638b41088f4d007e3ec4279800111f60eec7d994550ed61dcc3b787cb224e1d0441d84e71f42041421183f5233a1aa20b9cf8100fa3ec40a88675028f199c50240579f023ec402b8ec109da00d40a38f4d040a3d540b3c481239a4dda0a3c4ed006a))) (q (q (ReplayFast.packedGroup 6 0x272029c18b1f16014c7c1822f1e82143405a82cb0a9a08d6102913d1ea1014e1178f41006a062c7c5947f00a61764a3d8599075a18a47c282cd000108be0c58f8b0bb216640b987710eda20fc38c86970d66000432f8874813b17640c58f8b1f06253400085990d2e02720c5c1f90baa14041658217041a084c0c5821d820629942cc855b0d66033a0c5cf830a9a062a0fcc447042e38841068f5100b6084c7a08001258a3dca0c5cf511e8213fc710805b031506ae2c98578833b0a5c14182991e7905ae0b5819d16be0c7c5b1419d86420c6c5bf416b955e2a9418e8ab08267000c4c98988825b0efc4a24003826608bc10e81ef043207e41178133025a000c0d586dd069a1b540ce834f0dc60d441a586770882111c230814f267646f424a810519da0bc44c4931d099e134413f8235056e23140b541f982664b840968003035606743718441092e11840fc422f825a035c00141f38a2644e20e5c44d14ad04ce0e5821700061414096821d03561b8c2238441070a118400a92e7045e2fbc61b8c7318ca316c0f98132845f04b40018505042e0e1400a86e30356110423092e7088e24b410e822f04d20b1c63b8cf519ae4d6c099c5e30a3e04ca163c2171a06000c496812d088e11042828385002a1b8c0d5846125ce08bc134821d00b603b41638c990a3a320ca4042c7843a085c001812d0396340c22384410a0a0e14117892d04d20da402d8e0301da073c08889830e5e1cd43988713299a1d4c3b6809b1a92205414e84751a6909a66518ce31bd613f4066c2a9019908be0018067184107ce087811118964c6463241cba402000a0d2c97114e9062627c83a282e713cc9454133889a145a096c003077204b42238670825b36143718003075a06ac2318a87279e105c9b7408382e62632030c08b011e00c2001c313010604cc6138211066e0c4c0998ca902660c4c0418c27025a018405a81330626000c0418c27042233a46eb93d71bee06946a582911c9904ce0c48337031204cc6628061016a072c48a85c4839704cc0418268826706241ad812d03120cdc030821d069a0d440e581f307da373c5c28d330266078a0f9c041043a146c49d41cb8082087428d8cef07da24ea0d2c34d069e4e52099c76d0e3204ca0c4c08300060c4c10884ad18164dbc0488bf50312087415882ab186206446024189869a0d3c371834b144a0b1c19c408380060c4c030821d069e0d2c01d805b034a12b49b780ed012207cc05a818909e208bc04193910ca61cbc39c91130f924c8c0e58a2510ee24520e5c2ab039506269b7809101da08746b8818919524e1c17587391a961f24637914d1bed0bae10e82bd069e0a1c2438a15056237da0f9c003034a12b49b7831300c207cc175810318d10bae04880ed043a016c01d834f069608bc04186530e5e1ce488987c92646072c512938c8397087415881cb0c6235ea0e5c5290cc232220d2c31300fa4dd20c4c0b5033e375a001c313043a07bc0d281cb031249340018269981604b60828a688007069418988b300c20c446c78ce9008e441c3b5879100060c4c6c781a519d20a5c03093191bbe04b46544003852e34bc10e8d4b00060af417584c704d114c6541813286230c440768a6903110c460d283130622263c1ad86d50dc619dc333809513910d6e1899374862308740f78310834b06241898061042212b49b780ed01220692117c05b007613c428d86d0834b493410e834d069e0d2c0d2822f1b1e34bc6b888ff0ce231bc6a582bd05d628a2117cc530439069610e834d069e0d2c6088c0b180623fc3388c6f180a0af41758af0831306740d2835b045e0844256936f0a62304429c80b5031210145fa45398a62040c5f74531812203b410e851b00c213c41a5803b00b64e440418739106e14fc329810314dd08be19b822f19de372c030422f80c20d341a885310abe158c1178113197914c603083ed00820d6c278895f00c20d6c27883ed062608740f7858f0b760c449b7435b862637c4189835b00c233a4089833686b70c4c6c7819d034a12b49b7810318d206242028ca88627084c2988061043a0d3c1a58cc5042e2fec18988ab090a1cbc44e87cb22260ecc66b90770a3a0af49a943138a6233141a7834b0ab614e42bb85390ab614c41ad8ccb05720d341a5861d147a290c1898a608a73085c455453183ba0cdc29c853100c20d6c10e81ef042e30444778c0b1bfa1dcc3e38861232630ac5448c1e8a73085c1ad853100c214e41f683e91856307c28082ca8a73077414d8e4c8a63018427f821d008e441c3b9873709090d6e0308dcb042e084c0308531187a14ec29c80ed06b514ee1f68cef0bba067a29cc21d04262fec02d8539249a2c1c67745398426010410e8bfb197a4d5439e8731090914c605a8213066d145e3ff92f489b70edc33b446f80b61e7432f91cd0a55101e1f5840688430de43c0809e830711fc9c5411b8306029c23f92df07c2137c08d4077806e01da203c5610136467c41e94d8813f0bac04f82228763043c3b0438b8222287213cc279098e28220fac177007a043c2f282eb03ea04aa1a3c50d059715b42ec8596852b0174529427989ea183c8f7886084cf01ac7c3420986ca0822103c71708de22b4a0680ab0465074e35e86c282bf096c06d859880d3111c0ef807303a6057c0398069040e) (ReplayFast.packedGroup 6 0x172c09343cd9a5236746c18583102108ae081822a84e3128c25082708457176405a857d19ba03de2cc80638d92128c0c781930d82128424c849317ba455c4ea400f801e37fc03180f718ea078e2ec853881fb1f4c12084b5069503de07e8cf701ee377400783471bfd05ce2ec816681fb03dc6ee81731866018c0078dff01fa140425f857081fb03dc6ee800f059637fa07bc063001e37fc25181e31b66142c06b800119ee11046f6948901ee1fdc6c987db276e03f20f1c1731866003c6ff83e9079a1f8489385d90eea1efc74e8df90a02084c9d78cf703c634da0b9c22b02e631d2115c00f1bfe08ac07f848b0bb22a6a0b9c00f1bfe05cc6ee88fb1b6608442b78cf6891703fc4a74173842233dc115800f1bfe23ec6d994db098a37e463a944702e508ae2a9854f1b9a003c6ff88fb1b664c9c3e587bf25d1018e0078dff00c6062c6ee4063801e37fc0318df9077e0ecc28085d3186637340ae87cf0fb64ebc07ed4a11a6d018e2bf8c7500c630cc1da80931b9a34dc99387d92941018e2458cf700c634dca50822b0fc1018e2458cf70b0a36cc27f857f18ea003c6ff80fd02e235f4000829d00c6351a2c2c57f18ea003c20a8dfe8b07453ca50457f891633dc0078dff0ade36cc47d83ad077230cc2b8cdcd1bf224a4993456f89fe0c0a2b5c4a70942105c2068b3489171284245840b165a003c6ff85d90916103c2cc850d0596377412a8c7507d236cc10988491321155e25184a11681122e25384a31666003c6ff85570916265a2abc4a709422cd2007c5570ad637740918db3001e33dc0358c7507da0ffc2538b288ad715ac6d984f707ce0f2c3ed87c3104600022b5c557001e395c67b45579b9a1534619800f0aa7084467b455189ee0dea2a6c4a7094a01741c887d1100a128423541d789ee3212007c00f1b66511c0eb415d894e12940ae43cb87ce52320ebd36b03ad003e0eb803909f20f2c63a8c2f240237e425384a3094a1f2c89387f3266e37340918ddd0ac20f4c00784330a990f2e0eb84a7094a0f2c6e6805d28aa1dac3e583908797129c09183cb1bb9153e10b8df883af30cc0eb8c750a9e044c6d9454f83ae31d401f84f9077a37e42a78ddd024637342a8820b1a41154628c84a7094a01948838a7f072d153e0eb8c75094e0f2e3238d9083af0f2c6d980ff0776075c2a793931b25153e02184f90546079c3b587f3291215362208dec87970f2c6ee84dd809203fca4e43cb894e128c2b083e7079613743f040598132026c02c453fa77a2baa02bc05727bd14ee7ef83ed1fd114e60818a64880f3a5c7518ea11c4e38442038e828a3f06dc90d451788160ecc1da865089b71eec1ac44c18dde1d7a0e5d00303964032255ceeb1e023bf42d68eda8497092c12e43b1a1823dfc8308e79076242f20c8ce051c2e38047098e0703223822149ceeb1d623c0c1d88f06825f220c097800105220082097c293025d12a627c84f51fd506ce3bf825c80a327640d981b1134d000e0018050890f000c26d42078006081a08dc0030235115e0018456838b000c0e2447b80061cca056c003015902f600180bc88eb000c474430180060c0221fc0030dd10ea600183a8886f000c4a8442f8006249a1fdc00309510f3e00189308233000c08c43b7800616521d3c0030ae10e2600188be86db000c1e7435b80061b821a8c0030d550d3e00183fa869b000c448434b80060e9a1a1c0030d610ce60018556835b000c0d640098006002219bc00309550cb6001847a8643000c21b4313800610ba038c00300e10c46001911e85e3000c1db42eb80060e22166c00306850a2e001828a8467000c11941af800606ba075c24501d50b1e14f8000850736c4141820f02a10a0e1418da11b621914048863311f10a0e141870b1b621914106867685071914141814d257e230a141c28318320ce2156c14d06710a0e09d915f0b0a479415686451b6202441b688f884f3276446c86f284d3286c16e8a2e84cf19dc2a881528203000c0de8100846b070c31e422f8cbe35020fcc1c3029d05a615383ed0d3609e207ec43f019502fe507833a80ff1acc9924053845e3e0c02981f91f15014e0b48f4100a6388401c822f1f06111c000865f017e130c07e4053845e3e0c0298f8d077633b4287800100fe3e1432f84411f1200442268b9929862e4207ec79f1ee501fe1178f8319da13341dd80fd00fe33fc11a82670b76159c54d4235800608bc7c181231f0e0eec67684cd19fe014c7c683eb0469099e001822f1f0633b428780010776133467f865f0246014c7c681691e8213e4260823580a23aca0b4c23500a63e341098f8b09da08bc7c180d71ee60eb47c2866702d211342208f88846b0844710422f845e38841088dcb1e8108be11780531f1a099c75983ed1b9608d47a042679b963d040298f8d04ce372c7a082051b8e3d42133c37904cd08be7c58dcb04263d0207eca4b01da014c7c681050206388475983ed006a0fac7c18f87024611047c28f8901fa3e2c22693ec81fb041471080531f1a292c0818eb307da3e0c1f58f8702463e1402e80ed125a111c7a086d310e1014e0298e2111f6014c710809d01fa15340c5c075059503f60298e2111f63e0c0298e21042217147a0409d81fa17642cc80cb14ca024c24c820b065a0ed42128ff91285014e0298eb3082a)) (q (ReplayFast.packedGroup 6 0x46c6d781d7030e360c34d8497094612845a084931691060e01d804517ed046e08d818317ee003c25284a10a521f1440284690cc630320c1c183001d07d625384a5094211ac40088050f961f140fa421581fe1cb423d849708061f4a08dc21502ce32c408d8c9f07961f5c6f1411b83ae03fc01180490e5a046c2244215801e12942508e590a51075e0b9800f18b230e402282f318d6060c5f8821509a630fa0c1c4a509423964a2b417382e60f340c183ed0942075c2448b9483af128c5c9418383ae11040c141d78306075c0b9800f07063744a4c87fd0eea035c64f881519bd0e0e0c183cd02e612942508123086e12243e983d707062eec25284a10922123c20d43838fa615a476788c1017a0e0c35a44378946129459d8123094e128c21b8ecf14e110de2518123086e104c7678a671332125c05d89e4886f128c2508ba888372f6c565858901762f6412d89d2830711240eb8d9d0946128423f8b4103ae36740c18d2901320f342b1847f28720f8421b800f09ea12d425b81ad192a00f422c83ff1b2e09c46d48481041a350c20d8d0a8903348c10082ab0c7235742b380f311fd1166240838908b206ba21bc1d71b3a0f340b9800f19a613ec6d1818308fe34a4263876b22424c1c174848b1a8604847158d2307fe1f4c25a84368917003c6698173079a075c6ce848b09f6368c2638771107e11fc25384a30942138c2c4850117ba2f3c24b8413159a02ec4eb450188fe153a27dd499295e1ff2245c48b1b4652643fe8775098f205464a448b894611fc5c941d7801e0f342538d910fba05cc0eb871d2932368c1f584a309161224595448b8946129425094b31775075e2538d910fba1c74a4c87e10eea515406b81d687a7129c25293e4879b059c1e68daf02ce0f4c2208de687a7059ca4a8cb0879b01040b3800f094a128472287c5100a11a43318d768607129c25283030fa20f342868dc2879b1294250865f264e11a4a488dbc86071294250871d100a5264234865f1bc105ce0b98167001e0c0c6d783ad077237241388df2860705cc00784a7094a0c0c1e683d307720eec6e18c2900ba0e443e8871d077252642208de087a70f3425384a51b2e36a41df8c15006a01741c887d50e724da460a43cd875a0ecc6d4430386060eb400781730cbe129c25184a5094211a440091270fe63644a4c8d9d1b460ffc23f8b328607003c0b9865f094a12841388d9708d220043f99499088236f2138c65f094a128424541d7888233920b9c00f00820bcc0eb81730082059c0078e450f7e1f2c13883ed1be637241df815d185909c625284a10456102c2ab8439177508ae25384a3094a529c5d841d782e6003c27d830302ce129c25183b3045637cc0eb8dd28457003c02082f283af0fb41ff847f176505ce00780412936059c6f381d70f7e1f2c0b98dbd07660bcc6f04173a64e05746f083bf1845059e007822b02e6176462784a5094201d40b385971892198c2b6846918c6200489394a08317129c25184a1079905ce0c581730ad609c21e6c419081e2f3421c893e84e315b403a859682e717640078173079a13ec18185990d72362c13889d902ee327a0b9c50b031608ac00783ad077205cc165850082e70ee41d6850b094e128c25284a102e631746e1809b0cbe11a44008803224e2144a5083d31a56131c9d886970c1105ce2858ced094e12940b993270a1b0e4402e8c2882e71f443e788050fb652849da81731a61140625284a11ba636dc32f848b8cde4c9a1e6c18b094e129403a83cd077e0ecc60a8d9700ba0e443e787db0ba64ebc8c0846d9a5252846ce43cd8316003c2538da90cbe0f34205867516710f362508675168d07d600683908317062c0fa85390456003c64a855318710cb62e694068317062c64f81f58a72062c115800f08da140401e81f51b3a0bce25284a1091507d6007822b031614e423684ef0a020c0c0fa87710fba52841798d2883eb140423684ef0606026c25384a3107e07d43f083d3098e0cb434a8d82865b0a9c41241f589de0c0c3ba81f505e71a546c182f319a614342ec93ae83eb1e2427783030d2a34a4251871d228a368c01e8d83079a05dc15381f519a627646a191af0a1a09c417485990b3604842eb854f065a12343278b3c8a0311b462c804509de2d5c2ec883f0b321a5c0cf8c55054e197c305446d894a12842368c6318d614042e98a99275e0d0462486532942196c3ee446d8abe374c2e98a990682194c6b4819f054211b46c5455f8aa6026c6d485d3094e128c9928a990d2e157c1a083d30ca61f746ae883f0542182a2a9c4fb060514e6007822b0a72062c2a9850b094a33b4a3d80d7003215bc67585d315324c941a083a50e0230640798151198e237c1508a1e8adf0aa440a85d90ee220fc3b591270a161ecc2cc93af0d2e182c32983411ba6528469845539872129c25180d71956327c63c8a99013613f42af83d3130e1f8229cc00f094a128429c8441194a197ca544539801e08ac0c580d728f6142c67684410a7230fc633855317e114e6285800f094614e406691450ade1ff4a528cde819b13bc0668ce48adf128c8a287fd0fee1d5c3ba87db24f222dca508ccd276e32fa2a9c4cb116d153e25384a309422ccc2088b408a73019c61144c592da4ab225fd16d264d122e3088e4488db1294250817708da) (ReplayFast.packedGroup 6 0x12b42cc405981da01640604163888e2202006c2530bba096c33a836f0672003410c8bbd244d003612d85d90bba09ac3198641001a19d401185f102c61df2116c6f90a3d08ae36b864308e906461498190842b26dc4d089af203226b2107d147113d07ce14e82c683af0ee410c41938f36471c72f418f8dbe1744125922c831742e48558e79043e3dfa0c3c2450459060e11b82ed0b6905ce123940c82cf2464526400980120d22080c0090d9503de004882a80c70024413400f82760402006c25b0fe202941b7915d264223ba004c00f01ee018c0b3804500121294250846b100a1f141bd84f7001a37cc12a8cea801b059c0318045094a128423588050f8a0dec27b800f001a00241098cf10766078a07bc06302ce011425284a11cb22952051c0a71065003e07b8166801b00340b3800f01ee3362007c00d001205cc60d80ff00c6003c25284a128de361c6b1829908d620243ab80a282e700340b384a5094203dc2358cd9100a1f1442e82131b85059e031800d001e059c6cb844503e5059e0b3800f00c652542218da282cf00240b3800e80c70034004800f00c6325464d81678a1e05761d6913880c7018c221800e80c7128c25284a1194a018c235800514a22002037c3b500de50c208dc5030a4a2c1207bc4a5094239649744063894a128423584a3094a200440287f30f8a2d94218400d801a129c25284a103ad003608d8173023600346d4932700121f3c3ed816722b90036007800d00c61754281832d268e0edc145947680c7057425284a10a9a30b41078d1b0f5a0f4a006c15d077e00342a68c2c801b00340ae8009016a1754992818b00c6032a006c15d001a03da0aec217023605740b9c54d1829057627b800d001e060c1bd87bf0f9605742218c2281ef002408180b51bce33742ec80f68237046c007850f2272002208dc3bb001e0034222854d1845003625284a104e2003425384a3094a522421984310016130c1cb87d1100a002425284a108d232549008cab0cce322a006c4a7094612940068433086200140c9400d894e12943fa871d0f9a1f141c7839109720032004c11b001208ac0c381730082129c25184a5031e10cc2188193801612f469c8390831f05cc004822b030e010425384a50fea1c743e687c517e60e3a08dc0090456003c2218173194a153408d8c231bc20efc10a4009801e0bcc0c784b7088612d40b98373030e129c1ff84830482002419b834b0a2e105c4a681931bce0fb45314193801e063c17983ff048212d425b848300120d2c20b894d02e6061ca4a8cb107da12240c9422b82e6326c179818f030e003c10a840b082e2a246e4949507da08ac6de4215831e08540c342f3831e12240c3817303260fa41f68dd9031e003c3598997042b125c1814193831e061c25384a31766125c2058302831f128c2508b41031e1284596418f8326061c250818f04b625a20c7c18705e602ec0b983ed0326003c25284a10706008c10a89d3085225341cc818f196237241ea811b1be6140c2624383894e128459a84a1081e2c82179c193094e128456482f3133e103c55e42f3830e12840c989671585085625384a115922ed405d89d0832712442ab418f82e6061c00783e907da25346ec40fd87fe01bc07e4173801e05cc10a8383081a25346d7818702e60854179818f03260e0c206838b09461284248849b17c216245ee438b894612842488bbe8707064c10a83830ad610921c1c4a10326129c0488a728327061c0b9821505e6063c25384a30816105c24c89971b5e12345e78bb30b122f420c7cc95094e128c0c7840b0832064c2448bb28327276425380bb1359063e25384a30942063c5e68439292a368a0c7c00f0c0a1b1c0c781930d82128420783991b2e0e0c4e68ac302ee360c35b8bc30d3e15343a34383881e12844b442f3842a061c25284a105e60e0c565893f081e2eec05d89d28707129c252841908162b1c5d880bb139d0bce10a8173094e128c25282f3081612345e342f3894612942508bd5127e124c2068bbb17b61664a568bd8842b061c25384a3094a128410a8b9f17422e6c2098b91138a02ec2468ab8842b08540c382f30607129c251848915762e745c984130176271a179c173192a128c25284a1175210e4a498da284e31fd4401846a842b128c250849709222ea20fac2b128fd07cea4a8dbc83af07d423584b9297620020c3cc3902e63164022800f0886319ca44871d0f8a2954635807f0aa231c20b9c447001d046e25f927c819b090425a8232801f05cc066811b001e1104633400f82e6033461c800f094645143fe8775030e205461f4187823624b406b811b001e0eb41dd8186819b046c220811b2402003c25181d7019a32ac6f0803707160a0415492e319d5033603e811b2402003c9da830310020eb43f981f32932033465241d78236480400781d71bc2308c13883bb19da36f410a84cd0007000c67f41d78236480400794990fea1fcc401884f03ae19e467684eb276a32ac39d8cea83af003c2f1811b240230a45fb882505020aa49718bfc830f10ac181411b89461294250811b030e02440eb8a81087229ea0ebc091094e128c209848914e1061e0c380cb03ad059e05380a508d9046e08d8c95001e046c6d194990fe6213c0b38daf09ea0bcc5dc86631ab90bce08d800f054235720c3c00f02ce)))) (q (q (q (ReplayFast.packedGroup 6 0xadc138835b06a2222a051c4410552104c1dc850526f6095c07d8107024a148c1bf80a3070a006c00b8235088e09c406b82b7002a0d6c24b849511150aa61dc8505024a035c9bd852508460aa41658cfb0326111c71942cb85520ee4211850526f6149c4a08cfa855314141dc812526f618e4191871106620bc42448778824b0ee406b850526f6149c291852106820e1400d8019002e111c1548257085208d431c8711024a193457382df025d0aa622383b90a0a4dec292852106820e1400b82cb092a0ee42828385002e0d04290937b0a4a111c16582e1055109d613a89c285c3094489480d7092e0a6c46b8acf0a7e2bac572923513b10b2e06b842901be02441f18491091e0cfc2ce42a999f614141dc8385002e10a4211937b0a4a0d0472f848907c509ee5538aa3155a06dc0174275938226f44dd89b90b1211da11dc40700ce385210ecb7516d200bc5a841e7843a0ee428283850036079c34985d3264a142495f87250ada125406f421d877214141c2801b03ce1a4c00a852525ce4dec32182cd2649079e2e983a483c7010c14e936126d1069e03281a70f39046608c827b09a2347a092c23305f20c4a06cc15f129a036409241d185360ae45508aec833f12544cb414584ba083423241258b3203064a68990816f09d492c8202816b0af408781290e9e444c3c88a3f2539028e230845d028a29e2026c0d101ea480c9644003816a028c00182111d8d000e22088fb014619e47f48105009a4ca47e18563042e3f9c1dd820b1f6a146c0e792cb00b227ac0158fe500060da408885e31fc21d943fd844d0869028e05a82170056111c2208ced00b2205427584cb1e02000c05140b5888202d41dd821711f600ac09280d719da143c02c80b71fca3fa47f380c1024600447f040b7877623ec0cf81d1024602da0e8c859215d067e06b80b507860fac060885921710496223812482db13e40b6412580b2085c0158675024a42dc32f8b30824b19d41dd80d710b204745cc40c19fd23f8c1f58ec6816f33b41dd844109d60ef406b88fb01463f947f08fe700223fa2051c0430552079c3b684cb0e32429c85b809d8cbe4c5203ac65f00e6440a005d2f70ee6002c1c64059805601641dc83bb075a42fc73d90ad00ba1e7439787cb2996028a02cc02b01ae3fac03a90bf09e60274860841d1cf6110485d811100b23c1c07f8a0d2726425a02cc0d71fd642fc279804328aa1dac3b9876f0f96449c3a0883b016e4d2402c40b78a3a082c81340a3888242ea04ec0d71fd601d485f84f300561f8c5e284411e0e42ec0a886750222343c52f8695106101d606b802b088242ec08880752182174c7f5802b033e0a6c3a6407582220da41de8e7b24023c1c06b8feb00860734254820d204e016c9b58bb70ed61dcc38985db016e049202cd0b5024642b2015c0591eea00ac03a8f7f0bb2067c04e82e1088e000204ec5d9033e035c223867502be033a03ac02b1efa01647ba80751e7e110406b8447075a08ec0004075805601647ba81dd00ea3ac4223810300024e4c17040759efa13b402c8f75065a00fc70f925501461dac3b9876f088e449c3a0883b05e60002015c0591eea48041dc892d088e1774758820d1e7e00ac36d80011e9e178c27e928b0ed61dcc3b787cb224e1d0441d80751efe4d247bc81230a3a3dda03ac4d5033e194c14d84e480b30b2c10981d11d6202747bf8075126e387c1b98f7d03c608747bc83e91d3a1f243a183371e7e030449e819f16320164181433783a23ac419b821d89e20744758809d1efe01d470f885d0f921dd41a3928b1e7d078e04e85d91efd074604e8f7f0bb202747bf821d03a2040c0f1894d060719d4067421d813a3dfc0e885d30439027604e89371c3e0d242a887c10e321f243ba83391d620dbc027834b014e02947bc8f5702064e4c1818f73000210840f68f6086df3df49d68f3e86970ce42e38eb08693084c165cdcb1e7d027619c8eb101fe0b2c1f3809c86730fb419c8e1f05970844165433986723df41f680411d3a044c3e48f3f0e7208149bb8f4e81fb0ed407e433990c21f243ba945504263cfa165c5c51e7d028e1d693431eed000e67684cd0776028c0014075842223ec03a8f74813b17c47bc40759e7e01d404e82cb1d620cde3008f78865b3df433c8f3f19da143c000802b077613b49d6876b0ee61dbc893874110760bce9a482f31ef10c0e10982051efa3d3c32f852a85e70bcc29a86050cea197c0918b99088208ee1dd8e1f1eee197c277823b1ef50bce1f583ed1ef23dd422081231ef600447bb42e18c0a0a6c15c86051efa19d497f42ad855a0cfa163c33f0af224440658f11058e082c1088ef91dba3b24333845109e620dc3ba805f00a50b1e0658579067e24447058f110b760b1c78a85fb1e12035c764824500a50b1e0658579067e24447058f110b760b847858519058e150429e865309da0bcc78942c780ba20d439b82c685e74e0494f42e1819615e419f89111c1616ec12982f3149e0b8427584ed0b363c4a170c2e105761ddc76e87df1df24a043338a2085c30b8477c42f39c1616ec329826b0a824cf441a8edd0e6e016c163c79d00a50a4e4f789f505ba27c2138c0d70571092ea3f84ac8027004c8dc4197832e224a123c1c124e5091632f80430552205422a8771098620fc41240c18d66) (ReplayFast.packedGroup 6 0x73c10440e381c608aa054c0a9030d03fe35b88b880df03fc03742df86da13a2165c1950d7505260a48232810f07ac04340c5818a151a144c28905423cf2160c00100420a1c09742bd857a0bd47638eeb05223ac215ec2f5057a0a741428eae857b0bd476282871d550aa605d89b7136626844d285890dde168c2e186a0815f02bc31d81aa84fb02ec4da40b98176268a057c63904fa0aa4057849504b23c0c2cc8f350a7e02e477981290cea3cdc3318b3081730a1c75e40af84fa18e4154824f04b2024401181c90e220af419385991e6a01cc38b8489046a0f84a1c80af035e221c05c83dd0816136215ec27d0c720aa424a833c8553096419885991e6a18ec26c427d8122032a13dc913241109d64fc899b163109c600b884884d31624260426180560a8c84a424d89e214c2124c269148908ee46b833f038d08ae4848ecb007a3d0a114c23323720fec33942258c2616cc145421f87ba22941ef421d821e0932107c0d901ad07fe1288ad483cf0dfc8ff41e3888e07120e3c3bb1a3e143c06b81c68397178c39541c7842e071615c88310cea0bba0cfcdc728ad058e0299433053a0a1c7e641578ab217fa003c663057a0b943d187a90f221cdc003937681ef1fbc07b41458bce46ec97441298382091c4878574821b04942ec8495085102ee05d89d881b7009c04b827c819f156c08640c181821acc33a849b019e04942bc80cb10d62c92067c6b3018219d42ec86b901b6033a060c5d50252036c09480c10ab604a62ea84950852049606d859281d7176406c40cd89f2428202fcdcb1cdd00b620580cc800b102c002839f005a29e4257402d80be00b40758005075a067c1da841900a604949c986a280bf0014244840b00bd00b60028489081600b402fd46111ba51441f084b5038900b60168419129d00b6002802d075a067c1cf840b14f212c402f8005076a049202fcd01089638bc23588090eea017c9f4411f84822374a2883e10389011e023890681d70c3420c84170c720e6c24b8443061a18e400283b5073e1064011802d092a12d408f86df01d6068c09485fd19ba2962094c30d087e04a2075c005023e116c36f86d7096a0c3431c83b5073e102c53c8419005a12540d780eb04924fc2075c30d01d60c84094c2b3062d03ae0d7830901d60ea208fc4b5061a18e400283b50d0e102c20c8023005a0eb41ce849509120e24230843d023e06840a285f50d2213a43158cdd025105161198307061217e4a1385731235047e18b8617041e0aca016c419092a159c00283ad0912102c08f922702ae00b452783dd025100b60ab8145023e489c24a8567000a0eb4244840b033e1c2424b8643005a0e2446b86cc82af18e40a2c11f092a105c2058213095e46ac0a28711049e0db20a2c2b1225504a62219147092e067c0168a2527d1047e2b38005073e08141588639073a0754288861709d20abc20b84950912102c0cf825d045216ac0f483df0dce032408f8279088e1b344fc4005882e1254244819f1a4610640b18023034206a409e844308ba530c24b84470dae071c31580bd000a0ac4a0d82610c7204a41088145078104a69c5913704f21b3416b82050755001622184190046071c31580bd08ba1b7c36b84b52986058c0d481a11a4610ec0a08417092a001445c827f08ae18e40ab40058886071c2238497000a33740cf84b1089604a40718e5906ed04a6140812903963fdc7fd81e3043e082c71c41cb8502010c0f38eef1e2e072c78d41e78086516c140875521d641bc87181cb8bde1992002c1c70502110c22384890816067c22581cb231a001409492f11d560fb47a541299d6a3d0c7cc897d18c245a2002c44b0962067c223828108d6202440287570e721f142a180051a020efc701808503cd001600291df1a92242c0944005800a0deca2d41e79c0636ec4ae41cb888610640e38281088e125c0cf84b10896032c71786a325e211aca2d88090eae35220e3c443088e125ca618163027a1064691843b082e1254244840b033e46ac52783dd038e072c4ec41e39ff63fdc7e785ad1f71072e0658e2f0d464fa49e893d3053a4ef405d92f11e3d071e0b1813d13f1058e221845e82af089c12e41538c2e080a092d1a913f100b6016835707a100b624a841f0c0a12245228a6d005a299a085ca25005503ce26b84cf26f5028e3bc82f0802f177400b401b85e24dea00bc1e7077214141c2801901ae347c05181250e12054400b8447092a058c339810b0c7e288c13b89ef09b20b0200bc0a3024a1c241dc8505070a006c2a4815309be03cc106801681e70ee428283850036164c4bb40178772035c2828d1f070a006c05181250e1215240a984df02a2125c0f38019002e0054900844720f619cc07983c7044a08ac0ab8423092a12240e3825101f611041ef81af0af605bc0ff82ff11ee0a6c46b853f00a60eac0e590d103c608ea0abc0a3024a1c241dc8505070a0054339822b1a3e0544112907b078e006c0a984df092e006400b80d706e614d42098083092a12dc2448271081206bc1e191d902ae05bc47b8941060a09dc1868577025e09d410e827b259a02ec3ad87e707dd09c6092841301d233ea092c3b901bf164c21440a3877214141c2801726f60d041bf85210a46149409280a30852037c08380fb04ae0f8c95680910922111c1c2801501ae)) (q (ReplayFast.packedGroup 6 0xd520a3c5350b3e0dc40db8593131d05165478a00827b16bc4ef4137951e1814521835514c104d608193e8810303a44ef403980725134040412f9cfa062486541298c6e047a093d09120b2422c84681451fb900a60148cfa823f19a442f8b54823306dc0dd89b0822b193451240f991fa394202fc2131c6a005c02f40cd888e39ba033c067088239d2064c4470cbe39ea05cce79176e409205ac4ff019902be52182f7147902ae187868b11ad021e380882120d1021670c84851e75002e27c800b160501d635688891141001e2ec800680d31c7c15c402d84b218e400083610e22125c4878151048e0704048863b042e082c12780af010a1514193802d088e000c08c803513c200f4034402d8c720704123871106c2000412c8151042e082c1278497015e02141938545012218ec2118197121e053c1888489005a03f42008887035a01d2016c0910382053c24b871106c2000412c863b02a2085c0118423048e18e4105824f015e02142a2808f0e1e02ac33b802d16da15e415e4085812218ec2118151032e008c487863d092e053c09b8311040e02cc07e83d7080206b4190849500e901a61a980690a7e3b5475f866700860b9a034c0691d560a1c1508ec502523b5a034c1f3053a0a140948eae805b125c04880cb092a12240e0806902a215640008259042e00b442b8aed007a14fc3338f34805b125c31c833d04b200040e0814f032e243c0a8809101961c44123938b287203f444381ad06161b5c016820b015e01d604884d90af23bd43b192911d7d01a624b809101961c442448247038209648af863b02a2243c2ac93e9084604dc10580fd080209dc0d685790955016e1f6811480af04943f4401d812223fa004ca03012226cc0348495169a00745a586ed092e002418a8b1306b21ee44ec87b5165d002604889b300d2125c4ec81b100b62cfc24480571686056c1238af7026a0024043401d812226cc034849713b206c424a8b4d00b62cfc141848915ee2d0c02b813502b600740048087162501a65a2805b167e01a403a809102a201f4042881d0e5226cc5a281b901ea0344043c24f15b902160a8809113662d140dc9251169a2c8c1df856480eb2d1402d8b3f00d201d45a28b1305062bdc16e886280eb2d14575805b167e119c5a5836b02a101a62338b4a80b7280c04889b300b62d1424b89d9092a12245a68b4300d22c4c02b801c80b7280c1ca8a03012226cc4ec8b2f00b6190c5249221103a1ca454a897280b7276450180911366016c2588b2f091e2d0c0dc813d08c60e1c1158b37223a10a202dc05b00d22c4c18a921880d3280c09e915e80b70e54501405781762cba01ec0b915d100d609782c1053e0a22000c507040a084c10882570c7224cc1b082590002035c24a849709b215e47718f1f1c2a1e3c79a4001840a084c108824f04ae18e44998259061a00d40fa947f075a110424a849705020c8c15589f90cea00f4000805900ae0aa4333827c80af385c7998ee5034e3c9a01ec675007a06443318a04807b09f432f82a8806b084410983c1081608140e487110c7224cc1b081dd0962122401a89f911ce1a8c02b93e9006e199c2388809100a1ce43e2937714aa0e4a01ac11f043d008626f88a1074d001e03a85bb04b20814256824b042207a40438069000e00d401e82b10556286402d84ed004202142168a371d5900f601a80d7050207a403a85bb22de02d470a8e051c1613b49bf882f0f22032401e8e16819307b42228e070c5e384205ac1e900b6111c06484ed0c4a00dc00080b500a503267728edd016b198434d88db0f562a32042ced91d5e00dc312405b9d7e3b8c01b805b010a189439784ef22263ce452081ed097500f63308de480433b940f28020806b177403a81df1e69001e034808704960a0410884ad040a177412c80c9007a00d4003903701f20aac7d780b5210903e62ee803521ba035c2ee903705024ddc31d873511a21d4c0b881271f5d001e22385dd007a00d414080f90556051c0e58f53000e3db20e5c2ab01ae072c0588274839700d427a863b258627d20a3d039004202d400040f980ea0ad407c90df028e000207cc1cb177a20c407c41cb84b61a6c4db81cb017609d20e5c0750f56281a01ecea51c96111c7538e29007a072c15586071ccd072e7148e852566110474f4147880a1eac06b88d513ea45bc13789ca81f3054450240c9849601a4108818502a2051a034c24b042212b410280c9088e0a042ee80750b7611040348e771cf639d4723851b0cbe072a034c02b007a01a481190252042409c276822e80d300ac02c846f217a42dc0d3806904e9032610884ad040a177403a8f031db638242238f0708de00aa043c24b0422094c256820504b207ac2ee80d70c52123c24d84170c761c0c06b840d04ea2ef403a825b05c2035c5de8281075a0b2c155832b010e23fc0c84087817626aa03ac25504b6092c0068965004a12b4102894f010e255c256824b04ea084412d804f0192029c4b28171050217742dd802b047e51bc1558059076201d4039854101f220d211fc24b095a096c02785d10a26057404385df129e081499493a70bba003417082e504b6008c11f931085cb0c8422382b485c34f8c9e7422b878a056c1158cd108fa1afc40787ed07f108ae35e86c5280648820b6c3eb02d908263208486830f) (ReplayFast.packedGroup 6 0x1ee01881dd0036008454780130bba046c10682b3144a235c1d54075801600e601892f10772085c106805f0072407a02ac497005e008400985dd0236109412e879b12c2397a017c03103ba002c1dc801b00422a3c10b80130bba046c106853504a2041c081841900aa29f401781f112060372017c97f0b46059c4f4802f06e20a5c00e84e11a4e18a416240558016040c0768031077201fc0108a8f042e004c10693e3003a017c05a80b9176e27e480f83ed1db5011e29d8ec68063084c10b803100be00ac01b800b077201fc00985dd023608347ef8fe91f7613dc9ab837a8063002c1dc807f0036085c00985dd023608341098031008e38e47a18ff71f72069c2218ffa808f011c70c8e43053213dc8fb84431c7d011e02380550f920dec27b8f4b1f7e400c0d384432019015602387570e724ddc04282991522110c7de40319fda3fbc7f98e37007613dc05f837a80172a3c010800b00262274018849700261774281937b0a46006c0108a8f041a0b544f1825f092a079c69380af14c1002e01884970026177403f8213003600845478217041a017c02a849503ce0a04693802b058a00dc84a800b1fb901560108a8f0026181429a8a4314be28b49e181288063004c28180f30036065454785dd0236015200dc0130bba046c2818a8f003600c448280f300ab01d48de40318026083401893e3004201ec00e8a8f13f22a3c10b808900f6103c081825100620ee403f82130026140c07f830d0042177408d93e90906090489a805524320c2c45e83db11e9022600985dd041a00c49f1807f003600845478217023623cc35b844302aa062a03dc5dd0036109428180130062008408d843b04ba397c3cd854b23b100c60a3801b803600c428180130bba006c08d890501e601d622180bc806312dc002401b888e008400d86b72251006e10980130a0603fc1868021151e085c2ee811b041a01fc01883290656022448280f30c9a01d41288107020603ec02a807b035e210c118830b0cf6006c09b40758026140c2ee8905041a03fc079864d00422a3c0418021151e004c3028535113a01d2044c32b0652084c0098021042e177408d820d0832008c67d80cb00aa01ec054822702a501ee0d081a300f500c635b80210676004c2ee811b006233ec0c993b2806300842ee801308320d3c24b833a8043095c12781890bba095c2128013151e00841dc80a2804302dc01080890426095c01182170026177408d8503041a04540a380e702821a7421d827f23fe080c159832f019601543d28a33006104565478013014746f4009850326f6148c2ee802103ce0dfc05b80890426046c956889f01460d7415940b78042093c00985dd0a0602dc1ae83250646079c316834d0bee0db4200923b237d02de00b8021049e084c12b8023042e140c00985dd041a18e42148425023e04548d891ff016e06840b282c3019601542fe411f8db216bc2d985f9258d045612787170436095c2ee8639085210945478013023614d44ef819b03520d7c37586cf08c625fc3d08da714f9008635b80130bba046c12b80890e0a008c8e98639033610a42128615027a008422185ce817f463c9b44089817e022435b8013041a4f8c54780e0817f0ee405f4089802608349f18a8f0112038631c93ce8113140c00985dd041a095c011824f0426085c08d80ff0c9a0b541698a4f0dbe0cbc0658055028606242128089093902fe28180130bba083412b802302362a3c079864d01fe18e4a0f40a98a06152c05f407593ea28144fe8635023d00a61fb8a4f0229006e0098a8f279e01d40ec85dd00262a3c281802911c604fc31c871105fa1adc00d82f1149e102c16f40298052093c12b8188805301d40ec85dd00262a3c28188ff041a00a432682b30c4e03cc20c8497111a0972014c4b500ea004c54788ff04de05cc244802904661a94180402980ea004c54788ff04de02a428184890bf20834132821703b21b5c29182d10036106401484b7035e111c096816f006205fc02a40758bba004c5478503028e05ac11b82510f360bb409f824f11fe09cc0c192a70366038403a848907bd05ae0a3816b0313177412e80130c721adc388802300122a3c28189f70a96102c16f89f9149e0cbc24489d9042a281c93589ec82d7004c543414780262a3c9e7414593da168c2e08a00827f093c47140138bba2a3c009814504ae14d4128800913ea06ec09f4145951e280c547898f002606e42ad84b1084e05145478535027f04fc4f641458a9219ac336879b0b6e08a209fc5a31c79004e547813f1402125c009855b0846095c3ac40138826008c28186b70c460894009833c827f05143118a8f13de077c281866b0ab615240d680ed09be07ac24b820d027e0f3c0c48639028e2a3c29a81e5036e0b740e5816b005e1684505879b146107ae0ca897705990796547863913e9077e0ca85490cd619b413341cb8dfa0b742e48a3910960c7426d41ad828e18e42a4820d0ab619ac54785030c4606b453b8593079106b631181470c720834109855b00fe19ac3368a8f074e04fc1e481030492005c42b89ee827f0f3c28182c923ae068492c813e8313051c31c8549041a156c54786230cd6140c51a82c923ae29dc0d0813f079e49620a3ca8f1406156c31c81950a9219ac54785030c0a27d40a3828b059a19ec0098a0711aa))) (q (q (ReplayFast.packedGroup 6 0x84c71b8e6d06e643b473e4057808e0022028c363230a2182026c4f324aa4a2c705404b83ba014c0e28dc1088e39f2023c04d0d2e012c02383530122096c4d48b25036e2d543dc89f700a2233c4ec87b51631014624b80aa809b012c02383530122096c026841104a601442bc89a9164a0224116405189322c9a026cb21008e012c1a9809110c5012e2ee805107c9011e12c8b08805f111c00b81c4804b424c01780250a0e27e2017c04b004b014c01290c9005e0fb47888073014e171c7f8829d09ee071422191f721b100be01290c921ba1764023802f1e220fa486a856d0f0e0d1c0e24047804a432402989f902a20844023404b804a43240238052804b009406b81e2804b009407590dc804b071c74283ad219e01740a880530dca3fc44fc80251e2213240634025804a27e2023c5a71fe100be86e85d9225e3372012c25500d601cc86e400d805e003404a8259037a009402b92730ea100be006809504b20134a22400d84b202cc4fb80250bba023405186530e0e46e433a800d04a609ac02583bb06ea27e42ee85d9005e011c5598767075e4f82051c0b313ea27dc206825b00fa02d40588b39014626d205ac25313ee1034026825b05b601f45aa87b90e9625644c740b3804a0964471802504b209ac1494025809a061401280b1037a02540ab40b1809a2802012c25b004a263c0de8185009a18ec0ab4025830a013401289f7015706f40ab4025881a02540c2820b009a0b840c2802500fa23fc4fd89f5014706e48be887a80af1774028c9f7009a1c1c12d84e70fa6008c319867523720824322852d121e1024028814d037a10fc22181610efa0f64030405180a211fc8dc8707041219d412d802300a215a43be40518aca1272026c04d19da096c20b8051277e005c28784d101ae096433a8497096e125417580a311ee08ea028c25b082e01344a78253092e33b428784cf01ae104412c80230912125411a83dd0476065c487888b0166015c15c404d8bba0844026805104b6105c05582590e1a008c048826b0cee19d48dc82090c7e125c05880af004e0e0413f856504b6505c16340b192a60242028c0ab082e096438685d904b6024433b86750b52188430c8497058d013612d84170bba0844129841104b20f0c24b805113522c6c0268ad6815f023c0e188ae8157105c208825904b617741088253129e176405593e9163102ae12d83c3161226a458d8ad7036e0136026890d28b901d634d8074815323940fe89492732478436f864901b608d41714091815202442ff40a991ca27dc09d81f8812327dc048910511c902465f688e4811303440698b5a80f303ac03bc10d0bd501560b1819d00560a8c1468fca80732604378401d80f202a402a803904ae022400e8a130122126c03b80ab243223c4067859281570c34055881280f301e405740a98072186c05480af8122284c50040a980ee01e6431805480ef015401c8257003a284c048849b0a66486455589ee80ab024412b89f4806f00ec1bd401d8b2601dc00e853504a2284c048825b001205144ec401d803a094403b81ef081e284c048825b0012276450089ed13f625ac3f5401d820a086405481e903aa09440818257006e00e40af8515081e04141e08055003a2fa49f188b500f2123c10f405584a2040c12b840f02be00e401b8a13015e292c9f48483091e1edc02a88630b7102be128815f006e024438b813513f102a6609803984ae284c03b80af11a600e404889e91622094405440af80ee00e405780b10122284c4f480b5240e168c1288ade816b276418f827a8163024450989e9240e168c0ff40af84b6002203bc077093600e2054ca1304b600245238ada80ef095c509809104b600244fa8a0104a206ec22989ec80e339e473780f91c11016673e91f11d11015e15b8e33112e214a01bc10501da005c2c9815f075a111c02b910300b242f473c90ab218213bc14a8037005501662c98017088e19d412b8a871316007202bc039020a005c22385930152262c13883ad1426024434b82570206041c128844108ba117c3d7801d00ae06840388059061a075ca3f8281055606444fc802b09ea02c403b8e7701922472054c271150d028e24a849711160cfc0e8408984b604942cc408590ca191400292bc8107090424183df28720f840d7801f004e052203fc07327bd01ee08b826c80eb0a940f0405595aa2c2c5878b0d27fa2bf201cc09105b227e2018c3ed10f100be76d902507da407a014cdcb1d8d00862aa8fe880370a741428f6e80270ae415b83230241002e06c8428800b110c010850300261774014802f00620774005801b032a046c05e845d08be1b3c36b86df034206640d48005084a15a409e938b08ae0aca010c0130bba083401493e30062077400583b90036008408d8a8f04022894221812702160a8c03a402980262a3c9e780550062002c1dc807f0036008454782170a06004c1068495007200a402f80b500f618b452788ed0be629da03dc2811a4e0e8c162901c805300e424a800b00aa00c41dc807f003606540108a8f042e140c009820d00520a0469392f104f204bc81440398886122424a800b08160084547802f00aa020c01885dd0026140c03d83f7050200e416b875d034a26742ae934501a616846ad92f1066a2a1201cc00b0026015424a844300f6140c1fb82810071) (ReplayFast.packedGroup 6 0x1f404a800d13b2010c059825312b21ca440e80b3198202c2021cb0d00b22c4458580d3254603bc58b86f70aca2c52020c40d008d00ee03c88d6800f1774003821880633c1477d80311dfe0de43e4873927d200ec02093771db5010610282ce805300a477d403f801e085c018400f8006013c7ef8031213e213402090a100a2017c84d803f1df6016c105901f0056003c02193d9046e1dac9c7912100ca211c84c9041051e01ba007d09f00b615841b3884d039a00ac9ec876b22421da42f08cdd001a02248ae81bf0092007c01380a1014a41048d782e904fe10bc9f1800f19420cbc070403f80be00c4001804f008242cc850909b0ac201447ef884d213e082c945816d29ae1a3c80f876b0362146c88991271b22324c43d803f24821c8a02fc051000600c4027805f20820104850856309ba3bec7ef884d213e03f484c8519007f0d9401f820b2516407c3b58065030e448488994cd03f617848e0810905764d7a02fc003009e3f7c01884dd1df600fc426909f04861c5c80f82370a364e3c032806280a3000c018804f008242847ef905b00a2137477d802b052245a43b5911300be41041218717203e08dc391806381fa426202fcfdf09ba3bec02090a120b600ac14891690ed6213484f81cd0ac6082c80f851b00be1e441b485ef00f62f9417491c720810146001905b0062013c7ef884d2136014477d80932082018c88380430055018e0018efb0ed63374001909f0062013c02090a1001a00242de85bf00b615841b38fdf109a07346ac91210ed246bc42392fb0bda17a413182372116018c0448745065e03c403940518006013c02090a1213615841b3905b1fbe213484f81cd1ab200fc859809b00ce1dac3b9876f224e1d0441d8d9100a2030c9bc91670b22034c33e81b101ea16fc2de8c930e8a018c28c85e90ed1019ea2a8fde80bf03f484c83650a321da42f2834480b7146c105901e809f08440184003800600c60188e6f00b639e4075947b082a013c704405b806239bc02d8e35017a0814723405b806239bc02d8e0900be39dc27c84471cf6197c49980750021016e02f8e7709f200c4737803f28aa1dac3b9876f0eda449c3a0883b0e32111c73d805b1ce6197c9a49315075a39c2027c04f00cd016e0188e6f024639c4a2a876d0e3213e404e8e7a80a30fac515404f819a00c60188e79008303042f5403186e600c473782051b9638d2018c05f1cee39bc10c8031126e01ac73983e706fa1efc3e491210eae010473d804f12660042027c3e70d36076a020c02b009e51bc91381ed00220a0472d810f013e04ac7288171178100c67378e771c8e3824018821b0afa23ac28d81cf09ee302443087bf0f821f2c88991270e3201047389175233a127c97987230c6a16842df823d28be1e3404d8561290604043408050808339bc70488610f921d0c3ab87bf1cee391c0208219006215f4475851b039e01c42de85bf24f61964329865f1cf600ac04c805b002102660158511070e39bc60480ff1cb6043c04c932b1ce50266893804109ee0d8c04d85611b22520c028926d0d0203dc1fe40719c8e39dc28d87c10e3239bc27b853c806303147378e091ca2158c05f805f1cee026427b857d11d621841d0871500e200c43df87c30b7e05dc0ba912110760884a6880d10cfe450a05fc0bf018b39447378e090132010427b857d11d6218438a807100621efc3e1815922420c6411080d102f502fe2be88eb1cde4f5c71a82051c8e382472880990ac639bc02084f706c615f447580bf04320314110822304720ba40638169229a289c00880710f7e1a5c0b881f7067a0aac72d40c79ca239bc7048099008213dc2be88eb10c201c43e18159063205ec01840c589ee2d7205fc213022638d205ec02b0882111c06b8e751cf60eb43018e70810f011c06f40798c3601e404340a9826212ca040c5b70101002e2ec800a805f00bc7f64021804202a2057c021015d007600e81188017007400540618042018205cc01d129d00f600e803c816f00740c7400f8042003a05ac01d026500ce00e80328167007416d40ab80420312053c0210e35028e01081388113007412e4073803a268a02ec01d131d016600e89a6809b00742114023803a1092010c01d0045006e422801b0041012e022824c80230174012804b1cfa004474385d9041e39b471b84f300a60714403844502223a0a008c04d00220222026c04b1cfa111c744807300a500460258e7d00ba009406b83ad088e1104008404b80a6013471b805d004a13c405182810096110c157943f23bd012e05182810096382c0298e6d0082017401284f11d12198402c8e8707da21843e2883f0c1a130c49d405986e617ac34b80588147012c70580531cda00740518e870bb225342f58e8909360a8401e40a38096382c1f6808982a227e2026c04b00ba009402687730f8e382c0208a5480970074065817100ba00940258e3709e6014c0398e89088e39f4221844f1d0501ce71b805d048a0092025c0730112012c06b808d8c7627e2044c06b1d02017401283e71cfa144c220815d088e00467418e7f00223a22025ce7d00ba00942768e6d003a012c065817101123a243308b308113014c027922703da0a0410e8e5c80e70954743404b8096017433a404b8096256c71b404b9cda012c02ec05d002e39f202ec0051d12)) (q (ReplayFast.packedGroup 5 0x4ec05b80ad01c9001e046863b000d009e4f6863b15ad005e00b9463003d008e14e8052803f0acc02a80128037054400cc00713f1005e14d800b8572004a003c0070016006400b8a0113ea00045024017802e017400d8495003d006e0058a008033002c00c84951401006600d8019002e017400fc9d91a0e281a00dc00b0b12280424a8a0680331bd402e8017001627d400d89e71b5a006200dc01719ba017405d84950bd63c1433386631e6a001479c4019849e284200bc00b092e2802005c00b00ba06e400b8a070b1200e40a5824f0a6a18144fa88630cc201b2005c05d1146229c00581b90df627b42d18e4f140e0104199849313fe1c9c05489f2802f126c005c01700161624503848f13fd002e00b84b100ba337405d80870046002c0dc82bf13b227fc4f687eb10321f941f983f106e60f0c72f808107320ed403f88e709e24f3c01b848f0f7e281c890918704d2211c4fa89f31dd21c2c11380aa802f276402e91a310321f9434480bb249e1bec0ad817902fa0c3400b8589114e281c45189ed00f2281400d83c300320fba00dc4b1010e008c72f8399279900662c0858702b6468c40b880b1036216c37d83e7008a0dec0da84790f7e1a048fb876901aa0a9c29b81d2802f017405d91a310321a240be830d0fca493c23984b107e60fc41e1849d00f2005c18d89f5049e27b200bc37300ba02ec92784b119ba021c011800b00264bc43148a0513da38bc040821115a600c2009c9ef0c762b9a000c0010e22093c0e486390ca60d4c24a89330d2a021400c80130cee46e410c8675009217cc1ba8343003e06040c6844700660f0468081ab008600a476a801b05cd004e00c80850c721a544998495002e001401e801322ee00d424b8026807b001400b8448804f011c01e804e8033085c33a862303921c4410b8675010a18e434a8933092a111c24b8489005a0064205804d0106009c42b89f88033125400c9427004e010c00d4027808e00f478f92f11da9006600c80272636028c0a7404f9e0a3ce476a8f1f1c2a0a7c997404d809a01f46e5803e809b01f401f802b008a08440758fe909ee0dec3df87c10f961c6410582171f6a3f9c28d91c3023a0ed47f0851d08863f92007c00f127247f40154049a67a086200ac015003e022c0534009846e0102003c0070011011e003853e8087001c26c4041800e022201dc0070099008e0038022803b0bec19d400d861a00ea003c259000e00344fa4007800e00362dd863b00ad001e2dd8057082e280437f85bb00ae105c00e800d0082094c00381ef0966205c8c589ed23e627ea006c5bb00ae025402e85dd04b201042dd8057082e) (q (ReplayFast.packedGroup 4 0x2c0088497092a23344a380010426001410b820d0005000600c8151001600640088497092a23344a380090962084404a820b00020084108800b003219d42b28283005e003c00f890f001a06f4014400b8032141c00c863b0032054400c801103860054004820b011e02bc0e18a3b121e49cc009800b003e005c2fc801b0db200aa009c4970386125400e80230075004600c863b010d003e0128000800700440078003033e004a012c053004a000c0258012801b0a04006401d803a009a017c281055900860138281004100ae04b802680530a042ba40239282009a00dc3f5004d00060008fdc802700047db400f80023fd2001c02f0003006c0038029002601f4000800f00064b2c0f9400f800200a403b801300fa003c011802b007e0a8c26e908f0b89003e49980018052004c03e80010006111c0f9400193ee003c487819703820c44000802d0bfd003e03b81dd0002085c68080e300fa441c3b987c70122003a000c02900ee004c03e8001004600ac01f82610546044c77c400180620004043403193ee085c01485650559008e14b8022805300a404a80188053021c4fb8029017200b2014c08713ee070c24b849503ba0104047820b007603a44a08069003a007c2fc80b5003e082c045808f0082018401480170a5e1b6404b40298082) (ReplayFast.packedGroup 0 0x1c00080110c7224cc01689f68003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31003 : (runProg 6 (evenMask 217) (s31003,get4 s31003 0) p31003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h36 h44 h74 h84 h86 h88 h92 h102 h104 h106 h110
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,Z7262,(R u1 Z3 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4948 u12 12) u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2006 104),Z5968,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2956 113),(R Z6713 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z3974 u12 12),Z7620,(R (R Z163 u12 12) u36 36)⟩,⟨Z1288,(R Z5047 u12 12),Z1288,Z1288⟩,⟨(R u110 Z2329 110),(R Z6110 u74 74),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3136 63),Z6831,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4260 u22 22) u86 86),Z7841,(R u88 Z393 88)⟩,⟨Z1491,(R (R Z5359 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2568 113),Z6244,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3291 127),(R Z6976 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u110 Z707 110),Z4692,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u106 Z1753 106),(R Z5615 u36 36),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2756,Z6494,Z2756,Z2756⟩,⟨Z3517,(R (R Z7117 u74 74) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7337 u92 92),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R Z4975 u12 12),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6006,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3006,(R Z6737 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z221 65),(R Z4052 u12 12),(R Z7650 u92 92),(R u65 Z221 65)⟩,⟨Z1304,(R (R Z5087 u22 22) u86 86),Z1304,Z1304⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6140 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3201 u46 46),Z6872,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4300 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1519,(R (R (R Z5378 u22 22) u36 36) u86 86),Z1519,Z1519⟩,⟨(R u113 Z2621 113),Z6291,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,Z7001,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4784 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z5775 u36 36),Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z6546,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3579,(R Z7144 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R Z7424 u92 92),(R u1 Z42 1)⟩,⟨Z1155,(R Z5001 u12 12),Z1155,Z1155⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6036,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u127 Z3049 127),Z6761,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4082 u12 12) u36 36),(R Z7687 u92 92),(R Z270 u22 22)⟩,⟨Z1355,(R Z5156 u36 36),Z1355,Z1355⟩,⟨(R u49 Z2514 49),Z6182,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),(R Z6900 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4480 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1553,(R (R Z5408 u22 22) u86 86),Z1553,Z1553⟩,⟨(R (R Z2672 u20 20) u36 36),Z6410,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3378,(R Z7042 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z790 79),Z4823,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1868 u108 108),(R Z5810 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2880 u40 40),Z6590,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3633,Z7189,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R Z7576 u92 92),(R u1 Z102 1)⟩,⟨Z1236,(R (R Z5020 u12 12) u36 36),Z1236,Z1236⟩,⟨(R Z2238 u108 108),Z6070,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3086,Z6809,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4128 u22 22) u86 86),Z7733,(R u79 Z340 79)⟩,⟨Z1401,(R (R Z5327 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u113 Z2535 113),Z6204,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3258 127),Z6929,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4600 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,(R Z5511 u36 36),Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z6458 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,(R (R Z7095 u74 74) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z4910 u12 12),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1920 u102 102),Z5865,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,Z6663,Z2912,Z2912⟩,⟨Z3670,(R Z7229 u92 92),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3732,Z7270,(R u1 Z8 1)⟩,⟨(R u84 Z1000 84),(R Z4952 u12 12),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2029,(R Z5981 u92 92),Z2029,Z2029⟩,⟨(R Z2986 u42 42),(R Z6719 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R (R Z3986 u22 22) u86 86),Z7632,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1292,(R Z5052 u12 12),Z1292,Z1292⟩,⟨(R u110 (R u106 Z2375 106) 110),(R (R Z6122 u74 74) u92 92),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3152 127),Z6838,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R (R Z4267 u22 22) u86 86),Z406,Z406⟩,⟨Z1497,(R (R (R Z5363 u22 22) u36 36) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2572 113),Z6252,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3296 127),Z6982,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4720,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1782,(R Z5713 u36 36),Z1782,Z1782⟩,⟨Z2767,Z6500,Z2767,Z2767⟩,⟨Z3525,(R Z7122 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3771,Z7343,(R u65 Z29 65)⟩,⟨Z1065,(R Z4979 u12 12),Z1065,Z1065⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6019,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u106 Z3010 106),(R Z6745 u74 74),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4060 u12 12) u22 22) u86 86),(R Z7657 u92 92),(R u65 Z232 65)⟩,⟨Z1308,(R Z5106 u102 102),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6158 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u110 Z3211 110),Z6883,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4310 u22 22) u86 86),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1532,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1532,Z1532⟩,⟨(R u113 Z2632 113),Z6311,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3341,Z7010,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,(R Z5779 u36 36),Z1815,Z1815⟩,⟨(R u127 Z2834 127),Z6559,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3586,(R Z7151 u74 74),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,Z7436,(R u65 Z62 65)⟩,⟨(R u88 Z1161 88),(R Z5006 u12 12),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z6043,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3057 127),Z6768,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4092 u12 12),Z7694,(R (R Z296 u86 86) u102 102)⟩,⟨Z1364,Z5168,Z1364,Z1364⟩,⟨(R u49 Z2522 49),(R Z6188 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3244 63),Z6906,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z562,(R (R Z4553 u36 36) u102 102),Z562,Z562⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5414 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2682 84),Z6416,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3395,(R Z7050 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z794 79),(R Z4866 u36 36),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1886,Z5824,Z1886,Z1886⟩,⟨(R (R Z2884 u24 24) u40 40),Z6595,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3641,Z7196,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,Z7589,(R u65 Z115 65)⟩,⟨Z1257,(R (R Z5025 u12 12) u102 102),Z1257,Z1257⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z6090,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨Z3093,Z6816,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z346 79),(R Z4154 u102 102),Z7756,(R u79 Z346 79)⟩,⟨Z1447,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z6222,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3263 127),Z6944,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4612 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5533 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6463 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,(R Z7099 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u84 Z904 84),(R Z4919 u12 12),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1931,Z5890,Z1931,Z1931⟩,⟨(R u49 Z2927 49),Z6668,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3680,(R Z7236 u92 92),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7291,(R u1 Z15 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4962 u12 12),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2064 104),Z5986,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2991 u42 42),Z6725,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u84 Z184 84),Z4018,(R Z7637 u92 92),(R u84 Z184 84)⟩,⟨Z1296,(R (R Z5075 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6128 u74 74),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3165 127),Z6853,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4276 u22 22) u36 36) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1503,(R (R Z5369 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2576 113),Z6264,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3300 127),Z6989,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4737 u12 12),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1787 u36 36),(R (R Z5755 u36 36) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2778 u22 22),Z6526,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3553,(R Z7128 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,Z7354,(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),(R Z4983 u12 12),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2104 u42 42),Z6026,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3019 63),Z6749,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4069 u12 12),(R Z7664 u92 92),(R u65 Z239 65)⟩,⟨Z1332,Z5126,Z1332,Z1332⟩,⟨Z2454,(R Z6163 u74 74),Z2454,Z2454⟩,⟨(R u110 Z3219 110),(R (R Z6889 u74 74) u92 92),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z524 15),Z4364,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1539,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1539,Z1539⟩,⟨(R u113 Z2636 113),Z6339,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,Z7025,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4795 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1848,(R Z5790 u102 102),Z1848,Z1848⟩,⟨(R u127 Z2847 127),Z6566,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,(R Z7171 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3843,Z7462,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5010 u12 12),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2193 44),(R Z6056 u92 92),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3068,(R Z6781 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z308 15),(R Z4104 u12 12),Z7703,(R u15 Z308 15)⟩,⟨Z1383,(R (R Z5314 u22 22) u86 86),Z1383,Z1383⟩,⟨(R u113 Z2527 113),Z6194,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),Z6911,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R Z4568 u36 36),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5422 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2688 84),Z6447,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3413,(R Z7057 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4879,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1896,Z5831,Z1896,Z1896⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6607,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3647,Z7218,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,Z7596,(R u65 Z126 65)⟩,⟨Z1264,(R Z5031 u12 12),Z1264,Z1264⟩,⟨(R u44 (R (R (R Z2268 u12 12) u36 36) u42 42) 44),Z6095,(R u44 (R (R (R Z2268 u12 12) u36 36) u42 42) 44),(R u44 (R (R (R Z2268 u12 12) u36 36) u42 42) 44)⟩,⟨(R Z3119 u92 92),(R Z6820 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4172,Z7773,(R (R Z376 u24 24) u40 40)⟩,⟨Z1470,(R (R Z5340 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u49 Z2544 49),Z6227,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3267 63),Z6962,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z671,(R Z4620 u102 102),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5547 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6482 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R Z7106 u74 74),Z3493,Z3493⟩⟩,⟨⟨Z934,(R (R (R Z4939 u12 12) u22 22) u86 86),Z934,Z934⟩,⟨(R (R Z1948 u40 40) u46 46),Z5955,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2935,Z6702,Z2935,Z2935⟩,⟨Z3688,Z7245,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7322,(R u65 Z21 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z4969 u12 12) u36 36),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u104 Z2074 104),Z5994,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3002,(R Z6731 u74 74),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z200 1),Z4032,(R Z7643 u92 92),(R u1 Z200 1)⟩,⟨Z1300,(R (R Z5080 u22 22) u86 86),Z1300,Z1300⟩,⟨(R u110 Z2390 110),(R Z6134 u74 74),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3182,Z6860,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4290 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R (R (R (R Z5373 u22 22) u36 36) u86 86) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6284,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,Z6993,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4746 u12 12),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1796,(R (R Z5759 u36 36) u102 102),Z1796,Z1796⟩,⟨(R (R Z2803 u86 86) u102 102),Z6536,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3561,(R Z7135 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,Z7396,(R u1 Z38 1)⟩,⟨Z1141,(R Z4990 u12 12),Z1141,Z1141⟩,⟨(R u106 Z2110 106),(R Z6031 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3031 63),Z6754,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z256,(R Z4076 u12 12),(R Z7676 u92 92),Z256⟩,⟨(R (R Z1340 u74 74) u92 92),(R Z5151 u36 36),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨(R u49 Z2509 49),Z6170,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u110 Z3223 110),(R Z6893 u74 74),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4388 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1548 u86 86),(R (R Z5395 u22 22) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2668 u36 36),(R Z6402 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3359,Z7036,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),Z4799,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1856 104),(R Z5802 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2855,Z6572,Z2855,Z2855⟩,⟨Z3618,Z7178,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R Z7567 u92 92),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5016 u12 12) u36 36),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2231,Z6063,Z2231,Z2231⟩,⟨(R u44 Z3079 44),Z6792,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4112 u12 12),Z7720,(R u15 Z318 15)⟩,⟨(R Z1392 u92 92),(R (R Z5319 u22 22) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2531 113),Z6199,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z6919,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4584 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R (R Z5464 u36 36) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2692 84),(R Z6453 u92 92),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3452,(R Z7073 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4905 u12 12) u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1913,Z5857,Z1913,Z1913⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6623,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3663,Z7225,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,Z7604,(R u65 Z130 65)⟩,⟨Z1283,(R Z5042 u12 12),Z1283,Z1283⟩,⟨(R Z2317 u46 46),(R Z6103 u74 74),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z6827 u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u88 Z382 88),Z4188,Z7805,(R u88 Z382 88)⟩,⟨Z1480,(R (R Z5350 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2548 49),Z6232,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3271 63),(R Z6971 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z693 u46 46),Z4676,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1735 u36 36),Z5560,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6488 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3501,(R (R Z7110 u74 74) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R (R Z4943 u12 12) u22 22) u86 86) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1998 u40 40),(R Z5960 u74 74),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2947 113),Z6707,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3703,Z7249,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,Z7263,(R u1 Z4 1)⟩,⟨Z969,(R (R (R Z4949 u12 12) u22 22) u86 86),Z969,Z969⟩,⟨(R u104 Z2007 104),Z5970,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),Z6714,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z3976 u12 12),Z7622,(R (R Z164 u20 20) u36 36)⟩,⟨Z1289,(R Z5049 u12 12),Z1289,Z1289⟩,⟨(R u110 Z2330 110),(R Z6112 u74 74),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3137 63),Z6833,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4262 u22 22) u86 86),Z7852,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1494,(R (R Z5360 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2569 113),(R Z6246 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3292 127),(R Z6979 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u110 Z712 110),Z4696,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u106 Z1758 106),(R Z5653 u36 36),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2761,Z6495,Z2761,Z2761⟩,⟨Z3521,(R Z7118 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3765,(R Z7340 u92 92),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),(R Z4976 u12 12),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6007,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u106 Z3007 106),(R Z6739 u74 74),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4057 u12 12) u22 22) u86 86),(R Z7651 u92 92),(R u65 Z225 65)⟩,⟨Z1305,Z5088,Z1305,Z1305⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6146 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z6873,Z3208,Z3208⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4302 u22 22) u86 86),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1527,(R (R (R Z5379 u22 22) u36 36) u86 86),Z1527,Z1527⟩,⟨(R u113 Z2622 113),Z6292,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,Z7006,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4785 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1812,(R Z5776 u36 36),Z1812,Z1812⟩,⟨(R u63 Z2815 63),Z6547,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3581,(R Z7146 u74 74),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R Z7425 u92 92),(R u1 Z43 1)⟩,⟨(R u88 Z1156 88),(R (R Z5002 u12 12) u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6038,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3050 127),Z6762,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4084 u12 12) u36 36),Z7688,(R Z272 u22 22)⟩,⟨Z1356,(R Z5161 u102 102),Z1356,Z1356⟩,⟨(R u49 Z2515 49),Z6184,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3237 63),Z6901,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4492,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5409 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6411,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3380,(R Z7043 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z791 79),Z4825,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,(R Z5813 u102 102),Z1871,Z1871⟩,⟨(R Z2881 u24 24),Z6591,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3635,(R Z7190 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R Z7577 u92 92),(R u1 Z103 1)⟩,⟨Z1242,(R (R Z5021 u12 12) u102 102),Z1242,Z1242⟩,⟨(R Z2240 u108 108),Z6071,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3087 44),Z6810,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4136,Z7739,(R u79 Z341 79)⟩,⟨Z1407,(R (R Z5328 u22 22) u86 86),Z1407,Z1407⟩,⟨(R u113 Z2536 113),Z6210,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3259 127),Z6930,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4604 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5520,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6459 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3462,(R Z7096 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z4911 u12 12) u36 36),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1922 u102 102),Z5868,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),Z6664,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3671,(R Z7230 u92 92),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,Z7280,(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4953 u12 12),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2061 104),(R Z5982 u92 92),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2988 u42 42),Z6720,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4012 u36 36),(R Z7633 u92 92),(R u84 Z175 84)⟩,⟨Z1293,(R Z5054 u12 12),Z1293,Z1293⟩,⟨(R u110 Z2377 110),(R (R Z6123 u74 74) u92 92),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3154 127),Z6840,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4270 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1499,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2573 113),Z6255,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3297 127),Z6983,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4732,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1784,(R Z5715 u36 36),Z1784,Z1784⟩,⟨Z2774,Z6503,Z2774,Z2774⟩,⟨Z3536,(R Z7125 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,Z7344,(R u65 Z30 65)⟩,⟨Z1069,(R Z4980 u12 12),Z1069,Z1069⟩,⟨Z2083,Z6022,Z2083,Z2083⟩,⟨(R u106 Z3011 106),(R Z6746 u74 74),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4061 u12 12),(R Z7658 u92 92),(R u65 Z233 65)⟩,⟨Z1319,Z5111,Z1319,Z1319⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6159 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3213 110),(R Z6884 u74 74),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4332 u36 36),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1533,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1533,Z1533⟩,⟨(R u113 Z2633 113),Z6315,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3342,Z7013,Z3342,Z3342⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R Z5781 u36 36),Z1817,Z1817⟩,⟨(R u127 Z2837 127),Z6560,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R Z7160 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,Z7445,(R u65 Z64 65)⟩,⟨(R u88 Z1162 88),(R Z5007 u12 12),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6776,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4097 u12 12),Z7695,(R (R Z297 u86 86) u102 102)⟩,⟨Z1366,Z5179,Z1366,Z1366⟩,⟨(R u49 Z2524 49),Z6190,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),Z6907,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R (R Z4556 u36 36) u102 102),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5415 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u84 Z2683 84),Z6438,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3397,(R Z7051 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z811,(R Z4870 u102 102),Z811,Z811⟩,⟨Z1892,Z5826,Z1892,Z1892⟩,⟨(R (R Z2885 u24 24) u40 40),Z6598,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3642,(R Z7215 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,Z7591,(R u65 Z116 65)⟩,⟨Z1259,(R (R Z5027 u12 12) u102 102),Z1259,Z1259⟩,⟨(R u44 (R (R (R Z2264 u12 12) u36 36) u42 42) 44),Z6091,(R u44 (R (R (R Z2264 u12 12) u36 36) u42 42) 44),(R u44 (R (R (R Z2264 u12 12) u36 36) u42 42) 44)⟩,⟨Z3099,Z6817,Z3099,Z3099⟩⟩,⟨⟨Z349,(R Z4156 u102 102),Z7757,Z349⟩,⟨Z1452,(R (R Z5337 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2541,Z6223,Z2541,Z2541⟩,⟨Z3264,(R Z6959 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R Z4613 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5541,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6464 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,(R Z7101 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u84 Z905 84),(R Z4920 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1934,(R Z5906 u92 92),Z1934,Z1934⟩,⟨(R u49 Z2929 49),Z6670,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3682,(R Z7237 u92 92),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7292,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4964 u12 12),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2065 104),Z5990,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u106 Z2994 106),Z6728,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z185,Z4020,(R Z7640 u92 92),Z185⟩,⟨Z1297,(R (R Z5076 u22 22) u86 86),Z1297,Z1297⟩,⟨(R u110 Z2384 110),(R Z6130 u74 74),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3166 127),Z6854,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1504,(R (R Z5370 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2577 113),Z6270,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3317,Z6990,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z739 15),(R Z4738 u12 12),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1788 u36 36),(R (R Z5756 u36 36) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2800 u102 102),Z6531,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3557,(R Z7129 u74 74),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z35,Z3797,Z7359,Z35⟩,⟨(R Z1074 u86 86),(R Z4987 u12 12),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2105 u42 42),Z6027,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3023 63),Z6751,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z244,(R Z4071 u12 12),(R Z7665 u92 92),Z244⟩,⟨(R (R Z1335 u74 74) u92 92),(R Z5128 u36 36),(R (R Z1335 u74 74) u92 92),(R (R Z1335 u74 74) u92 92)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6164 u74 74),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u110 Z3220 110),(R Z6890 u74 74),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z530 15),Z4368,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1542,(R (R Z5392 u22 22) u86 86),Z1542,Z1542⟩,⟨Z2645,Z6342,Z2645,Z2645⟩,⟨Z3353,Z7026,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4796 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1850 104),(R Z5791 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2849 127),Z6567,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,(R Z7172 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,Z7465,(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5011 u12 12),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2199 44),Z6058,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3071,Z6784,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z309 15),(R Z4106 u12 12),Z7706,(R u15 Z309 15)⟩,⟨(R Z1388 u92 92),(R (R Z5315 u22 22) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2528 113),Z6195,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),Z6914,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4572 u36 36),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1606,Z5427,Z1606,Z1606⟩,⟨(R u84 Z2689 84),Z6448,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3417,(R Z7065 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4890,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z5837,Z1897,Z1897⟩,⟨(R u104 Z2897 104),Z6619,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3649,Z7219,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,Z7597,(R u65 Z127 65)⟩,⟨Z1265,(R Z5032 u12 12),Z1265,Z1265⟩,⟨Z2295,Z6098,Z2295,Z2295⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6821 u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4176,Z7774,(R (R Z377 u24 24) u40 40)⟩,⟨Z1471,(R (R Z5341 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u49 Z2545 49),Z6228,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3268 63),Z6968,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z676,Z4628,Z676,Z676⟩,⟨Z1712,(R Z5555 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R Z6484 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,(R (R Z7107 u74 74) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z935,(R (R (R Z4940 u12 12) u22 22) u86 86),Z935,Z935⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5957 u74 74),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u113 Z2940 113),Z6703,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3697,Z7246,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,Z7331,(R u65 Z22 65)⟩,⟨Z1023,(R (R Z4970 u12 12) u102 102),Z1023,Z1023⟩,⟨(R u104 Z2075 104),Z5995,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u106 Z3003 106),(R Z6733 u74 74),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z201 1),Z4044,(R Z7644 u92 92),(R u1 Z201 1)⟩,⟨Z1301,(R (R Z5084 u22 22) u86 86),Z1301,Z1301⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6135 u74 74),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3195,Z6861,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4292 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1512,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1512,Z1512⟩,⟨(R u49 Z2598 49),Z6287,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3323,Z6995,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z744 79),(R Z4747 u12 12),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,(R Z5762 u36 36),Z1798,Z1798⟩,⟨(R (R Z2804 u86 86) u102 102),Z6538,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3572,(R Z7136 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,Z7413,(R u1 Z39 1)⟩,⟨Z1142,(R Z4991 u12 12),Z1142,Z1142⟩,⟨(R u106 Z2112 106),(R Z6032 u74 74),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3035 63),Z6755,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z262,(R Z4077 u12 12),(R Z7677 u92 92),Z262⟩,⟨Z1341,(R Z5152 u36 36),Z1341,Z1341⟩,⟨(R u49 Z2510 49),Z6172,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3225,(R Z6895 u74 74),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z544 79),Z4420,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1550 u86 86),(R (R Z5403 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2669 u20 20),(R Z6404 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3372,(R Z7037 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z768 15),Z4815,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1857 104),(R Z5803 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2859,Z6578,Z2859,Z2859⟩,⟨Z3619,Z7179,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R Z7568 u92 92),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5017 u12 12) u36 36),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2235,Z6066,Z2235,Z2235⟩,⟨Z3082,(R Z6806 u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z320 15),(R Z4116 u12 12),Z7722,(R u15 Z320 15)⟩,⟨Z1393,(R (R Z5323 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u113 Z2532 113),Z6200,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3255 127),(R Z6920 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4588 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R Z5465 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2693 84),(R Z6454 u92 92),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3455,(R Z7074 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4907 u12 12),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1917,Z5859,Z1917,Z1917⟩,⟨(R u88 Z2903 88),Z6626,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3665,Z7226,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,Z3885,Z7606,Z139⟩,⟨Z1285,(R Z5043 u12 12),Z1285,Z1285⟩,⟨(R Z2318 u46 46),(R Z6104 u74 74),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3124,(R Z6828 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4254 u22 22) u86 86),Z7806,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1481,(R (R Z5351 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2549 49),Z6234,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3272 63),(R Z6972 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4680,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5581,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2750,(R Z6490 u92 92),Z2750,Z2750⟩,⟨Z3503,(R (R Z7112 u74 74) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z941 u20 20),(R (R (R Z4944 u12 12) u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2001 u40 40),Z5962,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),Z6708,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3704,Z7251,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,Z7264,(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z4950 u12 12) u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2009 104),Z5978,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2965,Z6715,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3978,Z7630,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1290,(R Z5050 u12 12),Z1290,Z1290⟩,⟨Z2339,(R Z6118 u74 74),Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z6836,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4263 u22 22) u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1495,(R (R Z5361 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2570 113),(R Z6248 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3294 127),(R Z6980 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u110 Z713 110),Z4708,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1761 u102 102),(R Z5670 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2764,Z6498,Z2764,Z2764⟩,⟨Z3522,(R Z7119 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3767,(R Z7341 u92 92),(R u65 Z27 65)⟩,⟨Z1063,(R Z4977 u12 12),Z1063,Z1063⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6008,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u106 Z3008 106),(R Z6740 u74 74),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4058 u12 12) u22 22) u86 86),(R Z7652 u92 92),(R u65 Z226 65)⟩,⟨Z1306,Z5102,Z1306,Z1306⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6147 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3209 110),Z6881,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4306 u22 22) u86 86),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1529,(R (R (R Z5380 u22 22) u36 36) u86 86),Z1529,Z1529⟩,⟨(R u113 Z2623 113),(R Z6304 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3328,Z7007,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4787 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,(R Z5777 u36 36),Z1813,Z1813⟩,⟨(R u63 Z2824 63),Z6548,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3582,(R Z7149 u74 74),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R Z7426 u92 92),(R u1 Z44 1)⟩,⟨(R u88 Z1158 88),(R (R Z5003 u12 12) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2170 106),Z6040,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3051 127),Z6763,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4086 u12 12) u102 102),Z7689,(R Z294 u86 86)⟩,⟨Z1361,(R Z5164 u102 102),Z1361,Z1361⟩,⟨(R u49 Z2517 49),(R Z6186 u92 92),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3238 63),Z6904,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4496,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5412 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,Z6412,Z2678,Z2678⟩,⟨Z3392,(R Z7044 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z792 79),(R Z4862 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1873,(R Z5816 u102 102),Z1873,Z1873⟩,⟨(R (R Z2882 u24 24) u40 40),Z6592,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3637,Z7193,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,Z7587,(R u1 Z104 1)⟩,⟨Z1247,(R (R Z5023 u12 12) u102 102),Z1247,Z1247⟩,⟨Z2241,Z6078,Z2241,Z2241⟩,⟨(R u44 Z3088 44),Z6812,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4152 u36 36),Z7742,(R u79 Z343 79)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5329 u22 22) u86 86),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u113 Z2537 113),Z6211,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3260 127),Z6931,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4605 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5531,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),(R Z6460 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3464,(R Z7097 u74 74),Z3464,Z3464⟩⟩,⟨⟨(R Z888 u20 20),(R Z4916 u12 12),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1923,(R Z5882 u74 74),Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z6666,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3672,(R Z7232 u92 92),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3735,Z7281,(R u1 Z10 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4955 u12 12),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2062 104),(R Z5983 u92 92),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2989 u42 42),Z6721,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4014 u102 102),(R Z7634 u92 92),(R u84 Z177 84)⟩,⟨Z1294,(R Z5056 u12 12),Z1294,Z1294⟩,⟨(R u110 Z2378 110),(R (R Z6124 u74 74) u92 92),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3163 127),Z6845,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4272 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1500,(R (R Z5365 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2574 113),Z6256,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3298 127),Z6984,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4733 u12 12),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1785,(R Z5716 u36 36),Z1785,Z1785⟩,⟨(R Z2775 u22 22),Z6510,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3540,(R Z7126 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,Z7350,(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R (R Z4981 u12 12) u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2099,Z6023,Z2099,Z2099⟩,⟨Z3013,(R Z6747 u74 74),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z237 65),(R Z4064 u12 12),(R Z7659 u92 92),(R u65 Z237 65)⟩,⟨Z1321,Z5112,Z1321,Z1321⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6160 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,(R Z6885 u74 74),Z3216,Z3216⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4336 u102 102),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1536,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2634 113),Z6318,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3345,Z7014,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4791 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1845 104),(R Z5784 u36 36),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2840 127),Z6562,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,(R Z7162 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,Z7450,(R u65 Z65 65)⟩,⟨Z1181,(R Z5008 u12 12),Z1181,Z1181⟩,⟨(R u44 Z2191 44),(R Z6054 u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3062 127),Z6778,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4098 u12 12),Z7697,(R (R Z298 u86 86) u102 102)⟩,⟨Z1367,Z5184,Z1367,Z1367⟩,⟨(R u113 Z2525 113),Z6191,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),Z6908,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4560 u36 36),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5416 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,Z6445,Z2684,Z2684⟩,⟨Z3399,(R Z7052 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4872 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1893,Z5828,Z1893,Z1893⟩,⟨(R u104 Z2888 104),Z6599,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3644,Z7216,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,Z7594,(R u65 Z117 65)⟩,⟨Z1260,(R (R Z5028 u12 12) u102 102),Z1260,Z1260⟩,⟨(R u44 (R (R Z2265 u12 12) u42 42) 44),Z6092,(R u44 (R (R Z2265 u12 12) u42 42) 44),(R u44 (R (R Z2265 u12 12) u42 42) 44)⟩,⟨Z3108,(R Z6818 u92 92),Z3108,Z3108⟩⟩,⟨⟨Z353,Z4160,Z7766,Z353⟩,⟨Z1464,(R (R Z5338 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u49 Z2542 49),Z6224,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3265 63),Z6960,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4616 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5542 u36 36) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6470 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,(R Z7104 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z4937 u12 12) u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1943,Z5915,Z1943,Z1943⟩,⟨(R u49 Z2930 49),Z6671,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3684,Z7238,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7299,(R u65 Z19 65)⟩,⟨(R u84 Z1012 84),(R Z4966 u12 12),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u104 Z2066 104),Z5991,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u106 Z2997 106),Z6729,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u84 Z187 84),Z4028,(R Z7641 u92 92),(R u84 Z187 84)⟩,⟨Z1298,(R (R Z5077 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6131 u74 74),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3175,Z6855,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1506,(R (R Z5371 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2593,Z6272,Z2593,Z2593⟩,⟨Z3318,Z6991,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),(R Z4740 u12 12),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R (R Z5757 u36 36) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2801 u86 86),Z6534,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3559,(R Z7131 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,Z7360,(R u1 Z36 1)⟩,⟨Z1075,(R Z4988 u12 12),Z1075,Z1075⟩,⟨(R Z2107 u42 42),Z6028,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6752 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z247,(R Z4072 u12 12),(R Z7666 u92 92),Z247⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5138 u36 36),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R u110 (R u104 Z2494 104) 110),(R Z6166 u74 74),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨Z3221,(R Z6891 u74 74),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z531 15),Z4376,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1545,(R (R Z5393 u22 22) u86 86),Z1545,Z1545⟩,⟨Z2647,Z6346,Z2647,Z2647⟩,⟨Z3355,Z7034,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4797 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1851 104),(R Z5792 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2850 127),Z6568,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,(R Z7176 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3848,Z7466,(R Z87 u74 74)⟩,⟨(R u88 Z1218 88),(R (R (R Z5012 u12 12) u36 36) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2215,Z6059,Z2215,Z2215⟩,⟨Z3073,Z6785,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z315 15),(R Z4108 u12 12),Z7709,(R u15 Z315 15)⟩,⟨(R Z1389 u92 92),(R (R Z5316 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2529 113),Z6196,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),Z6915,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R Z4576 u36 36),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,⟨(R Z1628 u24 24),Z5442,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2690,(R Z6450 u92 92),Z2690,Z2690⟩,⟨Z3418,(R Z7067 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4894,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1911,Z5853,Z1911,Z1911⟩,⟨(R u88 Z2898 88),Z6620,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3651,Z7221,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,Z7599,(R u65 Z128 65)⟩,⟨Z1268,(R Z5034 u12 12),Z1268,Z1268⟩,⟨Z2312,Z6099,Z2312,Z2312⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z6823 u92 92),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4180,Z7784,(R (R Z378 u24 24) u40 40)⟩,⟨Z1478,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1478,Z1478⟩,⟨(R u49 Z2546 49),Z6230,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3269 63),Z6969,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z682,Z4644,Z682,Z682⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5556 u102 102),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2743 113),(R Z6486 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,(R (R Z7108 u74 74) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z936,(R (R (R Z4941 u12 12) u22 22) u86 86),Z936,Z936⟩,⟨Z1977,(R Z5958 u74 74),Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6704,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3699,Z7247,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R Z7332 u92 92),(R u65 Z23 65)⟩,⟨Z1037,(R Z4971 u12 12),Z1037,Z1037⟩,⟨(R u104 Z2076 104),Z5996,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3004,(R Z6735 u74 74),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z211 1),Z4046,(R Z7646 u92 92),(R u1 Z211 1)⟩,⟨Z1302,(R (R Z5085 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u110 (R Z2398 u102 102) 110),(R Z6136 u74 74),(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R Z3198 u46 46),Z6862,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4294 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1513,(R (R (R Z5376 u22 22) u36 36) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2609 49),Z6288,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3324,Z6998,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),(R Z4749 u12 12),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R Z5763 u36 36),Z1799,Z1799⟩,⟨(R (R Z2805 u86 86) u102 102),Z6539,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3575,(R Z7137 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,Z7415,(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),(R (R Z4992 u12 12) u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2113 106),Z6034,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3037 63),Z6756,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4078 u12 12),(R Z7685 u92 92),(R Z268 u22 22)⟩,⟨Z1343,(R Z5153 u36 36),Z1343,Z1343⟩,⟨(R u49 Z2511 49),Z6174,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),(R Z6898 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4436 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1551 u86 86),(R (R Z5404 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6406,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3373,(R Z7040 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z785 79),(R Z4817 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1860,(R Z5805 u102 102),Z1860,Z1860⟩,⟨Z2860,Z6579,Z2860,Z2860⟩,⟨Z3620,Z7182,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R Z7569 u92 92),(R u1 Z92 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5018 u12 12) u36 36),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2236 u108 108),Z6067,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3083 44),Z6807,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4120 u12 12),Z7730,(R u79 Z331 79)⟩,⟨Z1395,(R (R Z5324 u22 22) u86 86),Z1395,Z1395⟩,⟨(R u113 Z2533 113),Z6202,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),Z6921,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4589 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1647 88),(R Z5471 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2694,(R Z6455 u92 92),Z2694,Z2694⟩,⟨Z3456,(R Z7076 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z864,(R Z4908 u12 12),Z864,Z864⟩,⟨(R Z1918 u102 102),Z5863,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6627,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3666,(R Z7227 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z3886,Z7609,Z141⟩,⟨Z1286,(R Z5044 u12 12),Z1286,Z1286⟩,⟨(R Z2319 u46 46),(R Z6106 u74 74),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3127 63),Z6829,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4258 u22 22) u86 86),Z7815,(R u88 Z391 88)⟩,⟨Z1482,(R (R Z5352 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u49 Z2550 49),Z6236,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3273 63),(R Z6973 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z695 u46 46),Z4684,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1737 u42 42),(R Z5598 u36 36),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2753,(R Z6491 u92 92),Z2753,Z2753⟩,⟨Z3505,(R (R Z7115 u74 74) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u84 Z948 84),(R (R (R Z4946 u12 12) u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2002 u40 40),Z5963,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),Z6710,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3706,Z7254,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3730,Z7269,(R u1 Z6 1)⟩,⟨(R u84 Z999 84),(R (R (R Z4951 u12 12) u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2010 104),Z5980,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2978,Z6718,Z2978,Z2978⟩⟩,⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3980,Z7631,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1291,(R Z5051 u12 12),Z1291,Z1291⟩,⟨Z2347,(R Z6120 u74 74),Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z6837,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4266 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1496,(R (R Z5362 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2571 113),Z6250,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3295 127),(R Z6981 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u110 Z717 110),Z4713,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1765,(R Z5671 u36 36),Z1765,Z1765⟩,⟨Z2765,Z6499,Z2765,Z2765⟩,⟨Z3524,(R Z7120 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3769,(R Z7342 u92 92),(R u65 Z28 65)⟩,⟨Z1064,(R Z4978 u12 12),Z1064,Z1064⟩,⟨(R u104 Z2081 104),Z6018,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3009,(R Z6742 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4059 u12 12) u22 22) u86 86),(R Z7654 u92 92),(R u65 Z227 65)⟩,⟨Z1307,Z5104,Z1307,Z1307⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6148 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,Z6882,Z3210,Z3210⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4308 u22 22) u86 86),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1530,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1530,Z1530⟩,⟨(R u113 Z2624 113),Z6310,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3335,Z7008,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4788 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,(R Z5778 u36 36),Z1814,Z1814⟩,⟨(R u63 Z2826 63),Z6558,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3585,(R Z7150 u74 74),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R Z7428 u92 92),(R u1 Z45 1)⟩,⟨(R u88 Z1159 88),(R Z5004 u12 12),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6042,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u127 Z3056 127),(R Z6767 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4088 u12 12) u102 102),Z7691,(R Z295 u102 102)⟩,⟨Z1362,Z5166,Z1362,Z1362⟩,⟨(R u49 Z2518 49),(R Z6187 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3239 63),(R Z6905 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4500,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5413 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2681,Z6414,Z2681,Z2681⟩,⟨Z3393,(R Z7047 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z793 79),(R Z4863 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,Z5823,Z1885,Z1885⟩,⟨(R (R Z2883 u24 24) u40 40),Z6594,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3639,Z7194,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z113,Z3874,Z7588,Z113⟩,⟨Z1256,(R (R Z5024 u12 12) u102 102),Z1256,Z1256⟩,⟨(R u44 Z2248 44),Z6079,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3091 44),Z6815,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4153 u102 102),Z7745,(R u79 Z344 79)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R (R Z5330 u22 22) u36 36) u86 86),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u113 Z2538 113),Z6212,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3261 127),Z6938,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4608 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5532 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6462 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R Z7098 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R Z889 u22 22),(R Z4917 u12 12),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1930,Z5886,Z1930,Z1930⟩,⟨(R u49 Z2926 49),Z6667,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3675,(R Z7235 u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,Z7290,(R u1 Z12 1)⟩,⟨(R u84 Z1006 84),(R Z4960 u12 12),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2063 104),(R Z5984 u92 92),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2990 u42 42),Z6723,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4016 u102 102),(R Z7635 u92 92),(R u84 Z181 84)⟩,⟨Z1295,(R (R Z5074 u22 22) u86 86),Z1295,Z1295⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6126 u74 74),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3164 127),Z6846,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4274 u22 22) u36 36) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1501,(R (R Z5368 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u113 Z2575 113),Z6260,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3299 127),Z6986,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4735 u12 12) u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),(R Z5724 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2776 u22 22),Z6522,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3542,(R Z7127 u74 74),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z7352,(R u65 Z32 65)⟩,⟨(R Z1071 u86 86),(R (R Z4982 u12 12) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2102,Z6025,Z2102,Z2102⟩,⟨Z3018,Z6748,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),(R Z4068 u12 12),(R Z7661 u92 92),(R u65 Z238 65)⟩,⟨Z1323,Z5116,Z1323,Z1323⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6162 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3217 110),(R Z6888 u74 74),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z512,Z4348,Z512,Z512⟩,⟨Z1538,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1538,Z1538⟩,⟨(R u113 Z2635 113),Z6338,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,Z7024,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4794 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1847,(R Z5788 u36 36),Z1847,Z1847⟩,⟨(R u127 Z2846 127),Z6563,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3595,(R Z7170 u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,Z7453,(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5009 u12 12),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 Z2192 44),(R Z6055 u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3063 127),Z6780,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4100 u12 12),Z7702,(R (R Z299 u86 86) u102 102)⟩,⟨Z1381,(R (R Z5313 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u113 Z2526 113),Z6192,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),Z6909,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R Z4565 u36 36),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5417 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2687,Z6446,Z2687,Z2687⟩,⟨Z3412,(R (R Z7056 u74 74) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4877,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1894,Z5829,Z1894,Z1894⟩,⟨(R u88 Z2892 88),Z6600,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3645,Z7217,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,Z7595,(R u65 Z118 65)⟩,⟨Z1262,(R Z5030 u12 12),Z1262,Z1262⟩,⟨(R u44 (R (R (R Z2266 u12 12) u36 36) u42 42) 44),Z6094,(R u44 (R (R (R Z2266 u12 12) u36 36) u42 42) 44),(R u44 (R (R (R Z2266 u12 12) u36 36) u42 42) 44)⟩,⟨(R Z3118 u108 108),(R Z6819 u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z375 u40 40),Z4168,Z7767,(R Z375 u40 40)⟩,⟨Z1465,(R (R Z5339 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u49 Z2543 49),Z6226,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3266 63),Z6961,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z669,(R Z4617 u102 102),Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5545 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6472 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,(R Z7105 u74 74),Z3491,Z3491⟩⟩,⟨⟨Z917,(R (R (R Z4938 u12 12) u22 22) u86 86),Z917,Z917⟩,⟨(R (R Z1946 u40 40) u46 46),Z5954,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u49 Z2932 49),Z6672,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3686,Z7239,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z7321,(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4968 u12 12),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2073 104),Z5992,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u106 Z3001 106),Z6730,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z189,Z4030,(R Z7642 u92 92),Z189⟩,⟨Z1299,(R (R (R Z5078 u22 22) u36 36) u86 86),Z1299,Z1299⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6132 u74 74),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3177,Z6857,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4282 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1507,(R (R Z5372 u22 22) u86 86),Z1507,Z1507⟩,⟨Z2594,Z6282,Z2594,Z2594⟩,⟨Z3319,Z6992,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R Z4745 u12 12),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,(R (R Z5758 u36 36) u102 102),Z1791,Z1791⟩,⟨(R (R Z2802 u86 86) u102 102),Z6535,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3560,(R Z7134 u74 74),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,Z7395,(R u1 Z37 1)⟩,⟨Z1129,(R Z4989 u12 12),Z1129,Z1129⟩,⟨(R Z2108 u42 42),(R Z6030 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),Z6753,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z249,(R Z4075 u12 12),(R Z7675 u92 92),Z249⟩,⟨(R (R Z1338 u74 74) u92 92),(R Z5139 u102 102),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨(R u110 (R u104 Z2495 104) 110),(R Z6168 u74 74),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u110 Z3222 110),(R Z6892 u74 74),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4386 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1547 u86 86),(R (R Z5394 u22 22) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2652,Z6347,Z2652,Z2652⟩,⟨Z3357,Z7035,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4798 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1854,(R Z5795 u102 102),Z1854,Z1854⟩,⟨(R u127 Z2852 127),Z6571,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3617,Z7177,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3849,Z7467,Z88⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5015 u12 12) u36 36),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2229,Z6062,Z2229,Z2229⟩,⟨(R u44 Z3074 44),Z6791,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4110 u12 12),Z7710,(R u15 Z317 15)⟩,⟨(R Z1390 u92 92),(R (R (R Z5317 u22 22) u36 36) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2530 113),Z6198,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z6916,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,(R Z4580 u36 36),Z618,Z618⟩,⟨Z1629,Z5463,Z1629,Z1629⟩,⟨(R u84 Z2691 84),(R Z6452 u92 92),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3420,(R (R Z7070 u74 74) u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4895,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,Z5855,Z1912,Z1912⟩,⟨(R u104 Z2899 104),Z6622,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3661,Z7224,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,Z7602,(R u65 Z129 65)⟩,⟨Z1282,(R Z5035 u12 12),Z1282,Z1282⟩,⟨Z2313,(R Z6102 u74 74),Z2313,Z2313⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z6826 u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4184,Z7795,(R (R Z379 u24 24) u40 40)⟩,⟨Z1479,(R (R Z5349 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u49 Z2547 49),Z6231,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3270 63),Z6970,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z688,Z4648,Z688,Z688⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5558 u102 102),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2744 113),(R Z6487 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3498,(R (R Z7109 u74 74) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z937,(R (R (R (R Z4942 u12 12) u22 22) u36 36) u86 86),Z937,Z937⟩,⟨Z1989,(R Z5959 u74 74),Z1989,Z1989⟩,⟨(R u113 Z2946 113),Z6706,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3701,Z7248,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7333 u92 92),(R u65 Z24 65)⟩,⟨Z1038,(R Z4973 u12 12),Z1038,Z1038⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5998,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u106 Z3005 106),(R (R Z6736 u74 74) u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z213 1),Z4048,(R Z7649 u92 92),(R u1 Z213 1)⟩,⟨Z1303,(R (R Z5086 u22 22) u86 86),Z1303,Z1303⟩,⟨Z2401,(R Z6139 u74 74),Z2401,Z2401⟩,⟨(R Z3200 u46 46),Z6871,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4298 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,(R (R (R Z5377 u22 22) u36 36) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2610 49),Z6290,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,Z6999,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),Z4764,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1800,(R Z5774 u36 36),Z1800,Z1800⟩,⟨Z2806,Z6540,Z2806,Z2806⟩,⟨Z3578,(R Z7142 u74 74),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7422,(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),(R Z5000 u12 12),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,Z6035,Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6758,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z269,(R Z4080 u12 12),(R Z7686 u92 92),Z269⟩,⟨Z1349,(R Z5155 u36 36),Z1349,Z1349⟩,⟨(R u49 Z2512 49),Z6175,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3234 63),(R Z6899 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4448,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1552 u86 86),(R (R Z5405 u22 22) u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6409,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3375,(R (R Z7041 u74 74) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z787 79),Z4822,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1863 104),(R Z5807 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2870,Z6580,Z2870,Z2870⟩,⟨Z3632,Z7186,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R Z7572 u92 92),(R u1 Z101 1)⟩,⟨Z1235,(R (R Z5019 u12 12) u36 36),Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z6068,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3085 44),Z6808,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4126 u22 22) u86 86),Z7731,(R u79 Z335 79)⟩,⟨Z1398,(R (R Z5326 u22 22) u86 86),Z1398,Z1398⟩,⟨(R u113 Z2534 113),Z6203,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z6922,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4592 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1655 u92 92),Z5510,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2700,(R Z6456 u92 92),Z2700,Z2700⟩,⟨Z3458,(R Z7081 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z4909 u12 12),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1919 u102 102),Z5864,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6662,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3668,(R Z7228 u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z3911 u22 22) u86 86),Z7611,(R (R Z162 u12 12) u20 20)⟩,⟨Z1287,(R Z5045 u12 12),Z1287,Z1287⟩,⟨(R u110 Z2326 110),(R Z6108 u74 74),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3128 63),Z6830,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4259 u22 22) u86 86),Z7816,(R u104 Z392 104)⟩,⟨Z1490,(R (R Z5355 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u49 Z2551 49),Z6242,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3274 63),(R Z6974 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u110 Z706 110),Z4688,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u106 Z1752 106),Z5607,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2755,(R Z6492 u92 92),Z2755,Z2755⟩,⟨Z3506,(R (R Z7116 u74 74) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u84 Z951 84),(R (R (R Z4947 u12 12) u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2004 104),Z5964,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2955 113),Z6711,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3724,Z7255,Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31003 ok31003)
