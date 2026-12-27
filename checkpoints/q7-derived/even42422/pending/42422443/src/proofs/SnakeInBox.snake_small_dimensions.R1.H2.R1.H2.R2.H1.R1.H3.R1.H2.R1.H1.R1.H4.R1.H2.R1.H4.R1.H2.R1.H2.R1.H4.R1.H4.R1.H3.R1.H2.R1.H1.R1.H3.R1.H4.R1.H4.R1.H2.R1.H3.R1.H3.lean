import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s17975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297978751853001097240) (lf 57349) (lf 57349)) (node (lf 1941645) (lf 9002776811174164250662) (lf 1941645) (lf 1941645)) (lf 7449944167) (lf 3162419)) (node (node (lf 1155085) (lf 990873288056496148) (lf 1155085) (lf 1155085)) (node (lf 137451504287914) (lf 127557308317744) (lf 137451504287914) (lf 137451504287914)) (lf 16175194287) (lf 3309933)) (node (node (lf 10537312403) (lf 1062924286098374664) (lf 10537312403) (lf 10537312403)) (node (lf 8781650092566125265038) (lf 1062970465587003452) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2039929) (lf 927848736091652124)) (node (node (lf 990878240020267148) (lf 9003056020057410568204) (lf 990878240020267148) (lf 990878240020267148)) (lf 67626072629275) (lf 2105567) (lf 1117012567442522202))) (node (node (node (lf 1409392645) (lf 9150404801462079504412) (lf 1409392645) (lf 1409392645)) (node (lf 62125695639569) (lf 9003001991155533185062) (lf 62125695639569) (lf 62125695639569)) (lf 9076870068535266164902) (lf 3326269)) (node (node (lf 9731956875) (lf 8559919828922833928200) (lf 9731956875) (lf 9731956875)) (node (lf 1663171) (lf 1098976173398392882) (lf 1663171) (lf 1663171)) (lf 132507057856721) (lf 3187075)) (node (node (lf 14429905047) (lf 9003001974662858768392) (lf 14429905047) (lf 14429905047)) (node (lf 12470512453668838203410) (lf 8560235117180634153034) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 9445854497302812360888) (lf 138551552344104)) (node (node (lf 1318945) (lf 81367887380500) (lf 1318945) (lf 1318945)) (lf 761947) (lf 2105593) (lf 702640709391581200))) (node (node (node (lf 7305658333200028598407) (lf 1135009369000722472) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443138197) (lf 1044949474168602666) (lf 16443138197) (lf 16443138197)) (lf 7449976939) (lf 3162451)) (node (node (lf 10035244966473436872712) (lf 7453250292487068925960) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 8486466157489704943750) (lf 1098992670234017842) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846315731) (lf 136352529055779)) (node (node (lf 12416458905) (lf 114358604922892) (lf 12416458905) (lf 12416458905)) (node (lf 7852499029) (lf 9003074072938827055186) (lf 7852499029) (lf 7852499029)) (lf 68727732084845) (lf 1080971125167358006)) (node (node (lf 30239724216359) (lf 891794094777925652) (lf 30239724216359) (lf 30239724216359)) (lf 121510733455517) (lf 3326217) (lf 783705504831881232))) (node (node (node (lf 9664798854) (lf 8855274920576303972398) (lf 9664798854) (lf 9664798854)) (node (lf 66524279021593) (lf 1044936275599491120) (lf 66524279021593) (lf 66524279021593)) (lf 8389533805) (lf 3490145)) (node (node (lf 10403094675) (lf 7748434226463977652232) (lf 10403094675) (lf 10403094675)) (node (lf 7315480589) (lf 9003002001051137835064) (lf 7315480589) (lf 7315480589)) (lf 16980549845) (lf 107212584583192)) (node (node (lf 33537051025429) (lf 9002902897670079692812) (lf 33537051025429) (lf 33537051025429)) (lf 1540295949585793046) (lf 141304224719069) (lf 954876383787122766)) (node (node (lf 31339370061833) (lf 945870280889876500) (lf 31339370061833) (lf 31339370061833)) (lf 942187) (lf 3359007) (lf 9298239956233342550032)))) (node (node (node (node (lf 155659) (lf 1116976278525247512) (lf 155659) (lf 155659)) (node (lf 61026184060971) (lf 1044926379994775590) (lf 61026184060971) (lf 61026184060971)) (lf 7449927719) (lf 3326259)) (node (node (lf 1946296333) (lf 129749620351036) (lf 1946296333) (lf 1946296333)) (node (lf 173731159187514) (lf 1098993765584617520) (lf 173731159187514) (lf 173731159187514)) (lf 16040911023) (lf 3482023)) (node (node (lf 954848893111279762) (lf 9002902895471056437256) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 14027440272) (lf 1099008059235991612) (lf 14027440272) (lf 14027440272)) (lf 13872496543863466164280) (lf 1080971123422527516)) (node (node (lf 221207) (lf 765693303735009300) (lf 221207) (lf 221207)) (lf 138003542139091) (lf 1153058960071049438) (lf 1135043458626453624))) (node (node (node (lf 2617319431) (lf 837765192095219752) (lf 2617319431) (lf 2617319431)) (node (lf 1369155862660448272) (lf 1098971775351783466) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 66528037642281) (lf 3195205)) (node (node (lf 11745222795) (lf 666607515668217864) (lf 11745222795) (lf 11745222795)) (node (lf 696325) (lf 8117459203021131530290) (lf 696325) (lf 696325)) (lf 1085498367919587536) (lf 3416479)) (node (node (lf 18143619751945) (lf 6272559594774731063308) (lf 18143619751945) (lf 18143619751945)) (node (lf 133605361361107) (lf 8707908148962381332554) (lf 133605361361107) (lf 133605361361107)) (lf 8389615675) (lf 927848737299611694)) (node (node (lf 2214797329) (lf 1062930883168043028) (lf 2214797329) (lf 2214797329)) (lf 8389369947) (lf 3195139) (lf 8855139796094808195088))) (node (node (node (lf 40133852209159) (lf 136347495497768) (lf 40133852209159) (lf 40133852209159)) (node (lf 134152768077972) (lf 9003056036550084984874) (lf 134152768077972) (lf 134152768077972)) (lf 16040960235) (lf 3408215)) (node (node (lf 114909770817677) (lf 8560054936911655288840) (lf 114909770817677) (lf 114909770817677)) (node (lf 7047028745) (lf 8560280139982768406578) (lf 7047028745) (lf 7047028745)) (lf 68727597867123) (lf 878297594512916496)) (node (node (lf 6107144219) (lf 7305712370893166362636) (lf 6107144219) (lf 6107144219)) (lf 14832804051) (lf 70926889558077) (lf 927848738104918074)) (node (node (lf 127005875364007) (lf 990873288056471572) (lf 127005875364007) (lf 127005875364007)) (lf 138553297944732) (lf 3178773) (lf 9297942718657935556624))) (node (node (node (lf 2885787659) (lf 9150422830154240180278) (lf 2885787659) (lf 2885787659)) (node (lf 12416639129) (lf 120952453562416) (lf 12416639129) (lf 12416639129)) (lf 16980517101) (lf 3195235)) (node (node (lf 14161240211) (lf 9002812823478508863496) (lf 14161240211) (lf 14161240211)) (node (lf 1695823) (lf 1062958370958917692) (lf 1695823) (lf 1695823)) (lf 8121147447) (lf 107212584845336)) (node (node (lf 51131384569877) (lf 8707773006888699510796) (lf 51131384569877) (lf 51131384569877)) (lf 16577650887) (lf 1153060609606975708) (lf 1117005970372755534)) (node (node (lf 1400875) (lf 1098992668220751892) (lf 1400875) (lf 1400875)) (lf 1892547) (lf 3522847) (lf 9150287705672744402968)))) (node (node (node (node (lf 1597575) (lf 783712100156768284) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122137102) (lf 8560118003799113007142) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16577798375) (lf 3211577)) (node (node (lf 10537279629) (lf 6567671468958578475016) (lf 10537279629) (lf 10537279629)) (node (lf 516151) (lf 1099008059235991600) (lf 516151) (lf 516151)) (lf 62129722695729) (lf 3277173)) (node (node (lf 5838675991) (lf 9002920909869565952008) (lf 5838675991) (lf 5838675991)) (node (lf 50033618231379) (lf 8707908146763358076998) (lf 50033618231379) (lf 50033618231379)) (lf 136905775456441) (lf 107214597963816)) (node (node (lf 1319067) (lf 7453250299084138692628) (lf 1319067) (lf 1319067)) (lf 120410684874907) (lf 1056893) (lf 6715299469142098378768))) (node (node (node (lf 10134560903) (lf 1135002771930857512) (lf 10134560903) (lf 10134560903)) (node (lf 11289920815357025861650) (lf 9002812842170206535722) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 108807751456828358694338600) (lf 3342661)) (node (node (lf 13892968591) (lf 8707529810309797806088) (lf 13892968591) (lf 13892968591)) (node (lf 12027664488512367419398) (lf 8117477217419641045042) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 7852679251) (lf 3383707)) (node (node (lf 10330428900450345598984) (lf 7748299120674179547148) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8929188018558074372242) (lf 1062970472298020956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980599003) (lf 1080971124630487086)) (node (node (lf 10805813393) (lf 7453286327881157722132) (lf 10805813393) (lf 10805813393)) (lf 1024093) (lf 3293443) (lf 79169669365776))) (node (node (node (lf 40134926082057) (lf 1117009263874179112) (lf 40134926082057) (lf 40134926082057)) (node (lf 93696104730989123407757334) (lf 891810587452260400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040943819) (lf 3440987)) (node (node (lf 936836693155217544) (lf 74770817613832) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 6107521035) (lf 9003056040948131495986) (lf 6107521035) (lf 6107521035)) (lf 13724936103172250681428) (lf 927848735286345744)) (node (node (lf 6107389979) (lf 891789696731414540) (lf 6107389979) (lf 6107389979)) (lf 16443482325) (lf 68726792364093) (lf 1080971125435793466)) (node (node (lf 126456052375686) (lf 7748524305053594992660) (lf 126456052375686) (lf 126456052375686)) (lf 1827023) (lf 3293461) (lf 837748700360425488))) (node (node (node (lf 5033517067) (lf 1080966172667084858) (lf 5033517067) (lf 5033517067)) (node (lf 16711622809) (lf 1062958370958917680) (lf 16711622809) (lf 16711622809)) (lf 7584210991) (lf 3342691)) (node (node (lf 46731190542357) (lf 8560117987306438590472) (lf 46731190542357) (lf 46731190542357)) (node (lf 1504262753983447054) (lf 1062960569982206012) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 16712130803) (lf 981891931351760920)) (node (node (lf 85837127663781805736280076) (lf 1044949472155336716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16644751572) (lf 1056887) (lf 1080980471888609364)) (node (node (lf 12550791339) (lf 9002956945263654748180) (lf 12550791339) (lf 12550791339)) (lf 133056612319426) (lf 3162411) (lf 83567715876888)))) (node (node (node (node (lf 106662426919046) (lf 1080949679992406044) (lf 106662426919046) (lf 106662426919046)) (node (lf 130853629116558) (lf 9002902911963730853926) (lf 130853629116558) (lf 130853629116558)) (lf 16040911015) (lf 3440955)) (node (node (lf 5301739535) (lf 7453115184498247565320) (lf 5301739535) (lf 5301739535)) (node (lf 17181376672) (lf 945853783786094642) (lf 17181376672) (lf 17181376672)) (lf 132507192107241) (lf 3424633)) (node (node (lf 12282159251) (lf 1098992667415445512) (lf 12282159251) (lf 12282159251)) (node (lf 63228026216531) (lf 1044949476316086346) (lf 63228026216531) (lf 63228026216531)) (lf 17249018089) (lf 117660831105064)) (node (node (lf 1269911) (lf 8560054943508725055508) (lf 1269911) (lf 1269911)) (lf 9224371956933029609626) (lf 17249050873) (lf 8043465042451602014224))) (node (node (node (lf 13355835527) (lf 1135007169977434152) (lf 13355835527) (lf 13355835527)) (node (lf 1089973376620322962) (lf 8707755008982864412714) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 16108036326) (lf 3359055)) (node (node (lf 26939175837705) (lf 747672308961034248) (lf 26939175837705) (lf 26939175837705)) (node (lf 118211393151111) (lf 945870282903142450) (lf 118211393151111) (lf 118211393151111)) (lf 16577896691) (lf 107214061027363)) (node (node (lf 12416393367) (lf 936839991353720844) (lf 12416393367) (lf 12416393367)) (node (lf 6241820755) (lf 1099008065410072684) (lf 6241820755) (lf 6241820755)) (lf 16846250171) (lf 927848737836482614)) (node (node (lf 319523) (lf 8560090972305744085012) (lf 319523) (lf 319523)) (lf 6241820701) (lf 3178761) (lf 1116971880478474256))) (node (node (node (lf 79791760605869320014209030) (lf 1135039055815114792) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1515577) (lf 1062947375842476080) (lf 1515577) (lf 1515577)) (lf 9224444023324234301610) (lf 3375457)) (node (node (lf 3422724115) (lf 801715504489578504) (lf 3422724115) (lf 3422724115)) (node (lf 1053962173196812426) (lf 1062950674377441336) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 139104664576213) (lf 1080971122617221136)) (node (node (lf 12550627467) (lf 1098955282677465100) (lf 12550627467) (lf 12550627467)) (lf 1761367) (lf 114852675792886373586534460) (lf 119859854393416)) (node (node (lf 57727649128487) (lf 8117477200926966628372) (lf 57727649128487) (lf 57727649128487)) (lf 193522637176864) (lf 3522841) (lf 1116971880478736400))) (node (node (node (lf 13624270987) (lf 1135039055815114824) (lf 13624270987) (lf 13624270987)) (node (lf 67624059232307) (lf 1044946171204288560) (lf 67624059232307) (lf 67624059232307)) (lf 110620845065368920025317422) (lf 3309929)) (node (node (lf 10182981044251920580612) (lf 114358336585736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 131405666967751) (lf 129756331606076) (lf 131405666967751) (lf 131405666967751)) (lf 16577880247) (lf 107212853018652)) (node (node (lf 121506840682637) (lf 9002956940865608237068) (lf 121506840682637) (lf 121506840682637)) (lf 16644735128) (lf 14093889000144529899582) (lf 1080981571400237142)) (node (node (lf 1053944579064422538) (lf 8707908119275567382548) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 7852630117) (lf 3326251) (lf 6715398552731947221016))))) (node (node (node (node (node (lf 90117) (lf 9297996766251510611992) (lf 90117) (lf 90117)) (node (lf 15839084684) (lf 828753594659766310) (lf 15839084684) (lf 15839084684)) (lf 7047274567) (lf 3227955)) (node (node (lf 1140957195) (lf 13959159856) (lf 1140957195) (lf 1140957195)) (node (lf 137451504287898) (lf 129756331606064) (lf 137451504287898) (lf 137451504287898)) (lf 16040943823) (lf 3211631)) (node (node (lf 10537345173) (lf 1098953083654209544) (lf 10537345173) (lf 10537345173)) (node (lf 8781650092016033906830) (lf 1098999263142838332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528306077753) (lf 954870333855924252)) (node (node (lf 990879889489035404) (lf 9003074034455920082956) (lf 990879889489035404) (lf 990879889489035404)) (lf 12765696388745191374874) (lf 2056439) (lf 1135026965952036954))) (node (node (node (lf 172037) (lf 1080949679992668188) (lf 172037) (lf 172037)) (node (lf 1369155862660497448) (lf 828755793683021866) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 1908841) (lf 3350935)) (node (node (lf 9731956871) (lf 8707493781512778776584) (lf 9731956871) (lf 9731956871)) (node (lf 1728707) (lf 7453376416366379712562) (lf 1728707) (lf 1728707)) (lf 141303419347153) (lf 3219847)) (node (node (lf 1253401) (lf 8707908112678497615880) (lf 1253401) (lf 1253401)) (node (lf 120410953392339) (lf 8560280153176907939914) (lf 120410953392339) (lf 120410953392339)) (lf 2056315) (lf 878301994572759086)) (node (node (lf 2214830105) (lf 114359141793812) (lf 2214830105) (lf 2214830105)) (lf 8389369947) (lf 2105585) (lf 6420169578360718196752))) (node (node (node (lf 1122313) (lf 113254932742184) (lf 1122313) (lf 1122313)) (node (lf 1515669) (lf 1098992669697146922) (lf 1515669) (lf 1515669)) (lf 7315742795) (lf 3277139)) (node (node (lf 114908697059469) (lf 936842190108573704) (lf 114908697059469) (lf 114908697059469)) (node (lf 7047028807) (lf 8560235103986494619698) (lf 7047028807) (lf 7047028807)) (lf 16309182643) (lf 878285499884830736)) (node (node (lf 12416393353) (lf 990868890009862156) (lf 12416393353) (lf 12416393353)) (node (lf 6241820693) (lf 9003056064037875679324) (lf 6241820693) (lf 6241820693)) (lf 68727732084797) (lf 1116999922186387510)) (node (node (lf 88859811084653856798556166) (lf 909808493555843092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139103053766813) (lf 3178765) (lf 7895990169053459496976))) (node (node (node (lf 10201669766) (lf 1080959575597318190) (lf 10201669766) (lf 10201669766)) (node (lf 1405154423445192728) (lf 1062950674377408560) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 13429788193594314408036) (lf 3514795)) (node (node (lf 12013707411) (lf 8117369107938839773192) (lf 12013707411) (lf 12013707411)) (node (lf 893021) (lf 9003074058645175894072) (lf 893021) (lf 893021)) (lf 1135043461982863572) (lf 878297595049787416)) (node (node (lf 33537319477269) (lf 936859782563315724) (lf 33537319477269) (lf 33537319477269)) (lf 14430134471) (lf 141304224653533) (lf 963883583041880142)) (node (node (lf 57728186064937) (lf 990906277163663380) (lf 57728186064937) (lf 57728186064937)) (lf 13060808272824844976162) (lf 3440927) (lf 702645107438092312)))) (node (node (node (node (lf 9518673074317735018500) (lf 9298113859841822457880) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 61026049777679) (lf 801731997163995174) (lf 61026049777679) (lf 61026049777679)) (lf 7986798663) (lf 3359031)) (node (node (lf 9887580933094851559428) (lf 1044946171204288575) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1423205656064114716) (lf 1062970465587003440) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 16040714415) (lf 3506545)) (node (node (lf 1237015) (lf 936859782294880264) (lf 1237015) (lf 1237015)) (node (lf 131955422773392) (lf 8560199086184591867974) (lf 131955422773392) (lf 131955422773392)) (lf 13872528070710259417144) (lf 1116999920441557020)) (node (node (lf 188431) (lf 6567806583544469602324) (lf 188431) (lf 188431)) (lf 121510733439131) (lf 2105473) (lf 5756068777307456864272))) (node (node (node (lf 4764803079) (lf 95662343831592) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 801734196187250730) (lf 1466419) (lf 1466419)) (lf 62129453998121) (lf 3227973)) (node (node (lf 13892706443) (lf 936830095480487944) (lf 13892706443) (lf 13892706443)) (node (lf 1459221260487163908) (lf 8560181060790966075442) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 1153054011731804368) (lf 3506557)) (node (node (lf 31337759285257) (lf 6567707499954620760076) (lf 31337759285257) (lf 31337759285257)) (node (lf 133605092909203) (lf 9003056054142271029322) (lf 133605092909203) (lf 133605092909203)) (lf 8255135803) (lf 954870335063883822)) (node (node (lf 270361) (lf 1098959680723877908) (lf 270361) (lf 270361)) (lf 761941) (lf 3219847) (lf 783705503087001616))) (node (node (node (lf 22541666230281) (lf 138546787188776) (lf 22541666230281) (lf 22541666230281)) (node (lf 1499191) (lf 9003074050948594499626) (lf 1499191) (lf 1499191)) (lf 16846266603) (lf 3424599)) (node (node (lf 720655664502898824) (lf 8707628889501600137224) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1663051) (lf 8707854092572713254962) (lf 1663051) (lf 1663051)) (lf 68727597867109) (lf 878301992559493136)) (node (node (lf 3959644179) (lf 8560090967907697573900) (lf 3959644179) (lf 3959644179)) (lf 16443416787) (lf 68727329366109) (lf 954870335869190202)) (node (node (lf 100067236438150) (lf 1044916484390223892) (lf 100067236438150) (lf 100067236438150)) (lf 138553297895580) (lf 3195157) (lf 819734301850910736))) (node (node (node (lf 5033271307) (lf 9297996782744185028662) (lf 5033271307) (lf 5033271307)) (node (lf 16711622839) (lf 129749620326448) (lf 16711622839) (lf 16711622839)) (lf 138554573168874) (lf 3228003)) (node (node (lf 14161436819) (lf 828737102253850632) (lf 14161436819) (lf 14161436819)) (node (lf 61028197556295) (lf 1098987168514752572) (lf 61028197556295) (lf 61028197556295)) (lf 7986896951) (lf 927848735823216664)) (node (node (lf 51131384569869) (lf 9002920912068589207564) (lf 51131384569869) (lf 51131384569869)) (lf 9076798001593970114710) (lf 1153060609606910172) (lf 1135020368882270286)) (node (node (lf 10994736881380318601250) (lf 8117513229723985657876) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1990891) (lf 3162407) (lf 783709901133512728)))) (node (node (node (node (lf 1204363) (lf 819740897712603164) (lf 1204363) (lf 1204363)) (node (lf 96218677297294) (lf 891803990382575654) (lf 96218677297294) (lf 96218677297294)) (lf 15638257863) (lf 3277113)) (node (node (lf 85771571798154) (lf 6789032397843495747592) (lf 85771571798154) (lf 85771571798154)) (node (lf 516143) (lf 9002839868166017318962) (lf 516143) (lf 516143)) (lf 13577380161132323242088) (lf 3309941)) (node (node (lf 3691175955) (lf 990906276358357000) (lf 3691175955) (lf 3691175955)) (node (lf 63227757764691) (lf 9003056051943247773766) (lf 63227757764691) (lf 63227757764691)) (lf 16712130745) (lf 107214866432040)) (node (node (lf 1319063) (lf 936842190913880084) (lf 1319063) (lf 1319063)) (lf 9224371956933029675210) (lf 8658034801) (lf 6862873421732043227152))) (node (node (node (lf 11208302727) (lf 100060390408232) (lf 11208302727) (lf 11208302727)) (node (lf 12550856883) (lf 909820588183748650) (lf 12550856883) (lf 12550856883)) (lf 136905372803303) (lf 3162439)) (node (node (lf 1187857) (lf 9002677715489687502856) (lf 1187857) (lf 1187857)) (node (lf 12027736546106405347334) (lf 8560199075189475590194) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7852679219) (lf 3408255)) (node (node (lf 10330428900450345582600) (lf 8117234002149041668108) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8929206032956583854226) (lf 1098999269317050460) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16980598971) (lf 1116999921649516590)) (node (node (lf 1319069) (lf 936846588960456724) (lf 1319069) (lf 1319069)) (lf 761885) (lf 3326211) (lf 954842291477217296))) (node (node (node (lf 79791760533807327459983364) (lf 1080981565829988392) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135802102669479) (lf 114361155076144) (lf 135802102669479) (lf 135802102669479)) (lf 16040943787) (lf 3473755)) (node (node (lf 1204243) (lf 114358336487432) (lf 1204243) (lf 1204243)) (node (lf 1053962173398212802) (lf 9003074055346641010738) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13724918087124272316500) (lf 954870333050617872)) (node (node (lf 12550643867) (lf 909804095509331980) (lf 12550643867) (lf 12550643867)) (lf 14832803989) (lf 114852675792889672658419804) (lf 1116999922454822970)) (node (node (lf 1035927981531652230) (lf 8117459186528457113620) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 23623368796) (lf 3326229) (lf 8855274904083629555728))) (node (node (node (lf 9597722763) (lf 1135009369000837178) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 1098987168514752560) (lf 1531963) (lf 1531963)) (lf 7449960495) (lf 3178857)) (node (node (lf 10182728842672787832836) (lf 8707691939896383438856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 114912858300615) (lf 1098989367538040892) (lf 114912858300615) (lf 114912858300615)) (lf 16712130791) (lf 1080971123154092056)) (node (node (lf 86322065875085) (lf 1062963870664851468) (lf 86322065875085) (lf 86322065875085)) (lf 14363033752) (lf 1007735) (lf 1117009268907638868)) (node (node (lf 11745452171) (lf 8560280123490093989908) (lf 11745452171) (lf 11745452171)) (lf 7315726437) (lf 3195179) (lf 1080947480969150488)))) (node (node (node (node (lf 872488965) (lf 1116978477548240924) (lf 872488965) (lf 872488965)) (node (lf 26941189333009) (lf 936859784308146214) (lf 26941189333009) (lf 26941189333009)) (lf 16577781959) (lf 3506491)) (node (node (lf 5301723147) (lf 936825697433911304) (lf 5301723147) (lf 5301723147)) (node (lf 2097312) (lf 990889780730888242) (lf 2097312) (lf 2097312)) (lf 132507192107217) (lf 3449251)) (node (node (lf 14429642899) (lf 8707809033486695284744) (lf 14429642899) (lf 14429642899)) (node (lf 50033618214931) (lf 1062963874825601098) (lf 50033618214931) (lf 50033618214931)) (lf 141303956185273) (lf 119859854393384)) (node (node (lf 1269903) (lf 8707628896098669903892) (lf 1269903) (lf 1269903)) (lf 9224371956382669815962) (lf 17249050865) (lf 8855121781696298680336))) (node (node (node (lf 11208417415) (lf 102259413696552) (lf 11208417415) (lf 11208417415)) (node (lf 1515699) (lf 9002902914162754109482) (lf 1515699) (lf 1515699)) (lf 16644907238) (lf 3408207)) (node (node (lf 26940249612297) (lf 8560036922513145774088) (lf 26940249612297) (lf 26940249612297)) (node (lf 1035945575865442498) (lf 990906279176929330) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16846332147) (lf 107214597963811)) (node (node (lf 88520954912905) (lf 9002758782482003574796) (lf 88520954912905) (lf 88520954912905)) (node (lf 7852433491) (lf 8707854110164899299410) (lf 7852433491) (lf 7852433491)) (lf 16846119099) (lf 954870335600754742)) (node (node (lf 352291) (lf 8707664924895688933396) (lf 352291) (lf 352291)) (lf 68725718556701) (lf 3211529) (lf 1134986279256391696))) (node (node (node (lf 79791760605869320014209028) (lf 1135043453861691432) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339772715033) (lf 1098976173398310960) (lf 31339772715033) (lf 31339772715033)) (lf 1941613) (lf 3408225)) (node (node (lf 5570207763) (lf 7305712368694143107080) (lf 5570207763) (lf 5570207763)) (node (lf 761931) (lf 1098979471933276216) (lf 761931) (lf 761931)) (lf 16980549875) (lf 1116999919636250640)) (node (node (lf 14698373275) (lf 936857583540027404) (lf 14698373275) (lf 14698373275)) (lf 65426781003847) (lf 139105067245805) (lf 131954482479176)) (node (node (lf 31338833174537) (lf 8560199058696801173524) (lf 31338833174537) (lf 31338833174537)) (lf 23623368736) (lf 3391773) (lf 1134986279256653840))) (node (node (node (lf 11476885643) (lf 1098953083654234120) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665754) (lf 1098989367538040880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175194347) (lf 3178861)) (node (node (lf 10182981046450943836164) (lf 945830694041911304) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8781650092566125297862) (lf 134154378182716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577781975) (lf 878297595318222876)) (node (node (lf 121506572181645) (lf 8707854071681992327180) (lf 121506572181645) (lf 121506572181645)) (lf 1794139) (lf 2105595) (lf 1117010368419266646)) (node (node (lf 1400973) (lf 9003056024455457079316) (lf 1400973) (lf 1400973)) (lf 893029) (lf 3359023) (lf 8855220865286147522584))))) (node (node (node (node (node (lf 155653) (lf 954846689523990552) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 91263492030502) (lf 1433647) (lf 1433647)) (lf 7047274535) (lf 3277107)) (node (node (lf 1946263563) (lf 97860763222066) (lf 1946263563) (lf 1946263563)) (node (lf 137451504222362) (lf 134154378182704) (lf 137451504222362) (lf 137451504222362)) (lf 16040943791) (lf 3285391)) (node (node (lf 14295441557) (lf 936857583271591944) (lf 14295441557) (lf 14295441557)) (node (lf 132505178595473) (lf 1062977062656868412) (lf 132505178595473) (lf 132505178595473)) (lf 13872528070710259515496) (lf 963877533110681628)) (node (node (lf 270359) (lf 8707610881700160389140) (lf 270359) (lf 270359)) (lf 12765696388745191309338) (lf 2056431) (lf 1117024662070427760))) (node (node (node (lf 1006706695) (lf 9298140883638609985564) (lf 1006706695) (lf 1006706695)) (node (lf 11216124826914795094032) (lf 114360618188842) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 66528037642341) (lf 3547567)) (node (node (lf 11745239183) (lf 9002641686692668473352) (lf 11745239183) (lf 11745239183)) (node (lf 696393) (lf 936857586090164274) (lf 696393) (lf 696393)) (lf 141303419314385) (lf 3375485)) (node (node (lf 13745439023113) (lf 9003056017858387312648) (lf 13745439023113) (lf 13745439023113)) (node (lf 133605092925651) (lf 8707854105766852788298) (lf 133605092925651) (lf 133605092925651)) (lf 8389615723) (lf 878304193596047406)) (node (node (lf 2214830097) (lf 945837291111579668) (lf 2214830097) (lf 2214830097)) (lf 6241869853) (lf 3162371) (lf 6862891436130552741904))) (node (node (node (lf 13745036271623) (lf 119852807815208) (lf 13745036271623) (lf 13745036271623)) (node (lf 2007225) (lf 9003001993354556440618) (lf 2007225) (lf 2007225)) (lf 7315742763) (lf 3293523)) (node (node (lf 88520417976457) (lf 7748398197666958622728) (lf 88520417976457) (lf 88520417976457)) (node (lf 4899528713) (lf 8707809056576439468082) (lf 4899528713) (lf 4899528713)) (lf 9224480056519836713138) (lf 878287698908119056)) (node (node (lf 1269787) (lf 1098955282677366796) (lf 1269787) (lf 1269787)) (node (lf 64327672045589) (lf 9003074078436385194076) (lf 64327672045589) (lf 64327672045589)) (lf 68727732019261) (lf 1135014320695902262)) (node (node (lf 88859811120682653817520134) (lf 114359141892116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 138553297944788) (lf 3457297) (lf 8855220860888101011472))) (node (node (node (lf 10201727113) (lf 9150666020136072118318) (lf 10201727113) (lf 10201727113)) (node (lf 11511308765289750265880) (lf 1098979471933243440) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16175177963) (lf 3539297)) (node (node (lf 14161191059) (lf 8560090965708674318344) (lf 14161191059) (lf 14161191059)) (node (lf 761869) (lf 114362497417276) (lf 761869) (lf 761869)) (lf 2023543) (lf 878301993096364056)) (node (node (lf 33537050976269) (lf 8117477196528920117260) (lf 33537050976269) (lf 33537050976269)) (lf 16577650899) (lf 139104664527069) (lf 981897981551394894)) (node (node (lf 57727649128457) (lf 1044949472692207636) (lf 57727649128457) (lf 57727649128457)) (lf 1925351) (lf 3473695) (lf 6715317487938654404632)))) (node (node (node (node (lf 1138823) (lf 9150666008041444212760) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 7305712385186817523750) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6912794663) (lf 3424567)) (node (node (lf 9731940491) (lf 5460866824533992112136) (lf 9731940491) (lf 9731940491)) (node (lf 173731159187484) (lf 1098999263142838320) (lf 173731159187484) (lf 173731159187484)) (lf 1974385) (lf 3539313)) (node (node (lf 1677910035) (lf 8560199052099731406856) (lf 1677910035) (lf 1677910035)) (node (lf 131955422773392) (lf 1044949476047650886) (lf 131955422773392) (lf 131955422773392)) (lf 13872528070710125199416) (lf 1135014318951071772)) (node (node (lf 516119) (lf 765693304540315668) (lf 516119) (lf 516119)) (lf 138003542139083) (lf 8658067577) (lf 684626310882066448))) (node (node (node (lf 4765048839) (lf 1080959575597105192) (lf 4765048839) (lf 4765048839)) (node (lf 11289668611578869858322) (lf 7305712387385840779306) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 66527500509225) (lf 3260741)) (node (node (lf 11745222791) (lf 7748299118475156291592) (lf 11745222791) (lf 11745222791)) (node (lf 47834058006599) (lf 8707755013380910923826) (lf 47834058006599) (lf 47834058006599)) (lf 1153054011597586640) (lf 3539325)) (node (node (lf 10330320810210796666888) (lf 666609714691473420) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8929206034056162730178) (lf 9003074068540780544074) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980599027) (lf 963877534318641198)) (node (node (lf 270353) (lf 801722101559345172) (lf 270353) (lf 270353)) (lf 8389369941) (lf 3260675) (lf 819734300642836496))) (node (node (node (lf 40133852274697) (lf 1117005965339246632) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339772796967) (lf 828760191729549360) (lf 31339772796967) (lf 31339772796967)) (lf 15906726091) (lf 3359067)) (node (node (lf 936828446616682632) (lf 9002776794681489833992) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6107553867) (lf 9003001997752602951730) (lf 6107553867) (lf 6107553867)) (lf 68727597867093) (lf 878304191582781456)) (node (node (lf 3959644171) (lf 8707664920497642422284) (lf 3959644171) (lf 3959644171)) (lf 14295916693) (lf 68727329366077) (lf 963877535123947578)) (node (node (lf 126456052433063) (lf 1062930883168141332) (lf 126456052433063) (lf 126456052433063)) (lf 1827035) (lf 3227925) (lf 8855256889685120040976))) (node (node (node (lf 2885804043) (lf 9150666024534118629430) (lf 2885804043) (lf 2885804043)) (node (lf 1515673) (lf 134148203708464) (lf 1515673) (lf 1515673)) (lf 1957999) (lf 3260771)) (node (node (lf 1220629) (lf 7453313342881852227592) (lf 1220629) (lf 1220629)) (node (lf 43435743043599) (lf 990902974870536252) (lf 43435743043599) (lf 43435743043599)) (lf 7986798647) (lf 954870333587488792)) (node (node (lf 85837127537679366701088780) (lf 945870280353005580) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 14430150809) (lf 1139548161054703836) (lf 963886881576763476)) (node (node (lf 10994736874783047434250) (lf 8560235087493820203028) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1925315) (lf 3227943) (lf 819738698689347608)))) (node (node (node (node (lf 1597579) (lf 837755296490520604) (lf 1597579) (lf 1597579)) (node (lf 130853629149350) (lf 1098969576328626214) (lf 130853629149350) (lf 130853629149350)) (lf 15638257831) (lf 3359035)) (node (node (lf 1171471) (lf 630578718649188360) (lf 1171471) (lf 1171471)) (node (lf 1507488) (lf 891810587452342322) (lf 1507488) (lf 1507488)) (lf 13577380161132323242032) (lf 3252619)) (node (node (lf 5838921751) (lf 1044949471886901256) (lf 5838921751) (lf 5838921751)) (node (lf 47834460741651) (lf 9003074066341757288518) (lf 47834460741651) (lf 47834460741651)) (lf 16712114409) (lf 113262784528424)) (node (node (lf 1319055) (lf 7748398204264028389396) (lf 1319055) (lf 1319055)) (lf 8191345281055680184474) (lf 1056889) (lf 684626313029550096))) (node (node (node (lf 13355786375) (lf 1080963973643681832) (lf 13355786375) (lf 13355786375)) (node (lf 12550824083) (lf 1062942977796046890) (lf 12550824083) (lf 12550824083)) (lf 136355549880550) (lf 3260743)) (node (node (lf 9346855575561) (lf 747672308155727880) (lf 9346855575561) (lf 9346855575561)) (node (lf 12027736550504451858438) (lf 8707773027779420438578) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7986896979) (lf 3506559)) (node (node (lf 84122774184073) (lf 8707529812508821061644) (lf 84122774184073) (lf 84122774184073)) (node (lf 8929206034056095482002) (lf 1062977069367787624) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315739) (lf 878304194132918326)) (node (node (lf 1319065) (lf 7748434233061047418900) (lf 1319065) (lf 1319065)) (lf 8389369885) (lf 3482023) (lf 981863889644093456))) (node (node (node (lf 79791760605864921497911300) (lf 1117012562409111592) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1107986675685277862) (lf 945853783786012720) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16846250187) (lf 3539291)) (node (node (lf 1543675923) (lf 1044909887320358920) (lf 1543675923) (lf 1543675923)) (node (lf 981897982089117834) (lf 990893079265771576) (lf 981897982089117834) (lf 981897982089117834)) (lf 13724936101522781798484) (lf 963877532305375248)) (node (node (lf 14698127515) (lf 114358605021196) (lf 14698127515) (lf 14698127515)) (lf 16443416725) (lf 114852675792889672658288700) (lf 1135014320964337722)) (node (node (lf 31339370061863) (lf 8707754996888236507156) (lf 31339370061863) (lf 31339370061863)) (lf 23623073824) (lf 3424537) (lf 9297996761853464100880))) (node (node (node (lf 10403029131) (lf 9298276008120105762874) (lf 10403029131) (lf 10403029131)) (node (lf 33539064487979) (lf 114362765885488) (lf 33539064487979) (lf 33539064487979)) (lf 7449927759) (lf 3211625)) (node (node (lf 83418980732527781374738436) (lf 891787497708158984) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131405666967755) (lf 120960238452796) (lf 131405666967755) (lf 131405666967755)) (lf 16712130775) (lf 1116999920173121560)) (node (node (lf 121506572230797) (lf 1098992667683880972) (lf 121506572230797) (lf 121506572230797)) (lf 136353804877976) (lf 974959) (lf 1135023667417153620)) (node (node (lf 15772016811) (lf 8707854076080038838292) (lf 15772016811) (lf 15772016811)) (lf 7852597349) (lf 3244331) (lf 1116976278524985368)))) (node (node (node (node (lf 1409359877) (lf 6862972507520915324956) (lf 1409359877) (lf 1409359877)) (node (lf 62125695688745) (lf 9002920926362240368678) (lf 62125695688745) (lf 62125695688745)) (lf 16577781927) (lf 3522875)) (node (node (lf 5301723143) (lf 7748263089678137262088) (lf 5301723143) (lf 5301723143)) (node (lf 17181376672) (lf 1044932977064640562) (lf 17181376672) (lf 17181376672)) (lf 132507192074449) (lf 3506553)) (node (node (lf 12282159239) (lf 9002956938666584981512) (lf 12282159239) (lf 12282159239)) (node (lf 12470512453668972429395) (lf 1098992671844630602) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 17249018041) (lf 131954482479144)) (node (node (lf 1237135) (lf 9002776801278559600660) (lf 1237135) (lf 1237135)) (lf 1810525) (lf 2105597) (lf 9150269686876188377104))) (node (node (node (lf 13355901063) (lf 1080966172666970152) (lf 13355901063) (lf 13355901063)) (node (lf 1466517) (lf 8560199070791429079082) (lf 1466517) (lf 1466517)) (lf 16644964585) (lf 3457359)) (node (node (lf 10035172900632860393480) (lf 765686707470549000) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1035941177349128326) (lf 1044949474705473586) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16443662547) (lf 116561319460899)) (node (node (lf 10805780629) (lf 9002776796880513089548) (lf 10805780629) (lf 10805780629)) (node (lf 5704933397) (lf 9003002015344788996178) (lf 5704933397) (lf 5704933397)) (lf 9298289549712696230074) (lf 963877534855512118)) (node (node (lf 417827) (lf 9002812830075578630164) (lf 417827) (lf 417827)) (lf 8389369885) (lf 3260681) (lf 6715398548333900709904))) (node (node (node (lf 83572548509830) (lf 8855256906177794457646) (lf 83572548509830) (lf 83572548509830)) (node (lf 66524279136297) (lf 101159096746032) (lf 66524279136297) (lf 66524279136297)) (lf 8389501035) (lf 3440993)) (node (node (lf 5570453523) (lf 7453286321284087955464) (lf 5570453523) (lf 5570453523)) (node (lf 893003) (lf 8560199078488010473528) (lf 893003) (lf 893003)) (lf 16443662549) (lf 1135014318145765392)) (node (node (lf 8043618171440365453450) (lf 8560181039900245147660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 47834326425623) (lf 139105067245789) (lf 136352529055816)) (node (node (lf 57728185999399) (lf 8707773011286746021908) (lf 57728185999399) (lf 57728185999399)) (lf 942181) (lf 3490077) (lf 9298113855443775946768))) (node (node (node (lf 13624369291) (lf 114358605045772) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550600218) (lf 115462680231984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16175194343) (lf 3244397)) (node (node (lf 10182981046451145187332) (lf 990866690986704904) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8191291231262545068174) (lf 1062964968028782652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577781943) (lf 878301993364799516)) (node (node (lf 720662262378037388) (lf 9003001976861882023948) (lf 720662262378037388) (lf 720662262378037388)) (lf 67626072694859) (lf 2105591) (lf 1135024766928781398)) (node (node (lf 1941675) (lf 9003074038853966594068) (lf 1941675) (lf 1941675)) (lf 958565) (lf 3211569) (lf 9150368770466037219352))))) (node (node (node (node (node (lf 155655) (lf 1080947480969412632) (lf 155655) (lf 155655)) (node (lf 26941189349415) (lf 114360349753382) (lf 26941189349415) (lf 26941189349415)) (lf 7449927751) (lf 3309875)) (node (node (lf 15944059559941) (lf 1062947375842582578) (lf 15944059559941) (lf 15944059559941)) (node (lf 68723570860061) (lf 990907372917112880) (lf 68723570860061) (lf 68723570860061)) (lf 16040911055) (lf 3457393)) (node (node (lf 14295474325) (lf 8707754990291166740488) (lf 14295474325) (lf 14295474325)) (node (lf 16107839694) (lf 1099005860212703292) (lf 16107839694) (lf 16107839694)) (lf 13872528070710259515448) (lf 981891931620196380)) (node (node (lf 270351) (lf 9002758786880050085908) (lf 270351) (lf 270351)) (lf 121510733439179) (lf 2023663) (lf 1135039060579942512))) (node (node (node (lf 1543577607) (lf 819750793317302312) (lf 1543577607) (lf 1543577607)) (node (lf 1369155862660497424) (lf 990885382684278826) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 66528037642313) (lf 3178821)) (node (node (lf 13892722831) (lf 6567707497755597504520) (lf 13892722831) (lf 13892722831)) (node (lf 827477) (lf 7748524321546269409330) (lf 827477) (lf 827477)) (lf 1153054011731837160) (lf 3391869)) (node (node (lf 31337759301653) (lf 9003074032256896827400) (lf 31337759301653) (lf 31337759301653)) (node (lf 118211795902611) (lf 9003002010946742485066) (lf 118211795902611) (lf 118211795902611)) (lf 8389615707) (lf 107214061240366)) (node (node (lf 270365) (lf 990873288056373268) (lf 270365) (lf 270365)) (lf 6241869909) (lf 3187075) (lf 702640711539064848))) (node (node (node (lf 40133315338247) (lf 131948912115752) (lf 40133315338247) (lf 40133315338247)) (node (lf 2007189) (lf 8707908131370195288106) (lf 2007189) (lf 2007189)) (lf 7181262891) (lf 3359063)) (node (node (lf 114908697043081) (lf 8117333079141820743688) (lf 114908697043081) (lf 114908697043081)) (node (lf 57729259986953) (lf 9002956961756329164850) (lf 57729259986953) (lf 57729259986953)) (lf 2007157) (lf 107212047712272)) (node (node (lf 3959660571) (lf 801717703512834060) (lf 3959660571) (lf 3959660571)) (node (lf 7852433429) (lf 9003074085033454960744) (lf 7852433429) (lf 7852433429)) (lf 70926889558125) (lf 107214866546746)) (node (node (lf 100617059360903) (lf 945837291111677972) (lf 100617059360903) (lf 100617059360903)) (lf 121510666338460) (lf 3522833) (lf 9150368766067990708240))) (node (node (node (lf 1138699) (lf 9298239972726016966702) (lf 1138699) (lf 1138699)) (node (lf 1515703) (lf 13959135280) (lf 1515703) (lf 1515703)) (lf 16980484331) (lf 3162467)) (node (node (lf 14161207443) (lf 8707664918298619166728) (lf 14161207443) (lf 14161207443)) (node (lf 892941) (lf 1044943972181000252) (lf 892941) (lf 892941)) (lf 8121147479) (lf 878304192119652376)) (node (node (lf 51129237020685) (lf 8560199054298754662412) (lf 51129237020685) (lf 51129237020685)) (lf 14430134423) (lf 1153060609606975724) (lf 1080977173353726030)) (node (node (lf 57728185999369) (lf 1062963871201722388) (lf 57728185999369) (lf 57728185999369)) (lf 1990887) (lf 3490079) (lf 6862891440528599253016)))) (node (node (node (node (lf 1204359) (lf 9298275989428408090648) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 9002812839971183280166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16040927463) (lf 3522871)) (node (node (lf 10537246859) (lf 6272523563778688778248) (lf 10537246859) (lf 10537246859)) (node (lf 516155) (lf 1099005860212703280) (lf 516155) (lf 516155)) (lf 62129856946281) (lf 3178869)) (node (node (lf 3691192343) (lf 8707773004689676255240) (lf 3691192343) (lf 3691192343)) (node (lf 16107839632) (lf 9003002008747719229510) (lf 16107839632) (lf 16107839632)) (lf 16712130793) (lf 107214061027368)) (node (node (lf 10551816850932691550222) (lf 7305676346494193844244) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 138003407855819) (lf 8658067569) (lf 6420151563962208682000))) (node (node (node (lf 9597689991) (lf 1116988373152940072) (lf 9597689991) (lf 9597689991)) (node (lf 11289920813158002606098) (lf 8707664936990316838954) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 108807456308923179341512744) (lf 3293509)) (node (node (lf 13892706439) (lf 8117233999950018412552) (lf 13892706439) (lf 13892706439)) (node (lf 56630687899719) (lf 9002902918560800620594) (lf 56630687899719) (lf 56630687899719)) (lf 1990771) (lf 3359103)) (node (node (lf 10330428900450345598996) (lf 7453151215494289850380) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8043744303020015894674) (lf 1044950576230367314) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599019) (lf 981891932828155950)) (node (node (lf 10805813401) (lf 7305712375291212873748) (lf 10805813401) (lf 10805813401)) (lf 6241820701) (lf 3285391) (lf 837748699420753936))) (node (node (node (lf 40134926016521) (lf 1080980466318344232) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407855638) (lf 97860561813552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906726059) (lf 3391835)) (node (node (lf 936836693155233932) (lf 828737101985349640) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7181393995) (lf 8707908135768241799218) (lf 7181393995) (lf 7181393995)) (lf 13724936103172250681444) (lf 107212047974416)) (node (node (lf 6107127819) (lf 9002812825677532119052) (lf 6107127819) (lf 6107127819)) (lf 121510330785941) (lf 68727329235005) (lf 981891933633462330)) (node (node (lf 126455515504774) (lf 1098959680723976212) (lf 126455515504774) (lf 126455515504774)) (lf 1827031) (lf 3277077) (lf 9150404794865009737744))) (node (node (node (lf 2885902347) (lf 9298276005921082507318) (lf 2885902347) (lf 2885902347)) (node (lf 2039993) (lf 114362497417264) (lf 2039993) (lf 2039993)) (lf 7584211023) (lf 3309923)) (node (node (lf 15944596496403) (lf 936849886690082824) (lf 15944596496403) (lf 15944596496403)) (node (lf 1504262753983479822) (lf 1044946171204288572) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 7986667575) (lf 963877532842246168)) (node (node (lf 85837127663781805736280084) (lf 990906276626792460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711868569) (lf 1153060609204256988) (lf 981901280086278228)) (node (node (lf 10994736881380117200906) (lf 8707809040083765051412) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1990851) (lf 3309863) (lf 837753097467265048)))) (node (node (node (node (lf 1597587) (lf 85766739132444) (lf 1597587) (lf 1597587)) (node (lf 130853629149326) (lf 8707755006783841157158) (lf 130853629149326) (lf 130853629149326)) (lf 16040911047) (lf 3391803)) (node (node (lf 3154255887) (lf 7305541231908302716936) (lf 3154255887) (lf 3154255887)) (node (lf 2097336) (lf 114361155158066) (lf 2097336) (lf 2097336)) (lf 13577380161132323209264) (lf 3375481)) (node (node (lf 14429659287) (lf 1062963870396416008) (lf 14429659287) (lf 14429659287)) (node (lf 63228026200147) (lf 990906280787542090) (lf 63228026200147) (lf 63228026200147)) (lf 16712114361) (lf 116561319460904)) (node (node (lf 1826977) (lf 8117333085738890510356) (lf 1826977) (lf 1826977)) (lf 9224371956933029675162) (lf 1056881) (lf 7822104113566684741648))) (node (node (node (lf 11208351879) (lf 1116992771199516712) (lf 11208351879) (lf 11208351879)) (node (lf 133602945163411) (lf 8560181056392919564330) (lf 133602945163411) (lf 133602945163411)) (lf 136355549880550) (lf 3342663)) (node (node (lf 26939175854089) (lf 6789149491433807593480) (lf 26939175854089) (lf 26939175854089)) (node (lf 127008023109831) (lf 9002920932959310135346) (lf 127008023109831) (lf 127008023109831)) (lf 7718199347) (lf 107212852977692)) (node (node (lf 10268893333) (lf 9002677717688710758412) (lf 10268893333) (lf 10268893333)) (node (lf 1744981) (lf 1099005866386817128) (lf 1744981) (lf 1744981)) (lf 16846250203) (lf 107214598111286)) (node (node (lf 1319057) (lf 8117369114535909539860) (lf 1319057) (lf 1319057)) (lf 8389369941) (lf 3383707) (lf 1080943082922639376))) (node (node (node (lf 79791760605869319544422404) (lf 1117024657037197352) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1107986675685277846) (lf 990889780730806320) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 15772246187) (lf 3318163)) (node (node (lf 1812111379) (lf 1098953083654111240) (lf 1812111379) (lf 1812111379)) (node (lf 1053955576127045770) (lf 1044936275599523896) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 13724936103172250566740) (lf 981891930814890000)) (node (node (lf 12550627475) (lf 1062926485121630220) (lf 12550627475) (lf 12550627475)) (lf 1098999269653364884) (lf 114852675792889672121417788) (lf 113262784528456)) (node (node (lf 26940786663433) (lf 9002902902068126203924) (lf 26940786663433) (lf 26940786663433)) (lf 193522637176864) (lf 3490073) (lf 1080943082922901520))) (node (node (node (lf 13624254603) (lf 1080980466318344264) (lf 13624254603) (lf 13624254603)) (node (lf 33539064487963) (lf 990902974870536240) (lf 33539064487963) (lf 33539064487963)) (lf 7449731119) (lf 3260777)) (node (node (lf 10182981046451145187346) (lf 909801896486076424) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 114912858300559) (lf 127557308317756) (lf 114912858300559) (lf 114912858300559)) (lf 16577880279) (lf 1135014318682636312)) (node (node (lf 88521223348365) (lf 8117513225325939146764) (lf 88521223348365) (lf 88521223348365)) (lf 16644751512) (lf 909375) (lf 981902379597906006)) (node (node (lf 12550758539) (lf 9003001981259928535060) (lf 12550758539) (lf 12550758539)) (lf 860261) (lf 3309867) (lf 1134990677302902808)))) (node (node (node (node (lf 73733) (lf 8855220867485170778140) (lf 73733) (lf 73733)) (node (lf 62125695688721) (lf 1098992669428711462) (lf 62125695688721) (lf 62125695688721)) (lf 15503777959) (lf 3178813)) (node (node (lf 5301985295) (lf 8117197971152999383048) (lf 5301985295) (lf 5301985295)) (node (lf 1630403) (lf 1062947375842558002) (lf 1630403) (lf 1630403)) (lf 141303419347177) (lf 3539321)) (node (node (lf 14429642887) (lf 8707854069482969071624) (lf 14429642887) (lf 14429642887)) (node (lf 12470512451469814947858) (lf 8117513259410799607882) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16712016057) (lf 136352529055784)) (node (node (lf 999887088542466190) (lf 801722100888240148) (lf 999887088542466190) (lf 999887088542466190)) (lf 6241869909) (lf 17249018097) (lf 9297843639466133225488))) (node (node (node (lf 13356032135) (lf 1116994970222805032) (lf 13356032135) (lf 13356032135)) (node (lf 2007219) (lf 9002920928561263624234) (lf 2007219) (lf 2007219)) (lf 1925227) (lf 3539279)) (node (node (lf 10035244966473436872716) (lf 7305676339897124077576) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1035945575395639430) (lf 1062963873214988338) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577880275) (lf 117660831105059)) (node (node (lf 10268876937) (lf 909804095509233676) (lf 10268876937) (lf 10268876937)) (node (lf 64327135158293) (lf 9003056058540317540434) (lf 64327135158293) (lf 64327135158293)) (lf 2072701) (lf 981891933365026870)) (node (node (lf 1368103) (lf 9002839851673342902292) (lf 1368103) (lf 1368103)) (lf 139103053766869) (lf 3293449) (lf 6862972500923845558288))) (node (node (node (lf 83572548509830) (lf 837765193034842158) (lf 83572548509830) (lf 83572548509830)) (node (lf 66524279136281) (lf 114361557778480) (lf 66524279136281) (lf 66524279136281)) (lf 68727060930661) (lf 3473761)) (node (node (lf 10134659219) (lf 936846588155150344) (lf 10134659219) (lf 10134659219)) (node (lf 614413) (lf 8707854095871248138296) (lf 614413) (lf 614413)) (lf 16980582645) (lf 878287699444989976)) (node (node (lf 1286173) (lf 8707754992490189996044) (lf 1286173) (lf 1286173)) (lf 1540295949585891350) (lf 139105067180253) (lf 138551552344136)) (node (node (lf 57727112241161) (lf 9002920916466635718676) (lf 57727112241161) (lf 57727112241161)) (lf 942183) (lf 3522845) (lf 9150666003643397701648))) (node (node (node (lf 13624500363) (lf 81368088805396) (lf 13624500363) (lf 13624500363)) (node (lf 102816283967642) (lf 120960238452784) (lf 102816283967642) (lf 102816283967642)) (lf 16175194319) (lf 3260781)) (node (node (lf 86321931657363) (lf 1044909887320457224) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781650092566125297806) (lf 1098993765584617532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577650871) (lf 878304192388087836)) (node (node (lf 990879889489084564) (lf 8707908114877520871436) (lf 990879889489084564) (lf 990879889489084564)) (lf 50033349713947) (lf 2105583) (lf 1080983770423492698)) (node (node (lf 15906201741) (lf 8707628905994274553894) (lf 15906201741) (lf 15906201741)) (lf 1892455) (lf 3244337) (lf 8855256894083166552088))))))
set_option maxRecDepth 524288 in
private def p17975 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe0a5bac3d70aae2d86341865a92d32d5406045f98bf217a235ac66d0cb11ace2d986588d6306cc14e402f805e00c40cf46af8b62179a354c18f0cdd1a3605f84950b8f171c346430188fe0c02353c3fd176d1a8e2938b7a8d43164434dc3b507ad1a5630d8591076a19841eb4691890208522dac3a10b69061627381848d130b1c5c94687834e2dfa331c59507ad0d161fc83448caf097c5b04625803e25a2108c2930421180622386008c47008c5ba422d837a08b20f5c1bb03d507be0dd81ee83db06ec0f64251852209420e2c1b90389070e0dc81c2841b0a4c1064231837a08c22f1c6250bc51876312861c8c1f189430745d98c4a17622e3c6250b8d063e331818e8bbb198c2ee400b8c46002a310c6230c41170631185c08c13188c30445b18cae16c2322c6570c891a1634486868c7b1a2431e464b8d36192a341c6a90d4d193e354864e8c2f1aa430b466d8d6219b22d9c6b10b651936358864c8c8f1ac432346398d6218e230ac6b10c29182e358860a8ce31a1434846138d0a184a2ffc6950bfd11e635184788c231a8c30845fd8d4617f2333c6a10ccd169635085a48c831a8432045798d6615e2337c6b50af119b6357857888f31a0c23c43e38cda0f8a334c66907c5199e33383e28bd319c41f145e78cde0f8a0c7c5e7031d17962f2818e8bc717a40c745e18bc6063a2d9c5e1031d002e2d9800a8b6316c400545ad8b5a002a2d4c5a9001516962d2800a84f70a3c13d427d851e09f25cfc2a3173d2f2e0d68b888c5f111c3174b8385422e0a5bbc2a116ed2df61508b7c96a30f0c5a8430387a20c0a1c9c3cd07250b5615082d485a70a8416942fd87a20bf217dc3d105f50c061e88300865b0a8c196433585460cd2197c2a3065d0afe14f82be86d70f3c1b542bd853e0af215dc29f05750b5e15082d685b30a8416c433385460cca1cdc3cd07350e5e1e68396872b0f341ca4399879a0e62160c29f05812f260d98b8a978f03641178b8701f52f160978bc38cba175634d85d49783072c0e88419042d2efe01182aa977b2e9407d45d18cae174407c460d8d3618325ddc481094d2ee602588d0976f134c5dac2ab176717ec3494bb181b22e9a5d7c1b5053519262fa8692858300fc20f82c0815b02b4054801886630a8c1984311828e05ba0c2c595175e0c44326864f0d621aa432c864907ae06141af45df8c4a177a5d7c1510a560c441c14bab8a660a0223ec415087511ee23e847b07e114160d383af0b2a0f5c28288af8cba1a6634d8698913f069c1d783d6911b02440c0416b9756227c0b4816b1119227e4578165113d2eb620a8436975722a444a816711f925ae16e82e712d52ea64fb833d16792e9e01180f9174b174c155433189860cc257fc59b08d2159a4e7c9cf067a2bfa5d1c9ab067a2a22198c0eb06612e861f4801103a10176019805c8bf3188c2fc4b9f81ca0cca5cec01100b908be0de822e97370a8c0728330973314cc1414b9785460cc25cac46707e12e4e201802b0862015c5c8c6790b7f195c2df4b8f882a0732108c09704212e362998284969f06cc14a497b87ee10c2244c215090b122424283f092cb25945a782dd12f52d3e16d896492d30b241fb82aa92cb25a417189648cd7163c2aa462f837601c40f745fb8cae18ba2fac6570ba1174e31885c58c46174a275c41f169d083e2ce856a822706b42cb84710526025c13986590cbe1ac434485e10bf61abc2e28687041e084405f80c1092a125c0f48405005201a400d844507e607bc2fb85f50cae1a542d8866b0bda002c1f181c5022613ac0c78579028a148c142420f88e20a4c10f8097041d2e2e2ce829a9713165c1ec408f836e0a6a01dc091011e00ec01b8018970f03442e44b858a5a16642c445118a22146c2c4460180e207b2068c6a10c01033606881950199093e148824e846f16ec31441198032046411b8256970701dc16a4b818d6217ea5bfc3d902da176e32d852f8d52176a296c52f0a5a0fc25bec07705ad2c6e54182dd14e925ce58d82df05ba25ca58dcb1b05ce258a5bdc14907092de6238821d092d0bfe1e880b105fd2dde03b82d88cc3198c3304183814a06dc0654181830206440c14b75868e036407d4b73881a00b415a45bb8d4616ea5b8c3e30cf61a8433343458a960d1426a462b8c5619f634a867c96df153426a45af8b5e1a4426a4b6d89fe048412b4b6b893e12642c44b69867e036c07d4b67834e063c1eb85e10d6219622e7c6850b9d2d9608884e70262142c2ebc5d70cc61a725b1c48104312d86148810f09d20944285860b0d621a5a2b7c50f0a321622256c2a10add12a6254857f095915be22b807f05ad14e629c828085ff122c17f417787a2122c181403b82e605dc047819f01be00ea2b6c56d0af615ba01dc093003205cc0bb803a96bf00f400c463387a20bfa2d3c5a70c652d7631986a10ce517c635085f08c8716bc321467588060aca2d5c5ab0ce918162d7860496b7164c28345eb8d4217aa5acc60316af1a542fa4b558cbe2d4e34485c4823f046c08f80188233047408c801896a314c40aa8396969f00fc0e846a583660a6a2dbc6150d621a922dac4710b2e025c0d683d90cb2197c2db85b50c9a17143438385017e0b8424a4b4d8b0215fc14f82a106052d2e15082df05ce2bc25a4c57b02a60a0a01dc03b033d) (q (ReplayFast.packedGroup 6 0x6ac60d468d843e1a3208cc3ef0231134e1fa84d2875b16341d64c6387e6318a61ec1a7187930160d48c049963069c6584c1d835a3072656c3f719592ffe04f8bfe97cf05445f346578b2a195a27bc5a305390cae27b832a998b0a1c62146a1834e1a82300c1bb0c010c060538300998716745d74b51879a2d42660c069088a07b265fc38705b10e5e20784110b110c8e1e08322849f13a4127432386460e5a65ec013019205e4049439782aa0e5a65dc05104b630aa65cc3e9086932de20b82bc996700e40cf49f386820d1c4f949059966241265ac405038532ce16482c51619241648a82c312090f461e880a7033d32c61d283d68ddf1bbc1f84aed85ba2bb2241c48307e1307610f8097183a2f2a0b7c1a702dd31060d68c40985316546144caf896608ba604c595035630241af4cad85862efa060c221018131ae00e8c6a9957008c155862701a203641178c2f174d32a62f585b88c6f170431b45818b02065c14d4ca781ba12dc2f44225840e0892652c0dd0461328e0af83c68d17101401481df038518fe31f82ee806700cc03144958d161252650c4b10c922da2321c6430b59327e2ca83d7193b22bc28542ed82be0bb25b2c111035616445e283d68b5f09845b2435d805216921adc5af0c590bb629f83c8813b0d741ad82ed05d61aa204dc09b013a169264dc0f90c93192426a4c998b2e2f2c24bc68b092d325e059830c992312cc06c82ab0c4e18c431680d10b8a32422acc5910ab12fd629d815b050924fe5fa893e97b300fc5ec43ad875a133433188af0a0d32565c3823098c7079463146358a3e10ea18ec6350639324e298839288af115c16c414181722a4209cc1410272067a2f6c3c502aa0f2a27fc3c5079613d60aa839a86e70de427a83728567100c163802b056507de20182c70861048627f812082b307dc0ac827e844b070c11285ff0bd932463388c8f8462188c14384d4991b15042a38c8b8cda1a5c2854c8981ba12dc1904c87801208c2304c6710cfd17a611886090bd1321609582c9174d320e009809299030e6c1e44b6f867e12c45b744d38a06134a2ecc5d9026131fe02a8b91085d315613a8c5498fb100c2174c7b897a2e5a11bc237055531e600f82ab046e01522fcc4470bf218ba63bc3e508d531d61f5846a98e7175c0974c718aca138a637c4b30ce2134a636c38706592ec61a38bb08b8700ac02b408b8b86022a635c02b0256015a634c3e507fe2df417482b298cf031c187467585d219d2632c45700fe07e2631c491085d318633484308c6b190c31a45b582a214ac2da4c5f883e00fc0e94c5d801a024a62dc2f3095931661c38b7698af11342354c55800600140f78b590461314e07c864909a531461638403189f00ac15a4c4d86c6104c15f4c4b896e037418f4c498966134a180c3050601311e14785290cd90cae195836a8aaf14a42ab45b5843e16d25fec09f17f9311632183e286c3139c0888360983306b404c8c1907b52d860da829496bf067c0738b5e928716445b040a3835601344a140a18142028c00c4c43828e14a413d4c418b220e8c1ec4c3f87420b3458b4c33835a0f6a0c1c4ef022a0942052c1b7014a060c6198216987b0ed40b8435f8222139c1af4c3b836e0a5261cc26f0b420a722efc2870bbd15d632e865f0d321a142858575092530de1ed8c35985e183e3078664986715fc14d418383f6060a618c34b06d5309e12f8c26985f097c08784e904a10486090836a985b0a1c5ba4c2b835604c2614c4e70a0d309e0878c1e8307060c04780a50afe086401981b7052a09b40314b2592ca0b7c1738b2481cf03a4073819e984b0c8c1bb482587620ecc1d0882498470c0c1834c21801a018a60fc59517d306ac5f44c05809a3012609c11518252f7e2958bde983b2d5405f4b8d82a62e322f2c5e5017d306e08886b307b530562458c148423062413e41138422044a2eec5dd02dd30661778c178c7a197a5b0c3d716c215525bac59116e90e5615182a1072930560588218982713bc1274c11982204c231fc5e30c7d17762ee861a8bbf051c29485df02e130462ea85e0981f08840258968981b0a3c30a85b304f6042c605c22b04ad19a62d58668976f02c45db4bef8b6217da44fcb6107ad04ce0d380f10266227a356c0f102d9193e327865a83e31ab40f8829b032206545f74c098c8e19641ed4c078b46023a5c6c1f117192fb60a3828717d930160878130980706dc5c545e596a6179231dc64f0c75250e1ed8133978604ca49fc94305b624fa600c4f70b112ffe1668bfd88ee0bba5fdc1b317f3168c14d4bf78afe08625fac2e505be29da346c09708e21a325f9c1a50d422f861438be097e32d4c32f83d48d5b07c42bd857f050a066c35642118cbe1a145a986591702088404b847116f208440ef80c08227087c0894bef8d5a16141424bed8a5209f25f5c5a3095503fe07f801897d30f6c5e1813097cf14ac166838485e3027c1784be58a760e6a5f1c08d00312f860a383b5034e196c297808902e11ab60f882168bbf155c2ef86ac97bf05441c24bdd828601921ccc15507312f6e23782ee97b3107c15f46558a4e0e122ecc5d90ca92f5e0d383d897ab02945e64bd382e22f462ed83d88d1719843454bcf814a07c45e6c481042d2ede24582169727104c21d45c78182171c24b4b7f8a4e) (ReplayFast.packedGroup 6 0x142a6b5c50106f135a62d18296987306dc61c4d218b1e348266dc5a319b531e6133829484a30fdc1648c78842308441284497843e11c42cb849700b1359e6b389749a9b03746a64d6785ce2ce26b2c2e71669358e22682d89ac30fec1fb83fd168d10d61f6846a88630f9421a422f8a2a10ea0e2c405049a077421886730bd603440e28007045d357e0dd80690b492b1e06d833f064312c419049bd958e26f419d89b4958f0d1c19e8ac69abb168c2534d5b924a02c401f4d59876a069c4a14d578a2a2e4a6aac59f0b36138a6a9c15b0a760a0a6a8c2590531353e17d82fd0b0e32fe0ce836a97cb14c41cd453782b62f9229ac5350a6e0fc2196c36306920e1c65f83eb06590d3e1a78b9e82970784000406f8be201bc0f7814b0b49353625b822e8bc3167414b4055803601522d7c54d07f2118a06ac0d701aa03642f0445788ca0fc220fc1a9009616ba15ec07f08ad00fe01f841f0579352e1f2843a84a7074412985889a9307445b144bf898212fc2c440a98152085a6a3c41503a112ee28f8b92897312ec25c858889e711a425444f189e613c41f84d458b4209bc3584c338b3a016e137829680b3165c619400180b6000402c4d3b87fa188c25986488837106c2c44d2594fe0d0c4d14d1987ce10d268ac4710cd900e61f38038934f2a1c19e89a6886706540cd80911a32028207ec5850af6129a07bc4330a59001607e800501ed3376209843898ff00ac24883f303ca100c1638c7e96fb0a7c66e4b6f87f22dba0c2c39f030911de0bd8d14849f097c12742f188ee0bc21ccc5310731249620f8924865711445be411b82360caa5afc29f16bd17a60de85e8996f0a7c6994031806a00c220cc419196d126624c825499bb105c1f84bc5801e018a169c45105a50e4616d896280fb01f41c8815c967f2cfc19e89fa976b0ff40118347176a135a5d1cd3b1a4a2e8a530c419039912562cb849487a303346668cdd07a1124e2cb849307b1280e4678a6103be280a450c1a701e22f1244bc89705862282589c2c9058a2c4a6a1c42d08562032654c2071951350606d833d174d34fe00f86a69953077c654402d805a06e403886ae9a7b12c425988e0915b34f4456833b116534f61a3833d123934561a78d149a770d1c5d14d3989621352696cd2d11a5137e27084de9a6f04841bb4d3591a60b2454044df89be0de2699c37906e2045c1b54d019a02230a698c8f905922bda50bc02b0052285a697c023068e1a9a68dc4c31a3534b61628a6e9a5729bc1618a809a530cec4f5416f82920e940b744db8b0a161c26d4d2786d60dda692c33b13492576162895c892b12541ea46ad83461ab2691c0e509890ca619483ca99ab165466a8c2885eb114417a82d297a706b45e94695834e1a545f6496592ca0b945924c1797fe305c1ea4bd381122f4a606cc0d0cb11a6e2c6869a9a4311842ab45b78b6e2fb268fc44908d5340e0d68d029a3b1a0c2a94b5596aa0f62207c595081d346e0758332987b08cc61e828299b306b466c4ca58966329268cc10102f9345e1618c7c87870ed41e14ced88c233b268ac0e502110f461e88306836306c404880ca99bb064c66e450d8b0e0dac28682a3090533a6101828303f10b5e22882d6993b01d4039819e807300e415e4c3d8332095a61bc58d07620f5a2dbc5b70aad2f161d78bc48d6b1ad46584bd387662f4a5e8c3b517a230f2286c50d06d51a2e0d58d030cba1a642ca810f186e1a2c61344db89b61312207cd0309ce327212ac40f0871047612b8255023a073a2f0cce90bc1344e0c8829a9a2303b40b64d0f837a329a686c233050522be45785088bbb331414381470bb9342e20784348907121c241438187020bba667c58d099a141a578cccf15e113760a98b98864b16142c3832509ba1312345c68b19ad34260d58d0319fa19722b8c4291a0d143619283788a1314342b885089a0f139c2854cbb8b2232ea2aac4cd0aa9341668284a899770ec41e9463b97ce18ec5ff489f821e32ea1e1c89f0aad0e661e1839898e731cc2834d0588fe0c22681c59507b52fc65f880bc978b2f141ea4d018592290267fc39b06920f2a2acc1a30b1a0ed444f855899fb043c2ea86990262079466b4cfb8096309a345c68b19bd33e60158c510c6e015267bc89b059225c260fc503183d093e087824e8b5301542dd85a899eb1654679c1ab186d33c6087812e99db109c6764b9180562e4463e4cef89d2097c2854ced8b2e124c1ed4ae18aa215345704c25984a0de2588c15b02ae0cca491c923058a2c425aacb55017933ae3268be699d318341274cb7924a00fc2458cb694230d641bb48f186f20ddc1a4836a916f284447881d9116d28460f281d7142100c6018836a924b00fc0e743ad89d20eb2484c90905862492345c01d0d15339e4f989fa93cf279c24889e496e32dc423146a989d2043c3544ce58b2a338e0d583da99c3043c5f44cd98b2a336266fcbc507b533760ce80ca97232e4402a4cdb836e0a7235ac52b0d69336664e83da99af13a42854cd5915e0f6a669c4e91915124e32f86850925334628f843c92a70b744a94ccf85be255a666c1910336032a665cb2d05be260a654c01f05921a2e014868b19520152664c1b102f92df617a8b7c998f12cc06c8230995f0364657442f843e10ba650c33f194132161fb8c849837))) (q (q (ReplayFast.packedGroup 6 0x103a2f1c58b0b1e1ac438645c7835206cc38086f90e1202640258597081f103c1ec45a1835202c437e87390e8a06cc6a287430b1a1c4402585a117f21d022d0c09908de088421485c68927045424986fd0dca15961368b4e89df10a464c4493822a065c18ecd7b0dbd09ae5e4870a834b2f2437e411580c206841ce826b022a0c740f880b1053e0a8c0d2876b0eaa1d1404c828f028e0484134877d0f0e165c60d41a589260a1c29481a516ea1a8434a845b0cb607a42978203010205c2249c1f1034a02c43a48735013209a43898751181e1a82207c22112d10c7608a81f1034206941ce80b100220fa415082a304960a44087831d081e1d2404c86a10cb216cc0a281490e9e0e6c2bd8585053607446bc440f834a0e742c88be107ad0c760d2876b0eaa02640a3864f0cca2f2c67287871ade1e2208ac1a10162045404c8d7b0dd504560f881a1034a0e7408a8d7b0dee1b943738529050e051c1348267052e1bcc2be8c0d179504560f88115028e35ec3734115822a19946bd86a10ded0456148824b03e206941f7801107da0fa414f82a30c3a178c085811503a20c746bd86e70dde2fb41b581e90b0e085218ecd7b0ded0bae15082a30e8e14dc3ac426b8b3a178414d819504d62d8c1338ba084d7057c00a809300c2167414d8191198607c40d0839d01620a7c15082a3061602244b9895b10fa258c4b6894108b615942af8975073612c419d826b0ece088438a426b8112069404c82cd05d61dfc3a786f10b2e2d54249814718360c720d0c39d00220fa414f82a303421b140d384ef0db2168c0f886cd186a16845dd8423179a1b742f0825917f206545b181d1024209ac36a840f0db52f360f886cd0d2a07a45e68c2d832a2fe22d0c1a708b611a461686dc89df068436281a701621b441ce846f0b2e0f643308d490db6168414f82a303e21b341478c350cde13946ad829b0d96064c277836b0da935262cb839d03421b140d380b10da20f64330846f053e0a8c0f886cd051e30d463cc66f09d2139c620c6cb02421b5261ac2a10546148c294852b0dba1b5c2ce8d1307351b3e0c88298834302c4368839d032e1b2c1488d450db616542748bfb0db211bc0da86590cda06840f886cc836b16541e941a185420a8c291852b09ea1b5a0cbc1b318f101860cb86cf00c206840da829f054634da0d0c6cb03421b3c36d80611792094c36286d70b2a168c5fc8baf032a1b0c5b181bf186a32c20d0c6cb0d9e1b6c03085a30dba2fec5fc8baf0d8a06840ca86c30d362d8c32e81bf0c1a30ba367c26f00c21b3c00883e909ee2c360ca8d488d9f168c6ad42ad8db21b3c21386d100220a7c1868b0d120a0ab402f836d0da9018636780b100220fa414f830d00c210e44824197832e2f246204d958b2a165c3c24c4197f60554058829f05461a940f8858b0afa16846ca87150e3a1c8438d87130e3e02642378c410a4e0a3c0a881ad0cb2198433785b309ce042c1b587189b2b05541508435061636546cb877f187e1d9a6cbc22108c22a0a6cac2a10ed630fc3c14197802a024c0cb405b8b42016a6c8c6fd02421c12649c57b0535107e1d2878285b710a420f41979b2602c4150819704a611a41858d910112258c16d896e84a70a841518c92832f10d42d1848103e20fbc00883ed07d22fe46b48191032a065c1ca8b630a7a094a6c8c2a10e0230fc3834b998b3a344c5cc43a3876a0e8c3834b4992fa248405c8a8c8edb02240b841878742061a245c2870aad02c6245829f054202c41814717853e0a8423f8302822f0de414f82a307d2045c1b5857d0b0e040c0c0843b0402129a376c5831a6505560aa83948d670edc1d3878285fb1c0c17e81810e2e05543b781530e960a3c0cd8191028a364436981ad16922f243ba83a302062fe437687710eda1acc5e54d93854225926c8c2fd054225946038c0308690bf65fd8717033605543b7829f0542364417e8c3f0ec136463b887170336024436981530e9605543b7829f05420c2c2da8d9096930a7c15080970132364a38bc17f0dda06ac3b68d450c1e1c5c3b980ed04c2165466f476d853e0a8c08781110e7505de0588176835f2d24352417f835e040c0bf473b8e7604843b64d938ec236460bb872a9ab709ac14b460f836605fa14ec1ab0d36183c127426984ce35a210bcd5b042d06d60da85a304d20a726c7c5630abe16222dbc2870b6d1f0610e87c09b1b12fc1994d8b972612aa01ac0351af6018a5bac3b5034e2dd21c7c38f06ad1126224844b0b1130ae087825f185536263f5821f0f1912160c9819d17ee0a6a227c48507e2113c10b4d858af6131216bcc1505ae36126c3c1950afe085a6c2c4ad0429360e25e83329b0320bc10f87b89aff0ba42564d659aca25c26bec387079135ee1368b609af3065410c4d77896608c26bac16101ae03ea643c275190e07ba182c0a708fe0c1431941c5896607125d2cba500090c7618e8c509ae711541c682d89ae30bcc01f4c53857a2edc16a407980f20bdc16a4b8f83a22e3c01b821698030e1c199468d868e2c0a329c1a501121a320b8c147050e05c231ec3cf18010bbe1f3843a830f0b34295815117ce0e1432981870c7a0bba526c4b101b6314a511ca23149a09d452e464f8522043c2f1445f8996117c2a9438587b2193c1c24d6f84de35a26b6c1db03be) (ReplayFast.packedGroup 6 0x6ac053870b020e0d5c1ce83d70cba1754508877b02421d0c3ae889f0e3d029e05385d50cba3392053c0a5013a0a7c1518d37014e096412f8b4f0df9029e0d58591066e0a7c151814f06ae0e741eb865d0cb21a64053864d185604c437e86bb021606240c68111021a0f0439e873f06d6149c32a8b7f09ca19b416781510a0e142c200831f099631120a7c0ed020e04bc08786fc814f06ac2c882a30c1a053c0a880a7021e13a41278cef185e04bc28381bd01b20fd40ef8405005203b400e8b6906ae17241ce85eb01a2199c1eb8cb506aa19642398c46814f16440a781510c960cdc15186fd020e0d5c1ce83c10e7e029c06d801d01f617242e786410c5a0c7c1b08cad1a0d054625a84c90a0d029e0d5859107ae1964326829f05420a8c0978b650216062439e865506d60b3439b85870e72013418180a70d95053e30681ab053e0a8c0a7812f021e1bf408389d1058a1cda0a7c1ab0b220cdc15180ed003a0d5c1ce83d70cb219940e180d701f6172406881d102aa05440a783550d761694024873686ab13a41278d770a0d074615082a30a6e0f0437f86b70dfa05341ae8c2e838719341ce801d066e0a841518b7f02aa14dc1e086ff09de1bf4623850b049e193c617820b0802036401281df038603ec2fa85ee82ab1cfc67782c90eb1029637b81ab0f121654052839d07ae197434c85d5053e0a8c1bb81210e8a1d7c61580bf859233ba052c6f7014a1e240d5809d053e0a8c1ab80ed020e1c340aa865d0baa04bc12f8d370e89029614f82a30222043c0e8409d813a1e2437b84c7017e1a7405282610e4105562ca81ab07660f5a05fc66119c902962ca829f0546141c614809f89d2074204ec061013a05541a882a1054615641c980a505460a841c98591098e0d5405f857d0b46027c37a86f10dbe1b8c379852719620a1c14984710cb219b427384e90b421b9204fc5a305460a841c9859103560f5c32c865b0d06162c1438161013e1e043c2852708c2154a04fc1ab07ae197434c85a30afa027c61485090a0e13a42d08741084e1cda2d0c29f054604841338c3d0e99049e14f82a30e460484396409f8afa096412f8127013e1c9461e8722813f15f41498b67012a027c5a68749187a1ce22c5c70b0df61c1c38484ef0526149c68a40bf898e0d5415182a10726164405f81ab07ae197434c858b0e1613bc28382610df1162e15182a10726131c1aa80bf0b2205840478b9d0b161684363870f012e0a4c5b345a1973a162c0d583d70cba17542d087330d92098402581308b430a4c0d583d70cba1a642638b9d0b162d9c04a8097013e1b6c36882610a121c5c21486d88b1703b400a8125012605aa05fc5910de21b7c3718cb1034e059432f8b53011e1b84361821b012e02fa2acc57b048a0a5a277c29f0546139c2748d90872b09fc14081910af60a621aac2a105460e54291852707261e0438386f115da15620aac09d098e0d441d8815501da164444684ef0de21b0c29381ad07ae196c341855306aa183a277c0ed0c1e16440d583d70cb61a0c0aa815309de06ac1aac461032205541aa8bf90efd0d560a2859107ae196432682dd0ca902761a8809d020e0d541d889c88a8b1ddc090873e8747347432d4355847e060415082a3076227ac4ec89b703f612dc20f8996813b0d5404e43959ab2250c0d586de813b164414f82a1054615144e189c110fe271c4e483b507461b7c1ca8393035605140cc819b0b06148c2c2836b06061c1404e87008a8b1644263829f05420a8c2c580a513d627644e985a104e6171c36f87070356149c1eb86590cb61a0c2a285528b8f0a7c4e982a113b20a8c4f58591098e069c1eb865d0cb2196c34c86830a8a154c2b985270f02141c38d82610de11516440854508860fec11f89b7037a329c203840b0cd916860528591098e168437386ff0e9e06ac0a48cb10cb614bc341816d05ce13ba2d0c0a5002a0fb403081f9132e09d411f89b68b17164414f82a1054614dc1ca8393032206642c1857b06d6168414386df0e16162c38245a18b221d4c373874d0b17139c08881ab1aa231ca27bc0a7060513be2a985290a4e1d3a249c0891839121616686a2883f0374207c27504622d6431743d982a609fa1bfc1ad17e10c762c88bd085b701843934219873a0ec41d0878904a61e020e8c74502421df20d2c29105261c8a0d0c3a10c75045665f830281830a841518be4814b0e8c20f870c80c302940308115034a092c0d0801107d20b6c0608bfb0e1a16440e886f916c608640ca86df04da13da10cc04b04b63382060c24b05b606841ce80b1063a0304380870d0e12163c20786f8818306841ce8d45021e06a4148824b016200441f4829f05420a8c3528d950afa15ec2bf81d109ea121410c836b012a0f6432c865f0c7216cc5a980c10e3a33ec3c240c181821c5438c871b0e3e2f6c1bf8c08818306a402580c0863b06841ce80b1063a35142b286eb0de61bd423786e1044213ba16dccc309262f2416d86de8927167400883e9161a0a6a16dc1a1073a02c42ce85c70535069608a806103420e7424982db0b3a0694058826704d2171c14c42db853e0a8c2d0812104ce09a416d87090e3a1de46a286b1009604443c2858b04c22fa216dc0b10bc6187438087630e2a351416d87688c3b178c2078b4f0df1103e04c81a90096)) (q (ReplayFast.packedGroup 6 0x17c14f82a105461bb427a416d85420a8c291852b09ea1e0a0aac16d050e01ac2c68147034e0f0c5e8845b010205520b6c0a302be017c0b68187051e01ac00a829f05420a8c3ba809f0f06165409881850d6a19643be846d0c9a2f9c3b58d4f02920c0c0438093032a0554251829a830f0ef41dc877482db028c02f829f054604320aac05f0146057c1e58d928147028c06081911715054615082a3163e0cf44ec412780d6017c14f82a3024d053e6018092829b00541f680610299028e0518061002a09cc1f6814d83f20054601846917f206cc0498202824f139c274873a8147300c043c06b00be0a7c15082a3029a028c04387710efe06143bc830f1a9d021e0a680a30162053c29580b11b2a0a3c035829f05420e841e98661010e19bc236830f05f5021e27384e9024e16d4043414f80be1dbc39786d70756087c23881ad183a0b9c24a414d9b2a017c030814d08de061c3b7872f0dae0eac10f81ad18320b7424a414d8efe06843984115853e0a8c27384e90a89028e6ca828f00d6017c3b087670eca06141cf852b01460f4c27486610cde11c40308728822705242c38d32821b1bb406ac2a105460e6c2f68392817f2d740fb40a7835a044a04ec33b13d1025e59d833b168901ae3ae805f054a1dca02fc05f013a1b6c04b876900c21ccc0a786f5035201ac08687810432305a04bc0971b2a30b438b409780be053c37a809d0db606a41ed805f013a1b6c035865f16a6025c044826a812f017c04e86db00c21ccc04b814f0dea06a405e804d0eb90276601806a80bf053c0a8806b021a0a7c15082a306ee048402f8155014e339432c86390c9a05b406a80b3060a02740c68ce50cba1a642ca80be81ab339432e86990c1a19940d5859b053e0a8c09085950a7e0cdc0c5810f04be33cc0b781b900520074184824f19de097c14f82a302420f3c058871708fe04540d280950b121394327850701aa12cc1fa84d50d1e03442d2814d06a9062e39b804d0d9505b60358151053e0a8c1bb812100be0554053816d0612062c5fc416d821a309c39f8ce50cb2193431c82a1060a05b20c6c73f02db1ce41d08bff17ce049c5e78734814f01ac086829f05460ddc090805f02da1b0c05386e50dd21b84216825d19b105b6378859505420c1437583a107a6196431c864d17fe2f9c3718bcf0dcd05561f4843b00d613cc02f409d8dd20274672405f853e0a8c1bb812102a201ac08682a1197205b46a7805f01661654086815519ca0f4c1d086f082ab1654086829f05420a8c32e86590baa0274482804302aa1bc437280a70de61bac148842708de2cbc58c837d0cd9055608682a118561cfc3a081550e71027632c86390cba1a642ca86e90e6e1d5c087825f09d233cc6778c2702de35b400e868b19f20bc202fc59500220a7c02f818d055a241432c81ad0dd21d6c3ac809d0e6e1d5c31c810f09d211bc04c85b3070219b208ac29f05420a8c2c18585022906366728d030d85062e14f82a103260654286830282df06ac66f416d80d6300c187415599ca196431c8c3f059a2f6c1a88b190316307c58e41519422053e661806a82930a7c15084f682631654658412d9786198a086c3bf04a5042e234856a813f0a7c15184e7013d029e1f783ed07d20a7c15184e709d21bbc09086e4814b06ac61b406b9af601aa04ec29305b501ae15082a3013a0294053815f021a042c29b83c906ae03b4035812d0f01042e08680a5014e02741da8591034e0f5c32d852f0cba1834030813101da02d43a987250292042c6b486cd09261d42098c3b50b22069c1eb865b0d0614bc32e86990c1a0fbc00b829f054604c43a98149049208e4090874d0e2635a413085710ea10526030872504ce1cd438981c1185d04c614381710916116c5a5412d876a16440d383d70cba175414f82a3025a04bc5b2810f0a8904b6130871a816b0a1c18840a3853e0a8c39c81210ec5021e14f82a3188101ae0a483b50b22069c1eb865b0a5e19940b78061050e01ac36087330ea6042c36d80970226193c3c282690e8501ae1da8591034e0f5c32d852f02de0a1c03085270cba1754098806b010e043c12f812e810f069c1eb86bb0e461cd408987411ad20964051873680d716441da8149034e0f5c32d852f00c205bc293813102da021c32c864d0d4601ac14383830d06197432585d5053e0a8c125812104d2053c088836106320c6c0968045017202d45b382930aee1ae43988c99092a16c422f84030886179a0a7c6bf0e9a1de40898126826316441eb865d0baa04c408586d91ad209a412c8cf10d9504c62c883d70cc20a7c151810b0d920a4c2388c78821706dc2c883d70cba175414f82a3011e15f414a825904ce04bc5b2810b021e0dac39e410d814a029c04e86f5076a16440d383d70cb614bc0af82a105460434361876d01121b9c29b86f1079205246888356821b069c14f810d0dd602c418086e30dd21bcc2388cec821b0ed42c881a707ae196c341852f0cb2193431c861505420a8c24286f10a6e1b9c143817117da122c69081e905c21bcc5fe8bd50dc5029e0528591013a0a8c05386df020e0d5c1ce83c10de2149c08686eb07a6196431c8bff00c21b8a086c0b10dc60a4c37a829f05420a8c1bb812107a61b9432c84e90cda11b4181819d06d615f435240a7814a164404e829f0546) (ReplayFast.packedGroup 6 0x4d623f825481ff04d409d82d301fe024c0b9802e813308cc04c40ff85a603fc049429f87760a7a18cc4b103fd0c5e01581e7058e04ac00e805686230ff45df4305868e188c2e980168603005c31485ab12f60f7c35342178832085c49242fd85fa0ce41a089f085fb34a44fb42fb8b2a33bc2eb8c2a807b160401e41a58b020692178c58108910bae2c08d8c85c316046c742db8b0215ba09cc58102710b4e2c08c9c859f160425f42cd8b0212e2156c581072d0aa62c08b5e81cf1604073402f8b0200ba01dc58100750a9e2c08510829f16040a742a38b022daa150c5810b11067e2c0819e853f16342aa41a1908620ac41d81a11089044608885d885330f9c21c428f87fa2ec2141c3fd174d09ae1fe82c5176109a612f825d0b85094e0118ba48483147c1bb40bd871a0e3a04cc267013230f412b857b017908e625983f90a9a111426a868f0be2034464340bf98a2079c05f4219825629320ffc0db067a0c7a0efc3b3092500f601e8cb283a7165c5eb41d182b614ec68640af8b3a13842b44019815e0062020c4150826010400c41c38a62159a0dcc5870afe14820d9c4150871069620b841a80230044227419d802214d20c6c011086503de00880f68317004427841878022115a0c2c0110905028600880a081ff004407f417f80222f8a0b6c01108f50556008848882a300445ca403b802200ea0a7c01117090536008852c823f004408f4019802200620a4c01107e102a62568c5305a602a20a2c4c107120cd2098c0d9096617a2093c585095504560d381148243069c18e41138b2a044a056c0110159046614886a8822f096c67e41158b220f0a089c25f1a1104361638cf8821706ec2fc40d589f20462065c1a30d3503060888c10817b064c14c40b194a609d451240a784fe064464982808133160c2be86cf0505025e1b18bd8810f05ec035c077012501862cf851f0955017e69e88e9096e2472016c2c5058623fa008c05b0021005e1fe82aa802b0b2451b401180c20eac008806100be0fbc00a84e3022e00b200ac017002a0262016c2a105462c7c19d8b26802b00440308113048e0542008c061075600b404382a3054214dc5a88531079a005c03080110dfe2bfc26384690b3601ac00a83ed012e07e42408bbb0b12108c2728504812f005c2348015029e080a043c2a3005a017c14f810c805b005c016871703360a7c180809700c2017c1f780151986138c1e2808702fe024a043c08706760b7c4be4099813214cc57f4099829a005a016c05f01321d94053806b0b2a0184058876b099a149c01640b180221d2400b859b0a66042a04cc097059a02c4661806b022a16541e9865d0d32005c030805f07de0a8c2718783099a333c59e825919b60262058c05f014f0f1c051cbc907890266035859507a6197c5a986d7013206b4008874f002e018402f83ef002a0a8405187070126022459280bd08d2010c19d84e31691028e0a9817e812f017c1bc4017802e0184152875a810f0a841518b1f05be25da00bc06100220a84151808701aa025c00b8253127e1d3c1d380a70162269c53b8a8703fe090418b8a69144e107c52b409781aa021c030801100d6017c1f784e3086a025c3aa4017873a035404380610546044c5d180a301da01ac2c9801100be005c1518b5101821bfc08481450322066c343808101121b3409f80ca822715840518d1301810356043811301aa0a8c15085370145044e06a82a3054214dc02f83c481ab0a8c150853700c2017c1f780d509c61acc05840d5854224fc03082a301aa0eac05389a703fe09045d540d5875602c61518a8d06762a1a053c2a115160b7453b40a39792017c1e34097899a11845484087810e0a8c272805f196d021e035859300c2021c04b83ab07a60dec32e8699014609642f040a3802201ac2c9850b084e0baa04bc08700d6164c03083ab07a6197434c806b00be0a7c151859d17920f1c2f08cc3053609641ba81930a0e0dac26385830ad1021e035859300c2017c1f7801505420a8c2718435010e14dc35983c512ca0f4c32e8699012e12442858259013f2d3c61d8092812f0a8c04b408787de017c271806b0b26018400882a10eaa0ec42668461165a2d1401683c50a460352030c05f00221d2c0308775010e1dc40358593013e1c0c15182a10a6e1dbc35e829f0262196431c80a30e562ffc053876102261b4a051c05f00221d2c0308775010e1dc40358593013e0a8c1508537078e1dbc0588761187e300c185409f813e2e34395409f82be0bf41ce83d30d7a029c60186d2810f017c030877500221d2c2998aff048a35a2030c05f00221d2c035858d0a7e0a8c15085370ede0ea42938127053e0f1403081310cb21934242876101621cac149866d08da11c41818c2d0ee1018602f82fc8023028c02f815500220a7c15182fd021a0f12016c3b105ba0e8c65d4011810e0fbc02f80a309c609cc0358017002200541f683e9053e0a8415184cd076e027c11c806103f2074c016805f0146045e1e283cb01aa15ec35240dd92d6332a016cb27167a2c3c5668a45144212dc06e82a705521034223802c813f0a7c151812100be0dc2043c0a302aa1c340b6806b013e017c3ba828f0b2a061c3c1839f030a1df40da86590cda11b40c5876b02920f1408b808683170e7c0da8ceb0cb1061e05181550e1a)))) (q (q (q (ReplayFast.packedGroup 6 0x13220ecc8150f4a012c3f3417783560b4a01bc4eb02ee00da0d8ca850a9e29fa008c0110287050c01741a194e60b1446b4011840206dc008419b88da20c442c821f0f750046668801081432bac16289028023004418780a11792080462b8cf705be1362050c1b100220c3c69889051a6a07f40cd892500b635ec13382010476029c0d08c57014106c602d81b0839b279416488aa8363004418789051af60de41bb84df06c60da40d8824306ad06c6233823b05c1068622b844f034a0134613846e83372edc1868039120906663cd821d0f1d05f648c81d7143d0046668801082a3030c611403384421392008c011040206da008c26d048a09bc121803318ea31dc1878267040207f411d846b18ae347c053844b06ee0de40a880e3064618cc00881a1039a02820a8c37918ae11ac18781510afa06641ab817d090906661bc837708d6112c62b8c7518ee0c3c22d81b1069206640cd836b0022085c05081f482a3112c14d82f1032206c41d8403388ce167414d81930066145c1bb83790992054461840338b3a0a6c0ca819308ce0c3c02d826706ee0de42648243040207f411d803303b223c41b041d988ce0d8c17083568067119c1bb84c909d62f041b588f1001a30946b18032814310e421981d9014111be237883489cb207c10d8818842b1654283421383be20ba044c81b01121ee20aacbb7057a05da01fc363066100e65db803f02aa00e4109417d984a2092071c19b032a05f2056c21502aa084c2c38585015a038c691427f97ea056416c4037924a072c53080370605010613f8199008102ae238866e803302ac00c44db966e0b2448c41a5834a1e821f6c2b707d90b8617084db16f907d63d88847102e21240fa882a89c32084437828710d1136658c82c912150d862b4858506c1135e1678b9a89a32fd468d828104fe130458844cd8d1a2722265c42916f101f6074807c834b1eec14387ae82a313642ad81a502a113262c18587076d131616f82e7165112fe59f8347067627b225ccb1312110e9e41d884b0d2a205a1d0c3a70741110e2228443146512d623f80fd094e166c0d8414d829a159a1c9c39303c2075445c404182b209fc0cd8040895b2b84571854f15bd0f166a983c4895729b4535854b14d10e4e50281db11a10b5e1c98b7680ff01fc16b44938aa21eea245c81b04be204a169c1ad034e1e2a080c2d3012500ee080803a864f0fec19382aa8907057c129447b980e0c2220dc2ad029110563f8883304be21221eec415171d0e461748c9680a7007c02941c9900e10a440440c589ae0f74268408f86a20f2a032c19f01ce0722019c41b05ca0e42017c0651872019461d806500660244062808f005e00cc0fd823b014d023e2be808e88ab008c5de43b984b621ba17ec2fd07710e6e1cd839f85ce0e7a229c39305b111462288455054e10c2227cd890fe50e4e2288392830b114422a838e819f0e1c19740a189262c6203dc461022900ce0328c3b006a2f146108065089e033c122823b0066028410182d712e6259423d82030476122c18385870b0a300c229818500f60ca4262447b982a0c1a067c035178a019422780a10906300c23d80ce892b339c4f98343168512260b2844885af0b5c244449385be25c20d7cd53173206bc1e4448595ea25bc4f18b33090a2aea21cc93905be286a0fac5930ca507261c5833282a707d40e4413b87ca10e203dc2030276054c03d448b860e0c0c244c2bd1aa63192242c1650609120e6018d1e88f7315c611445788be115a237c21f104d11b6236821d04421f22236c7e10436219a22fc45f043a08843e3445f90ca086c3ef44579b02215a0e4c1c90291113e603806484330cfc10c430580460c12224c3471a7510d62c9857480df06ec037443394ea0b7c4a0442d83262fe2210c2070f55107e2d286270555106e58b82df12dd10663048462882f25041738a82864f18ac231415d961e0b1449040638822104c1bc8377023e0dac193804080632b5c52e81e511d500be6108bc500c60ddc0178031184a05721f8c8b7140508d611a827e864b0c940b6419d833a13120fcc1f911320b7445141f985ce0b7c487407b80f607e20d8ccff079106360c681b0876f0edc1504115850e045207bc0f70a2a0f421f7caf905ce25520a7c14f08750fb627d84208433007410c43e9805600a450943e785ce254a1edc00d03950f5e48082c916090f4e0e183ca87a3166c2b343cf84c2097c3d64397872e095a1e6c7a1009a205a1d5c2cd07550ca619483c88787164c28541b7836e0f4215fc8e7058a2ab2093c57b024d00f601e82be87830324061819e8777225c164895c85fb0d0c17e43b985fa0d1c5d443b78c7a13ec0a443b186e60d5c1b2837687570b3c1ab40bf8a0602fa1d4c9f9059222c21d3c33d068e25e21d1c0e7172d0e8649b833b12610e7e16f89dc873724d416e892e872f13f427c814887271154150438f8a26147415043838c9203ea1c0c92305920b0c48340158702005445f438185860b14464431f826e04f40cf402d805a0c7a1bec295052e06545fb41c58a060fd40e24361884205321aecccd19910d560a38120867305e40ba819e85830d8c1604335858e2e4218fcae7059223d218ecae5058a23e20a7c18b029d033e0db80ce8637152c2a88a6c8467168c5d741738b460ab209dc23b19d1) (ReplayFast.packedGroup 6 0xfec040888b068e1534650844916422acc1a480eb09860ccc198819107320d8c04a87dd10162c2c0d483d506fe0b1432c812508aa035c2d9406596320b8c59180ad13b6032406180650122023a032c337068e0cf45958b21097a0474032408f9632031c48682e3164602b44ed80df058a061c58582f91646116c07083491642023c5958c0307920dec56386410d1e2dbc57740e1811e0f2c1e383790b32070a047c351011e15842ae83730541037e4ed80b31632031c4868a7907f6008c15586310b82038456e862d0ce2037a070c12b0295037e063845b048a05445958aef0a02153406240ad82f602b408480e101be320a056c17b015906460bc83670671055e1fb8d16829f055c11a413d8a7209fa097c485025d04363eb88630436211a073cc59070e0fac03c8333197a039a034c9e900d227f40c882e705ba0b8c49b89df13ee0cac03b8c671ae622cc0d989d7021a27ec16d843c821b01a44fe81911356007c2488c7f0722062a034c191002204f4034819105be0b944ef89f718ae11342af8563055a053a034c34d116626ac4df81e1003e27ec164820103fa24dc4ce80b9037601a465489e9130e0b7c17289df13ee35c44eb802b021a1264128835901a60c5419b80cf13e106460c889fd03320b9c49b4199832227f40cc82dd13bd06660c889fd033212a40fd899d088a06ec03b89fb07e60d3445989ab03ca123400f82c905c627dc0d989d71a2e062c20186730cf20ba433385a70bf60b5462882ab070e0c4c4f841b385e6061a0ccc077180e27a404984a50d4906464d58191069a22cc0eb81e503c2261c4fd82d9137d064609e8191069a22cc4d580b903fa261c4d58c07133a1a442104191869a22cc4d580b9180e1ec40fe8217058a275a0c5c3f703ca0acc5ae8d16827b080449b411d897a0d9a081c4ab06361322043c1fb048608f4043811d052a0f940c98396810f08f41218103005e091c18481fb040202045a7805b0bc2029c1708295052e06442bd857f010e04f40c581990366098412e87e50ffe1e440e587f8836706cc3fe879d101a1fa40e5c3b5183906ce12d87cf09c22ee20ccc2d3076a06cc0cc88570f72307441741b38fd61fcc60e878c8333097c1e78827183a20d20c5c18b0fee20e412f885a8317062c1dc880e8317098412e8800827b29745328a631446153440188410faa21ac67d8874810f02040cd818b027a021c23b8c808317115c0c581b304c2066412e82210ffd06ce169828706d1062e017818b00620f741c9418b85a60d541b4416d953e152c54d415388de1eb208ec29705c208f42be811c8207040c056410986a60422001c6730cf217c42df81ef0006015a09ec4ad15b62b542a58ad8826f0d241bc41019a1612f40b640ff87fa1352045c069004203640b28d5f011500c601881e303c223fa06ac49f05460ab40c5843a815b121409e8137020101ae1a3831080bb35a421e405580560b1402a403b83e603540a9400d872a2b4c00682e7129d003600682f7187500361ca8ad305ee2a4c0fd8a5b14622a8412480ed001a283c05681d5040e35a45a78d7b0bc2029c0cd8369102205dc2a885dc801b0e5456981fb05ee092401d805d11d201ac1028093001a073c0e5841d04ae064c14a405d81fe0172035c24900762a4c52d8a3103c201ac55b86010be617f4111848d092206cc5684395872a08044a74395869a296c17b8a93154207f447480b903c230ec5a785e1072a069217bc2f708960bdc0aa8ac085ef0bdc4a782e715a50e8e1c382bc85ef050c47482f715a207ec1d184bb155d0e8e5188a5b058a147c23e843d141e1a440eb8383840e20aa17bca5b15a612440a188e903ca090c12c82e305ba2b045668ab7065601dc6b98383012605e41c78bf900ee024c3db830b10ae02ec17b8cd50672047c429438398720542166c51506a20b34271436b929a112449a42eb88a6004c175435d915e3392166c5610aba0b3420d4323882234ca184c2431ad104fe09f802e860f0b744d840df81be0f0216cc51f08f90ae625980d9070504be01780cc825b06ac096812e856f11140f7429b9aba301c68241f5866e35aa0dbc51b033b129421e418788f60c1a0aac155094200420bfc46900210556122826d04860044251849b08ca05fc133826f17f213ac1bc8377032a0c2418183b7017a05541ed82d882ff090c00884650936128c234826f17f60de41848377047607d4191819d030d05460a8809106b9054660381b7180e0324046829b060e15f42bd857f047607ec14083a3023e0f040a882f3056e0ae422c814902fe03a426c4151980e05441b544df91ae0b2454744dd92060b2458344d98afa36121d1c48506ed0d9e1b383a28637153c18d8a9089932a2c2a68a8c893300ac2d4448b91220b9c47343d387a60f1a243c34113c50f1626e83c4861b0c3440d448584da30ea233c3470471112e6038010887323641628a948867249c1628b1487db109c28443e7980e10f211bc1f506d5014e029801f046d054603e815087632cdc5208b35157a08e457b43ab87ce2bc21adc3fd06b50da641e8829043e1eba1b0c177193d0d5e49382e312410ca647382e311c506761d583c9065206721a6cd7b005d0c8e24383ec829f12640a7430d874a2152170c2971b0e0a5201fc34d007d0b4e24587e2816302c453341f58afa)) (q (ReplayFast.packedGroup 6 0xb2446f410b90ee124452940138692033c009832c81370c1414781a301a2331c0a38caf096603640de83470046026c13e84450cce042403c840102310426012806d0b49026e2748291021e03640de80230c32186c30b860d0d32063c2bc8cab19de026c200848f0882082c23c40fd828e155c2ef85b70d56357c012818e81eb0d641b18c51155903a60688cc681bf09d403882b680c30d1c03040cd953e05944a640638a3e09b45fc819500c502f61368378813b027405e821d02261ef205ec1130f99027610d822101bd01e6327869f19dd01a60b2802101b212cc13a8c9501f501861fe80d90966323a021c903060a2362008c01108960552008c201025e07f4021801b04760914008815f17ba237c48c88f9118609d43118b87198d004611d8043040207f4008801b00c216142408281028604bc46f88d311f2226c461827502ca1e9440e821b10290186008806100860804232826d069a168c5fc8beb01aa226c6c581930b060b944788912808707f4021823b002205fc2328c0702aa01a428f84bb05de10ec20880d5008214f41368bf9184a064c6934041829e0102034c23b04de09b45f58377064a0de202ac35b002d006e00d805503fa0274121823b04e200bc0088c0702aa02f202ac245048601a403c823b137612cc00d8271005e22c404e89f9139a14041d480c71a7e27d419b833b0a2614744f780cd00aa27740c28c5880ab27e44e689bb03f60152066c9f9116226a40f28935017203341cf838705ea0baa063c3f501d1006e00d8243028601e406388b1013a27e44e6823b137609141d481fb1352266c0f2827500aa277409e883a80ab266c13a806907ea12cc0858403080a275410b898480370914121806900f2027406389f907ea050c4588935003626a40f280b9019a05441d4839f036627540158055066a16e424685a70cea0c2a066c4a9019a279c3db40e98a9e0d0407540c78896050c04e82430476055400881fd017b27940938281132627140e689a3136622ac13a80a383ca20ea04ec079048602740a188b109762754162851f087a11f44c28c071352075c3d880b9126a07ec4cd86910705027625d851f0476004421d82ef1a9605fc0fe826d014e05cc5fc83770a7a064c612823680f30b9c121823b00f224ac051824500d203d42a680bd1252111411c8275013a0b8c19b83a10c3e24cc1458387194502f6121823b00f224ac05e80a3048a01a407a854d057a031c1d08341070e24ca063c37b00d20fe426a868f0c823224498838705c624ca05ec079048a090c034823b09660b9c49540a380f2090c22d839a80f301e4122824300d203d411d81fb060e028c22282750a9a027430f828881470b744c8409d8be203442598c8680f30914121806901ea07ec0638079013a121c07e409d817a02741c383c7070e028a04ec1fb00f2031c122824300d203d44c98239013a278203cc245048601a406384b3037a07ec05e82cb01ea15341fc825902120e7403c823909aa1a3c068864101ce26546528d4d1912312c1bd8bdf17062ddc32882f3087e18344c78667081a060a03cc243048a03d405e81fb018e0424034833b00f2039c4ca4079848a090c034833b00ee03d405e81fb018e04246b9832b096606f4222811d18b20e1c1f5807918da0ccc08f8cbd01d2067a08ec245048601a407a854d07f226940d9838f13a2047425f840309222dc208ec3230c690426034854d08b615b407e82fd09a20d044cb8275054a21ca07ec23901f9031e121823b018e0b8c4db40c78486091411d80bd1366031c4cf832b03f6262c22281bb00ee35cc08480e71369042611d8243048a01a407a854d07f212c469c811d0d1e1234248866713720ffc22882a71a320522063c069137a0d0407389b6817b0cdc07a8245048601a40fd80c7029608e40848999091a114405e89928297090c11d824500d203d419b81fb018e15344c589b9088a052c2d7867b0cfe169c33880c50a02090c11d84bb028626bc21d88a7058a00ac634414b891a11444d980bd96ee0cac05e82a70879031e11d81fb066e03d4122824300d2052c063899e829708ec0fd8337048a090c03480f5092204244c584450b5e1a042fd81430c4a229a084c3370a9a0fe4259823909aa0474347843f0c822ddc1bd8c89132a0e1c07ec2e3132d03d6122824300d208ec07a814305ba270c07e8109139504761fc841909a9042645489ad096606f4084844503f62632084c9c507f226840f2849103662704201866902ad03f607a824305ba270c17189c9138a01dc6b9832b054e10ec0db82ac81eb090c173892c81d713545d9862481c3062432d852f0d59037e416885d19ca197434c859519ea13a46b68c26818f08e44c440ad81b212cc64d406585ba0192047c0d90966103a032c45b00ca13144b3406580ca2c641718b23011e057c242812303f628f40638b2b06a207ec51e8445015a276c01183fb08b6061c187848d08fe037c590833d01b603d42e6867d08c614fc07e84fe81bf0d4425e8d55094d031e577815f015a276c01183fb068e153411c8ca115662c840c380eb09860d2400c8190811f0b8c5918b1900ca1214063406596320b8c5918065011e031e22d809300ea061c25a830e812b091411d8b2b08ce2aca047c08f165609145a7408f85c62c8c58c8aef02be019405689db0046) (ReplayFast.packedGroup 6 0x90c17382dd11f2225447b832b00ee35cc00588fb071e00340a88092801b240c1a384b3037a057c0bc81750086188c2e486410cce312c1ff8359055e00f447a400b8286002404782e3023a23f2004c08f0036001c06c8143002208ec122824304b202f40048357119a008c222800b05ba24441738919114a003407d85c90be20344643811d00bd0036173800d1149002e004800b05ba2442005c165114a0d5c0af800b001b0cdc00688ac80170d5c005807d870e0d241e3400b919a09d443d80d900be247411886070c8a002c625400989660fe42a68023068e0b8c03684490472002405680ff02be058c463888f0d1e03443208cc705ba09cc13c88c1118601dc0498c070186032403e88c51912312c0888b7a80fb01dc03e8c59055204ec00a40bd811e006c00381430022091412180bd06ae153422481fb02d502f60478143048a02f40fd82e7114902f6047800702860044122824309660fe42a680bd0d1e135445683a303f607e205ec08f0286006c32081fb05ce0b7444c82bd07460dec563889c811f001c0a18011003609144938901011e232c05e84490c46153c2e4891f0c8207ec0fc82bd07460dec563891a811f09140088143124e006c1a383fd000e2404121827500d2331c451860701a217d434786231892057c280808f121e01dc0498151122d02f60b281fb114501b6011834700a9014e1c383c6801b0b7448c80e71221002e06c82310c062d5c30385f5088a315415b80f901f635d403681a30181002601081650571001e0a1823b0012091400888d90016001c00d848b06520b7446f811f11ba301c046832b087a35cc1534009801208ec003800b00a6003425d851f087a10ec23e848d07fe02f40668a0d05ba00a40eb8aa3044a01fc51640cd858a0022029c007028608ec25d8438801b0024003823b001a014a05ec2c514a1014e16284bb1549003611d8245001a002c2a68009009a013c0088007036e014c2088413017a15b4136851f087a10b447840bd84da1fda029c43b029a09c43fb4009803608ec122800d0016001c12c800900a612ec4428347003a0fe415586270b4e108c54a802b0562313c23a83df081634bc646805480a7006c11d8245001a0d1c00e800b07f20aac313864100120c642d380070a9a2ed402a850107c20f7c0298c4f154e0b9c4a4832705ba0b8c2468aa3155210c462c40538976001a004c007097608ec122800d0036007400580090a9a08ec122800d00360d1c02a83e1176a14040058007087a123419340098012057c1ac823b048a003400d8347003a002c1fc82ab0c5a19c4313864100222a540298a9901b60c8469c837b0a7e0f240b6405382be08ec00580bd000e147c015823b048a003400d8347003a002c1fc82ab0c4e169c54b843d036e10ec60382ad18d20b8c16e8c83028a2ac2004c01b003a002c003842304760914006825900a608ec122800d00360d1c00583f908aa002400e82ab0c4e17c4003851f017a07ec5158a4f088a07b4103847d141502f6173894680a70fe41a38253055618c42e28b690a9a2ed402a84e706be0f84323869707860c9a005c007084608ec122800d0286004400d8259153e239c443801d09760afc55683fd068e0aac01586270b4e014c15a83590015014e1a383df0816101c69780550b1a150c645400b802208ec00d8245001a001c54f814311ce007425d82bf155a00ac07a8acb068e0ff415586310b82189c2d385f10a3e042c0af80cd03f628bc52c81bb0226002c06980db01de2b1402985c30692086c06780bc8227019c0388093156a301c634843682170d1c00e83fd055618c42e28b6904a62b14091834906e903d61a383fd055618c4310854f02d20a3205ec6011569001e11d82450286004400d8007017a2b3c473800d07ea0d1c31286270c8218c42e2862d0ce2042c56285a7059200741a480f50226034c5cb84af1a5e0154280853f06ea0f2c0918482822711545d3815f02460f4c28e83748217007406d832116d234e41bd82ec817b08ec122800d02261534003810b0286004400d8243017a239400e812f0a02054409e82e7129504f6006854d07f2019403b809302be04746508ac2825f2ed41628aab024f06cc03240bd8476091400681130a9a001c08581430022006c12180bd0916047c0a88501176a0b0c16e88db0366237208fc023001a15341fc82dd11ba01dc049815f023a3284470411d8692039a08cc143002209141218150817b044c11d8245001a006c1a3801d05920fe415586290b56153407583df18c62ed428084b1000e29541a480bc822708ec122800d0286004400d8a9d11b2044c202840314162a5413384ea82270d1c164801d153e0fe415586290b56318c5274007847600440038a9f05c62a6a003c23b048a003400880070a9e153456540078476006c0088143048a0034089824306520fd400e8119068e2b2c0b482e5018e0b24155836b07c20f7c22a86270c5207ec00480070be216ac52c8a2f03ca07b4217825082330b8c00e83f5068e03ac16482ab07be18a42d58c6314ad044e56482e3159d042e11d810b00222afc1718aba8217006c11d8245001a050c089806b0c4e19040088d61021612c46a08d2f0246140450883188227044c55e410b8476042c1a48ab8821708ec122800d00360d1c0a1801109522afc55e810b0227))) (q (q (ReplayFast.packedGroup 6 0x3740d983a3162a292c015808a80470044122800d0486038c11d84bb1ace147c21e818708fa080c24e807f06050036001800b0012001c0a1801104760914021800d008207ec52583d904ea2a4401684bb0866008c3e8402d968e0b24051400d808600b40018011048a0034005801b0012007400380d9037a08ec138851f168e35841648455066e0cf41a18b41168a039c1e28b2d03f6292c13a8071012218bc54885f703ca16c43f780450f5d010e021826f0081010e0058007048a000c00881fb149609d401680090476024c03a8073027205640ec404182320032016c0030022091400d80070012002c0b48b4502be07ec5258275005a0f2c2ce83d2805b007406c833706922d0425b82310c0e17d432285fb01f207fc312812306b209045a3400d848a004459c80038006006c00380d9048a090c1fd82e3151a00b4006804108aa0cdc5d182dd05ce29ec07389448083000c0a1824509be12ec0d0400d80060914006800b0036057c0b28945012601dc16e8a7a805b000c1228a84801b0034122800305ba29ec0d98a84801b0914006814300223584001800b000e29cc54782e308062a3401681fb1452063413a844505ba343c53d807d151100b61738944801b301c6684003801a147c1f3800d0a3e12ec2118003001600240a18011048a0964016847d0082075c1628a1880831ee4284869d0cc201041ce81b4808315b4249815c805b000c3d882450012003428f843d03ae00b4252847d0876104415682e305ce0b74510893b143a0e3416b402d801a147c0a1824508fa05f2006c00d00120b24122800d0286136c09384b8801b0034001801b0012001c06c8011048a090c6b0802d00820794248829b0f6d010603282e300ee2d0c59b809302be047459f8454805b0914004800d028600441218c07011a00b403282e316862cdc6b9815106560e3a016c1e50922211a006c0030012004400d8245040600346b38c5b01b9003600e82e7130231fc4b040038016002400380110036091405c800d12ea0fec016898109220b2406e81b312c2000c0c58d7f127900b6008823b048a147c23e802d01b900360058009000e050c11d824503f6003425d851f00860134027843b0082011c13a826d0fdd011e1628a3a8087003428f842303f6002405b80bb0016001c12282590086008c23e82771402075c424826704da142441987f10c9e1a7a021c00d03f6002c00382750047147c0a1823b087a11f421d86910082217c10d883a801b02cc00d800701b2004412282431ac2003459b802305ba2cac03b809302be115419b849501ce2cfa011c24503f62924005801b0012007400380d9037a050c02384b90366008c04a400d80120b24006402381be01c45f7400d801207940088245016607ec00580070476003413a80a71075003652182dd147e0c3c1958d5c8007111413a849103ca02dc05d801d005631f433980030be2169c037812501be07ac1598293041218fa005c00b048a050c00684dd00222c241fd801b000e036412182e705c60b7457d895916062bcc03b832b1ae60e3c0a8809302be04744e78454801b09140058023001a29b2011c2450016050c25d80a0801b0044122800b1612006c004801d000e03640de8243001a048c25d851f15d600ac01186270b4a019c57d851f161206dc21d82e305ba0ab45818d7315e5008e1fd82ab05c6273c09b84cc801b0044122800b16120fec00d8009003a001c06c8243174e0cdc1a184cd0976147c575800d0b7a173c079815f00462bea006c5c303ae11f450a400b80160b9c006403d8102147c23e802d80fe080a011c19d07a500360058009000e050c008801b001a0c1401183d6801b020417283ef096603640de815f010a0eac00681b30a7e2ba4162806c801b2c0400e81b31afa0f245748afd06f600ac3218ac6801700440058889000e12cc00d8009003a03640a183fd068e003458283d701d61894182828f1a5e16343138129024a034466383bd01f90036008800b12ae0024003801b084607ec51a800d00470b1425d8ae8801b0d1c259801d01b206f4182828f00d634bc02a81290c4e16340688109195e331c0a380788017006c00384b300460024016800b01e212ec0af800d0a3e0fe400e80d9037a00f423e843d07fe0fa46038042801b2544162800c808707ec049806700ee110c357403d8c6a008a016c023005a002c0af80070966006c004801d01b20044122824300be147c5c980d1195e092c00e80d9037a010c1f3803c80bf172434780f9068a0cdc26681b707a5010e1358950807b024c62e80671a8e0fa42d2402d8046002c01e8007028600b400d403d8012001c0a1801b01e212ec18e800c805b12ec18e828e8047006c1a38007003600240a18023005a00341648126805b34c40064023805a00361fc84b3003a01540358d2f0a8e1504313809b0c51002e00581e9088a0fe400384b3003600240de8011047609141a38623060a17242fa82c9058a199c34983ff1892140421d806515ce06cc1d8400b800e12cc00d8009003a09641a38bc705220fe4259801d037a0d1c2248623060a2f1c2a385410b92173c2fa82c908ba03441f18693198e13b46248c8b0a16102434b860b0c2a0842004c143011e002400582e703f62252005c08f0012050c45e8445048a240c00d800705c623f400883fd0476) (ReplayFast.packedGroup 6 0x2a145408337000e0d3469a8341003229fa004c247150a12cc0de8a810a060d3403a83f5000e0394002833711a629bc00982c7017e002463083590cee19c42678a67036215340678a8314ea07f42238a24800b015c00289a3069a234c00f80110a02145454283fd002e08f43168c6f14a5004602e80050486268a002c34d11a60014095800314bd001601f85cf069a234c00e8005047e03e406c8a52800b0d3401a8a8100aa0d34469801d150a005c31385a7006a2a040038d2d14de0a3c5298005066220141ac836f16e611f45034005869a03b401a8a81150a00fc2e7867111a60074003834914fe009c06b800314be01742808005002203140b4812080cf0d64198403f8c5a0d34469801d007e2a1400bc34d006a005c5408d2d00ab12ec033403f848a01ac02b402781f2268a003c0071346009c22d8417007a021a013ca83004e2a1400389a3069a29f419d80351502090c52f88d3003e12c402a853f00fa34b453780171a7e189c31880d10b8209a46a6803e80fb104c21d850f0a320bc4030846a80ab29f454284b1069a234c00f833b00aa019c6964007804e001c0138a8514fa0cfc02b402794fa009c123833d1345009e0018027069a234c52f807503b614545038d691759009e01382471345015e1a680351501009e53e80db069a234c00e800314be04ac07c85cb0b76009c6428a80804f0d346ab802711a500fe11e8a52806b234c211801f0006297c03a803480330d8c072832f0716033c01f8a53150a108c52f81c5140e0b0400c831f0c6606e41ba400d801a093450340358846015c4d1807d1a6a00d4695407d87ee000c52f807d150a08fc52980d9174e3214091802f11a501f6281830080af0fdc02b82ab0c5a19c411e824714a62a14259800309a6297a02bc423027e34d2003ca7d069a234c54283fd00ae000c53e833d01b6234c52f8007172634b202bc5010a3e086452f40279a5a170c53740259502234c095801d14a6096406c80ed1a6a0fdc642828f067a0cdc6928a8514fa12f4006824b004a01c453783590d1231b42808c7116350096160836318be31b417f400d94a60364642833701da3494095828f150a0cf453e84bd14ce0074441800101e617242e580d10b7618441168c6b04ca02c4537850118e200340fd8972800304ac00e816302c2059400085bd0c26098a000c0570002009401385e48077071c01d407984ce178203bc2591ad101d654081e711a501ce0018d6880e3297c4d1801311a629bc627863718d501be5db80a880db0d2c63d406b8a2a0172034c353059e135c1a7836507120a82033cd6919b9019612c8b4e80c7166c29882ac80c3147c6b4405f85de138a011c22b098e03b4011405380062d3a024c3b5034e1a842ed8170808f068c67840458456131c011404380060172020c0030bc10056350865d0d3211c43308659076a164c12f829d09d2043c67a8cef188e2d6c00a812d080a10942928130807b000c61d402d884e0d72015c10d04421f02014c34d005600b40f18028805b00b401588bb03aa00a2016c02b03c200a2015c02b0052079c0ed8a08805722d446a81dd0053000c1f840238006092200dc077013d005614980aa80272a042018a6e802304ac0b38004801713a410a40098a06079c0fb400782560a0a001c0130006002c00d8009003a001c008824507fa0d1c0148cd1180e005422480ad02d2058c0b0804d00a201243d987bb005a15b41df80f707a21ed43dc852305a216541c240158022004c00d800700120074005800300523344603848d068e036411d82450a7e005430386030bea17fc31180f902be01340288229034a06bc08140158016000c2a485430022004c00a801b000e002400e802919a21234162834707fa108c25980d9037a09646578cc704ea0a1c07d85cd0b9e17d42ff86931892140423e843b07fe104c1f18a39142e07ec011802d14e2257c2398083044d00a61a383fd1921008e1488cd2802b006c003800900060fe4005854d002612cc00e8143068e01b40568049005a019c28f843b00c610f2009c007000612cc005801b001200a42a680130016000c014854d0046001c259814300360d1c036823900ca07ec00a81b31a0100a601180030012001c0a18011003609141218d61068e00a4033802b198e181c06885f50bf61a3c31186251892057c280809302a22cd2015c023000e000c259800b0012004400d827503f6291c1648013050e0c12014c00300360d1c0058009003a001c06c81bd002200ac0168029007a03446578cc7049609d40fd8a3909d627fa01ec347003a172431380f9009201aa016c0d9037a16942d685c90d1e1814030402b80560b1420f4023800e000c005801b0012050c00882451ac2008c016816501b20d1c22a806907020b246b284c518b6291a016c4b3003a03644bf83470592031c22a82ab0026058c31385490bbe03a2011c00b0006153400381430036008c244854d096601b41dd812719ed008e00580030a9a001c25980090036004e164806c801b0d8c00940038016006c004800701b200441228003001a008c0168b47130605946b080dd059211541728337067a2d140298b40805b00441228003001a260c11d803d01b9008e0018011048a003412181810036002c4c181650012001c06c8023168e35841648455067a2d0459c81411306)) (q (ReplayFast.packedGroup 6 0x15c350865b0d0614bc32c8615076a024c10281f100f6012408a8695016a331466085f7002a008406c85d0802b001402b801500b60182002c005179201c2002c0651a8a018401c800500d500ce0158b30805300a412d8032808b018412d8054806f00dc006403d857a01ba000c07300010036039800c801f01cc007403980e6021a019c073101900c603987fe805301cc4364025800e006a004c0730012001c0fd800305c1006e039800880230044039804511dd004600888f303fa233c5db800680230b9c44982dd003623b2007c00f002100561438028801701cc0fe8009000e2edc02d8027087a00e40228024800f000c00580070436087c6b4800c800f016c02e805b000e004c6b4808e800f00c429f800b000e01cc0068297169e2d8414a857d0af6020404d81930196005432c80a30c2a30f412b809f012a08ac621400780621634005821d1ad22d3c5b08059012600bc04380cb000e1974143811700fe02640294031806235a42f080908063178402f400b80e6016c046800b1af600f411087fb013a002c03b8d7b005e00f400582210ff6012c018826701322d3c4308287006500f66bd805b011a002c023806700d201d40cb800b00b602340238d7b00ce01a403a803d00ef01e4048406988520bec0eb8cf4807b01dc6bd80670356016c046800b04c2011c214859501960ed432e86590142045c30a857309ce01d4034826701322db4042822b028e0a1c13d400b8106016c00980731af6026c67286590c2a002c237826700f2026414b8b4f052a025c04f857d1022064c2948147050e302c13d400b99ca197434c860d0b2a097c087824f0016008c0b74009807a002201ac03d0069029601e83cc813b00f404e40a3807a054a050c03d06c1027e01e8368813700f42274097807a066a04ac03d0349024e01e8176812300f4236408f807a117a046c03d08ad022e01e83ce811300f43cb4087807a1e6a042c03d0f7d020e01e87aa810300f43d0407f807a1f4a03ec03d0f5d01ee01e879280ef00f43d14075807a1ef2038c03d0f3d01b601e87b080d700f43c64069807a1f0a033c03d0f1d018e01e879080c300f43ce405f807a1eea02cc03d0f51015e01e878a80ab00f43e74053807a1f32023c03d0f89011601e830a807f00f43cc401f80e6007a018c02b11f1001e00180308003001c000403b80e6001c57b402b80e6001a014c529053d00060008027807a000c6b4803b00521ec410f882b03e2009c03c8267169e0b840f483a6804f016c6bd803b0052004c2c988330f621fc420a810f02de0164076865d0c1a1a6401340298076016c110843d0fb200a421481bf00561f2c6bd86570f2900ae133803b044200ac0f887d10bc22d3c3ed87a705c207a434a403b8fae211c01581f110e2010443c8003169e2fcc41140058852001201bc4270856004a01ac7eb092e1e3200fc05b0879003600f8819001a00f43db8d7b0fe606a401a884f1a8a004c01d8037106900ee00f8197103100de12f83ac803f00346bd801f0fe5003642c859d1866004c14b825910b22f2440c8035109e35ec3f9803d0b2a00340994035806a096401b8b610fe500d601b87f30082216401a86a10cba1a64306805b002600f43db8bf3020a20f41b6809910a620d46148045182500de0208859006a007e350865d0d32175402d80130b2200f43db8bf3107a026441a84e9053a097c00f80230a0d00d640c805b0026010442c85650fe6041c052865d0c1a1a6401381971069009e274824f04be011410a4025869a241200fc25f008d00762c984ca8033000c01d401380a6206c009885b003220fc00e807b10ad0076029881b003220fc0a3801310b60a1c2c88c0717a61ee200cc00303e2006461d87b8803320bc029881b03be35a442b401398061ee400c801310ae014c40d81f104250066029881b003221441d7883f028e004c42b81a71712196c2978c0301121ab466187f4803320fc009885718061ee4029881b03be0ecc41781d30cb217843268267002e21545ef8be70596213401b8c14802708cc0298013061a35a412c87f5180e1ee440d81a707aa19742ea8267106e301442440139ad209643fa8469180e014c40d81a70a62083c1df88510112004a00bc531077e02ba009c3af114203841ea40118fe61fd421387f0801f350c0e4400d8fe61edc026884680130c3c0004007807a0c3a002ccbb08c210d2000c005000e0cdc0008009001a2a141a08a7f068e268c00785190a3e01a452f807704a9003e0028007066e0004004800d150a0d0453f834713460bbc21e8d4b173e30041c480d51635003628a822f00be360c031843c8013001c0068005066e000400480e50236268c0078d4b1a4a0d1c5428101059900360038005066e00340728371001f000428a8010801b001419b800700022e5c1778061053100262098363189a0aec0078b9709820bbc09a82da8003001419b800700020d8c1988a530012268c540834d11a600441228d3514be025c03a800c80030024540834d11a60044122800103ce297a008c9a3000a0d1c5424001800a00241a688d3150229bc16389a3003a0cdc0038883048a297c038812b062e0d642de806d0662173c0698a5301e6299c000824d004a281a004c0031502091c54283f5000a0cdc003834d11a6297c0088a6f001202fc0338a528023) (ReplayFast.packedGroup 4 0x8003069a016c00d8d7b001600340028007001e004400b82210011003e00c8024801b0b84012400b86fa0092003c015000b003c0178041000a00340d5801b000e009c0f8800b009a029402f802100f9002e013805b006e007c005400f80820014007805f00da007c006858f19c6016c5a78013006e0964016803b0a9a10d2007c02f000a003c02d801f004e00dc026800a801f351401780050002013400e4005801a008c0028c330fee003c3f180210fde07c4012400f9a8a00163f8800d000a004c021800f1a06197434c80290fc62d3c5e482590fee00ec21a854d07d900a6006803503e21fbc0028d030cba1a642cb802300421fdc2f0825919ae099c3f64023835a06ac002401d806e010c46a4017801a00a4130825d0061005602780510009002e01589148013011404580058056008c038800500ae069c00b80391712197c342800b002a01ac6198061001200744b9803d00cd008e01c80050016005c00a853f08c20f240194017802a00fc00283a500ad005600a801700e200e400280570126008403d853b02b60a140f486a10cb22e040e880630072019c238806b000e070410640218d42196c341852f0cb218541da8529050e331405a80230cd5005e00b8089186607d40304015802a01040384015800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17975 : (runProg 6 (evenMask 217) (s17975,get4 s17975 0) p17975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h40 h48 h82 h86 h88 h90 h96 h100 h102 h108 h112
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u96 (R u90 (R u86 Z1537 86) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s17975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4990,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z7306,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,(R u49 Z2595 49),Z3553⟩,⟨⟨Z247,Z6153,Z247,Z247⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z7549 u40 40) u88 88),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u127 Z2841 127),Z3816⟩,⟨⟨(R u90 Z491 90),(R Z6837 u94 94),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z2028,(R Z7728 u94 94),Z2028,Z2028⟩,Z3071,Z4160⟩,⟨⟨(R Z722 u94 94),Z7035,(R Z722 u94 94),(R Z722 u94 94)⟩,Z2315,(R u127 Z3251 127),Z4704⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5125,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,Z7394,Z1201,Z1201⟩,Z2645,Z3604⟩,⟨⟨(R u79 Z328 79),Z6728,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7587 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2897,Z3866⟩,⟨⟨(R u79 Z557 79),Z6880,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2108 u33 33),Z7805,(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3119,(R Z4252 u84 84)⟩,⟨⟨Z758,(R (R Z7084 u88 88) u94 94),Z758,Z758⟩,(R u48 (R u38 Z2350 38) 48),(R u127 (R u96 Z3297 96) 127),(R Z4751 u84 84)⟩⟩,⟨⟨⟨Z139,(R Z5257 u84 84),Z139,Z139⟩,⟨(R u90 Z1324 90),(R Z7471 u40 40),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2701 49),Z3697⟩,⟨⟨(R Z378 u40 40),Z6785,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1817,(R Z7617 u40 40),Z1817,Z1817⟩,(R u113 Z2955 113),Z3966⟩,⟨⟨(R u108 Z610 108),(R (R Z6952 u40 40) u88 88),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u34 Z2153 34),Z7842,(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z3182,Z4460⟩,⟨⟨Z922,(R Z7119 u94 94),Z922,Z922⟩,Z2381,Z3359,(R Z4803 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z5451,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1414,(R Z7509 u88 88),Z1414,Z1414⟩,(R u38 Z2767 38),Z3762⟩,⟨⟨(R u65 Z437 65),Z6812,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u38 Z1934 38),Z7684,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u90 Z3010 90),(R Z4056 u84 84)⟩,⟨⟨Z677,Z7008,Z677,Z677⟩,(R (R Z2214 u44 44) u47 47),Z3215,Z4624⟩,⟨⟨Z987,(R Z7152 u40 40),Z987,Z987⟩,(R u49 Z2518 49),Z3460,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5019 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1133,(R Z7317 u88 88),Z1133,Z1133⟩,(R u49 Z2607 49),Z3561⟩,⟨⟨(R u38 Z262 38),(R Z6525 u94 94),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R Z7556 u88 88),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,(R u127 Z2850 127),Z3830⟩,⟨⟨(R Z507 u66 66),Z6855,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z7732 u94 94),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R Z3095 u44 44),Z4180⟩,⟨⟨(R u15 Z731 15),(R Z7068 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2327,(R u127 (R Z3263 u95 95) 127),Z4732⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5210 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z7410 u88 88),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,Z2665,Z3633⟩,⟨⟨(R u79 Z340 79),(R Z6737 u94 94),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u38 (R u34 Z1730 34) 38),Z7601,(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,(R Z2908 u88 88),Z3875⟩,⟨⟨Z576,Z6886,Z576,Z576⟩,⟨Z2115,Z7815,Z2115,Z2115⟩,(R u63 Z3128 63),Z4340⟩,⟨⟨(R u15 Z763 15),(R Z7093 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u38 Z2356 38),Z3319,Z4765⟩⟩,⟨⟨⟨Z150,(R (R Z5275 u84 84) u100 100),Z150,Z150⟩,⟨(R (R u90 Z1337 90) u94 94),Z7487,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,(R u113 Z2727 113),Z3718⟩,⟨⟨Z394,Z6790,Z394,Z394⟩,⟨(R u34 Z1834 34),Z7627,(R u34 Z1834 34),(R u34 Z1834 34)⟩,Z2966,Z3992⟩,⟨⟨(R u15 Z622 15),Z6962,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u108 Z2163 108),Z3190,Z4484⟩,⟨⟨Z961,(R Z7124 u94 94),Z961,Z961⟩,(R (R Z2398 u102 102) u112 112),Z3412,Z4812⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5596,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1426 96),(R (R Z7518 u88 88) u94 94),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u86 Z2794 86),Z3767⟩,⟨⟨(R u65 Z450 65),Z6817,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1977,(R Z7703 u94 94),Z1977,Z1977⟩,(R u63 Z3025 63),(R Z4084 u100 100)⟩,⟨⟨Z690,Z7014,Z690,Z690⟩,(R u108 Z2223 108),(R Z3226 u94 94),Z4644⟩,⟨⟨Z1023,(R Z7157 u40 40),Z1023,Z1023⟩,(R u113 Z2532 113),Z3467,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5058 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,Z7340,Z1154,Z1154⟩,(R u113 Z2622 113),Z3582⟩,⟨⟨(R u86 Z287 86),Z6718,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7566 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2872,Z3847⟩,⟨⟨(R u15 Z519 15),Z6862,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2084,Z7794,Z2084,Z2084⟩,Z3106,(R Z4204 u84 84)⟩,⟨⟨(R u79 Z742 79),Z7074,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2339,(R u63 (R u48 Z3267 48) 63),Z4738⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5221 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1260 u26 26),Z7422,(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z2671,Z3641⟩,⟨⟨(R u79 Z346 79),Z6746,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1787 u33 33),Z7608,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u49 Z2920 49),Z3881⟩,⟨⟨(R Z590 u44 44),Z6895,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z2133,(R Z7828 u40 40),Z2133,Z2133⟩,(R u127 Z3153 127),Z4360⟩,⟨⟨(R u79 Z786 79),Z7099,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u48 (R u38 Z2362 38) 48),Z3325,(R (R Z4774 u84 84) u100 100)⟩⟩,⟨⟨⟨Z161,(R Z5296 u84 84),Z161,Z161⟩,⟨Z1366,(R Z7492 u88 88),Z1366,Z1366⟩,(R u113 Z2738 113),Z3737⟩,⟨⟨(R Z405 u88 88),(R (R Z6795 u88 88) u94 94),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u38 Z1880 38),Z7631,(R u38 Z1880 38),(R u38 Z1880 38)⟩,(R Z2988 u26 26),Z4020⟩,⟨⟨(R u15 Z634 15),(R Z6983 u94 94),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u108 Z2174 108),Z3197,Z4504⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z7139,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u127 (R u79 Z2447 79) 127),Z3418,(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5669 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1436 90),(R Z7537 u88 88),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u63 Z2815 63),Z3774⟩,⟨⟨Z472,Z6826,Z472,Z472⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z7710 u94 94),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u127 Z3045 127),Z4104⟩,⟨⟨Z695,(R Z7019 u40 40),Z695,Z695⟩,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R u63 Z3233 63),Z4664⟩,⟨⟨(R u86 Z1051 86),Z7162,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3517,(R (R Z4927 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z5070 u84 84),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z1180 u88 88) u95 95),Z7369,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u113 Z2633 113),Z3593⟩,⟨⟨(R u15 Z309 15),Z6723,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z7582 u94 94),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,Z2886,Z3860⟩,⟨⟨(R u79 Z550 79),(R Z6868 u40 40),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2095,(R Z7800 u40 40),Z2095,Z2095⟩,(R u108 Z3114 108),(R Z4232 u84 84)⟩,⟨⟨(R u79 Z747 79),Z7079,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2345,(R u127 Z3291 127),Z4746⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5246 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1287 u81 81),Z7459,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R (R (R Z2696 u84 84) u100 100) u114 114),Z3680⟩,⟨⟨Z365,(R Z6768 u94 94),Z365,Z365⟩,⟨Z1809,(R Z7612 u40 40),Z1809,Z1809⟩,(R u113 Z2940 113),Z3914⟩,⟨⟨(R u108 Z601 108),(R Z6925 u40 40),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u34 Z2141 34),(R Z7832 u40 40),(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R u127 Z3165 127),Z4440⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7104,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u38 Z2366 38),Z3351,(R Z4782 u84 84)⟩⟩,⟨⟨⟨Z166,(R Z5311 u84 84),Z166,Z166⟩,⟨Z1394,(R Z7499 u88 88),Z1394,Z1394⟩,Z2750,Z3758⟩,⟨⟨(R u1 Z414 1),(R Z6807 u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1922 u102 102),(R Z7641 u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2997,Z4040⟩,⟨⟨(R u79 Z658 79),(R Z6991 u94 94),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2189,Z3203,(R Z4572 u100 100)⟩,⟨⟨Z977,Z7148,Z977,Z977⟩,(R u48 (R (R Z2478 u40 40) u47 47) 48),Z3439,(R Z4866 u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5787 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1454,(R Z7543 u88 88),Z1454,Z1454⟩,Z2829,Z3799⟩,⟨⟨(R Z483 u26 26),(R (R Z6832 u40 40) u94 94),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z2009,(R (R Z7716 u40 40) u94 94),Z2009,Z2009⟩,(R u127 Z3057 127),(R Z4124 u84 84)⟩,⟨⟨Z712,Z7026,Z712,Z712⟩,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R u63 (R Z3247 u47 47) 63),Z4684⟩,⟨⟨(R Z1075 u81 81),Z7170,(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u49 Z2546 49),Z3525,Z4953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5001,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z7308 u88 88),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,(R u49 Z2597 49),Z3557⟩,⟨⟨(R u38 Z251 38),(R (R Z6373 u40 40) u88 88),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z7550 u40 40) u88 88),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u127 Z2846 127),Z3820⟩,⟨⟨(R u90 Z497 90),(R Z6838 u94 94),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z2029,(R Z7729 u94 94),Z2029,Z2029⟩,Z3086,Z4164⟩,⟨⟨(R Z723 u94 94),Z7036,(R Z723 u94 94),(R Z723 u94 94)⟩,(R Z2318 u47 47),(R u127 Z3253 127),Z4708⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z5154 u100 100),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z7399 u88 88),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,Z2647,Z3613⟩,⟨⟨(R u79 Z331 79),Z6729,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7597,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2899,Z3868⟩,⟨⟨Z565,Z6881,Z565,Z565⟩,⟨Z2110,Z7812,Z2110,Z2110⟩,Z3124,Z4320⟩,⟨⟨(R u15 Z759 15),(R (R Z7088 u40 40) u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u48 Z2351 48),(R u127 (R u96 Z3299 96) 127),Z4753⟩⟩,⟨⟨⟨Z141,(R (R Z5269 u84 84) u100 100),Z141,Z141⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z7473 u40 40),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R u49 Z2706 49),Z3703⟩,⟨⟨Z383,(R Z6786 u40 40),Z383,Z383⟩,⟨(R u34 Z1821 34),Z7620,(R u34 Z1821 34),(R u34 Z1821 34)⟩,(R u113 Z2958 113),Z3976⟩,⟨⟨(R u108 Z611 108),(R Z6955 u88 88),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u34 Z2154 34),Z7850,(R u34 Z2154 34),(R u34 Z2154 34)⟩,Z3184,Z4464⟩,⟨⟨Z940,(R Z7120 u94 94),Z940,Z940⟩,Z2384,Z3372,Z4807⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R Z5470 u100 100),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z7510 u88 88),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,(R Z2775 u22 22),Z3763⟩,⟨⟨(R u65 Z440 65),Z6814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z7687,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,(R Z3012 u114 114),Z4064⟩,⟨⟨Z683,(R Z7009 u40 40),Z683,Z683⟩,(R u108 Z2217 108),Z3217,Z4628⟩,⟨⟨Z988,(R Z7154 u40 40),Z988,Z988⟩,(R u49 (R Z2524 u33 33) 49),Z3463,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z5041,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1148,(R Z7321 u94 94),Z1148,Z1148⟩,(R u49 Z2608 49),Z3572⟩,⟨⟨(R Z268 u22 22),Z6617,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z7562 u88 88),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u127 Z2852 127),Z3831⟩,⟨⟨Z512,(R Z6856 u40 40),Z512,Z512⟩,⟨(R (R Z2080 u102 102) u112 112),Z7773,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R Z3096 u44 44),Z4184⟩,⟨⟨(R u15 Z735 15),Z7069,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2328,Z3264,Z4733⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5212 u84 84) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R Z7412 u94 94),Z1235,Z1235⟩,Z2666,Z3635⟩,⟨⟨(R u79 Z341 79),(R Z6741 u40 40),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z7602,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R Z2910 u88 88),Z3878⟩,⟨⟨Z579,Z6888,Z579,Z579⟩,⟨Z2125,Z7816,Z2125,Z2125⟩,(R u63 Z3140 63),Z4344⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z7094 u88 88),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,(R u48 (R u38 Z2359 38) 48),Z3320,(R Z4769 u84 84)⟩⟩,⟨⟨⟨Z158,(R (R Z5276 u84 84) u100 100),Z158,Z158⟩,⟨Z1341,Z7488,Z1341,Z1341⟩,(R u113 Z2731 113),Z3719⟩,⟨⟨(R Z400 u88 88),Z6791,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1871,Z7628,Z1871,Z1871⟩,Z2976,Z4000⟩,⟨⟨(R u15 Z630 15),Z6968,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u108 Z2165 108),Z3194,Z4488⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z7125 u94 94),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R (R Z2400 u102 102) u112 112),Z3413,(R Z4828 u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5597,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1427 96),(R (R Z7520 u88 88) u94 94),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R (R Z2800 u102 102) u114 114),Z3769⟩,⟨⟨(R u65 Z452 65),(R Z6818 u94 94),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1989,(R Z7704 u94 94),Z1989,Z1989⟩,(R u63 Z3031 63),Z4092⟩,⟨⟨Z691,Z7015,Z691,Z691⟩,Z2241,(R Z3227 u94 94),Z4648⟩,⟨⟨(R Z1045 u22 22),Z7159,(R Z1045 u22 22),(R Z1045 u22 22)⟩,(R u113 Z2534 113),Z3498,(R Z4922 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5060 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z7344 u94 94),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u113 Z2623 113),Z3585⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z6719,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7577,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2880 u40 40),Z3848⟩,⟨⟨(R u15 Z524 15),(R Z6865 u40 40),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z2086,Z7795,Z2086,Z2086⟩,(R u108 Z3107 108),(R Z4208 u84 84)⟩,⟨⟨(R u79 Z743 79),(R Z7075 u40 40),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2342,(R u63 Z3269 63),Z4739⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5237 u84 84) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1262 90),(R Z7436 u94 94),(R u90 Z1262 90),(R u90 Z1262 90)⟩,Z2678,Z3642⟩,⟨⟨Z353,Z6747,Z353,Z353⟩,⟨(R Z1788 u33 33),Z7609,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u49 Z2921 49),Z3882⟩,⟨⟨(R Z591 u44 44),Z6897,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z2134,(R Z7829 u40 40),Z2134,Z2134⟩,(R u127 Z3154 127),Z4364⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z7100 u40 40),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,(R u48 (R u38 Z2363 38) 48),Z3327,(R Z4777 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z5300 u84 84),Z163,Z163⟩,⟨Z1376,(R (R Z7494 u40 40) u88 88),Z1376,Z1376⟩,(R u113 Z2739 113),Z3738⟩,⟨⟨Z406,(R (R Z6799 u40 40) u88 88),Z406,Z406⟩,⟨(R Z1918 u102 102),Z7632,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2989 u26 26),Z4024⟩,⟨⟨(R u79 Z647 79),(R Z6984 u94 94),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u108 Z2175 108),Z3198,Z4508⟩,⟨⟨(R Z969 u81 81),Z7141,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z3420,Z4846⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5671 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1447,(R Z7538 u88 88),Z1447,Z1447⟩,(R u63 Z2821 63),Z3793⟩,⟨⟨(R Z480 u26 26),Z6827,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z2004,(R Z7711 u94 94),Z2004,Z2004⟩,(R u127 Z3049 127),Z4112⟩,⟨⟨Z702,(R Z7020 u40 40),Z702,Z702⟩,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R u63 Z3237 63),Z4668⟩,⟨⟨(R u86 Z1052 86),Z7167,(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u49 Z2542 49),Z3519,(R Z4934 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5071 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1188,(R Z7370 u40 40),Z1188,Z1188⟩,(R u113 Z2634 113),Z3595⟩,⟨⟨(R u15 Z315 15),(R Z6724 u40 40),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R Z7584 u94 94),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,Z2888,Z3861⟩,⟨⟨(R u79 Z551 79),Z6872,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2096,(R Z7801 u40 40),Z2096,Z2096⟩,Z3115,(R Z4236 u84 84)⟩,⟨⟨(R u79 Z748 79),Z7080,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2347,(R u127 Z3292 127),Z4748⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5248 u84 84) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z7460,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R (R (R Z2697 u84 84) u100 100) u114 114),Z3682⟩,⟨⟨Z370,Z6776,Z370,Z370⟩,⟨(R Z1812 u100 100),(R Z7614 u40 40),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2943 113),Z3922⟩,⟨⟨Z602,Z6931,Z602,Z602⟩,⟨(R u34 Z2144 34),Z7838,(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R u127 Z3166 127),Z4444⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7105,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2367,Z3352,(R Z4783 u84 84)⟩⟩,⟨⟨⟨Z167,(R Z5312 u84 84),Z167,Z167⟩,⟨Z1402,(R Z7500 u88 88),Z1402,Z1402⟩,Z2753,Z3759⟩,⟨⟨(R u1 Z415 1),Z6809,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z7642 u94 94),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,(R u90 Z2998 90),Z4044⟩,⟨⟨(R u79 Z660 79),(R Z7002 u40 40),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2203,Z3208,(R Z4580 u100 100)⟩,⟨⟨Z978,Z7149,Z978,Z978⟩,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z3452,(R Z4867 u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6025,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1470,(R Z7545 u88 88),Z1470,Z1470⟩,(R u127 Z2834 127),Z3810⟩,⟨⟨(R Z484 u26 26),(R Z6833 u94 94),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2024,(R (R Z7717 u40 40) u94 94),Z2024,Z2024⟩,(R u127 Z3061 127),Z4132⟩,⟨⟨Z715,Z7032,Z715,Z715⟩,Z2295,(R u127 Z3248 127),Z4688⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z7171,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,(R u49 (R u34 Z2547 34) 49),Z3536,Z4963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5014 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,(R (R Z7309 u88 88) u94 94),Z1129,Z1129⟩,(R u49 Z2598 49),Z3559⟩,⟨⟨(R u38 Z256 38),(R Z6405 u94 94),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z7551 u40 40) u88 88),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u127 Z2847 127),Z3823⟩,⟨⟨(R u90 Z501 90),(R Z6849 u40 40),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z2066,(R Z7730 u94 94),Z2066,Z2066⟩,(R Z3092 u44 44),Z4168⟩,⟨⟨(R u15 Z727 15),Z7066,(R u15 Z727 15),(R u15 Z727 15)⟩,(R Z2319 u47 47),(R u127 Z3254 127),Z4724⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5186,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1205 u22 22),(R (R Z7404 u40 40) u88 88),(R Z1205 u22 22),(R Z1205 u22 22)⟩,Z2658,Z3620⟩,⟨⟨(R u79 Z334 79),Z6730,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z7598 u40 40),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,Z2902,Z3873⟩,⟨⟨Z567,Z6882,Z567,Z567⟩,⟨Z2112,Z7813,Z2112,Z2112⟩,(R u63 Z3126 63),Z4324⟩,⟨⟨(R u15 Z760 15),(R Z7089 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u48 Z2352 48),Z3317,Z4756⟩⟩,⟨⟨⟨Z146,(R (R Z5272 u84 84) u100 100),Z146,Z146⟩,⟨(R u90 (R u82 Z1329 82) 90),Z7485,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,(R u49 Z2707 49),Z3704⟩,⟨⟨Z390,Z6787,Z390,Z390⟩,⟨(R u34 Z1822 34),Z7621,(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2961,Z3980⟩,⟨⟨Z618,(R Z6958 u88 88),Z618,Z618⟩,⟨Z2155,Z7851,Z2155,Z2155⟩,Z3186,Z4468⟩,⟨⟨Z941,(R (R Z7121 u40 40) u94 94),Z941,Z941⟩,(R (R Z2395 u102 102) u112 112),Z3395,Z4810⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z5506,(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R Z1418 u26 26),(R Z7511 u88 88),(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u86 Z2783 86),Z3764⟩,⟨⟨(R u65 Z441 65),Z6815,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R (R Z7698 u40 40) u94 94),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,Z3018,Z4072⟩,⟨⟨Z688,Z7012,Z688,Z688⟩,(R u108 Z2218 108),Z3220,Z4632⟩,⟨⟨Z989,(R Z7155 u40 40),Z989,Z989⟩,(R u113 Z2530 113),Z3464,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5054,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1151,Z7323,Z1151,Z1151⟩,(R u49 Z2610 49),Z3575⟩,⟨⟨(R u86 Z276 86),Z6713,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R Z7563 u88 88),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,Z2859,Z3832⟩,⟨⟨(R u15 Z513 15),Z6860,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7779 u40 40),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R Z3097 u44 44),Z4188⟩,⟨⟨(R u15 Z736 15),(R Z7071 u94 94),(R u15 Z736 15),(R u15 Z736 15)⟩,Z2329,(R u63 Z3265 63),(R Z4734 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5219 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1256 u26 26),Z7414,(R Z1256 u26 26),(R Z1256 u26 26)⟩,Z2667,Z3637⟩,⟨⟨(R u79 Z343 79),Z6742,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1770,Z7603,Z1770,Z1770⟩,(R Z2911 u88 88),Z3879⟩,⟨⟨(R Z587 u44 44),(R Z6890 u94 94),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z2130,Z7817,Z2130,Z2130⟩,(R u127 Z3151 127),Z4348⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z7096 u94 94),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R u48 Z2360 48),Z3323,(R Z4771 u84 84)⟩⟩,⟨⟨⟨Z159,(R Z5290 u84 84),Z159,Z159⟩,⟨Z1343,(R Z7489 u88 88),Z1343,Z1343⟩,(R u113 Z2732 113),Z3733⟩,⟨⟨(R Z402 u88 88),Z6792,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u38 Z1873 38),Z7629,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z2977,Z4004⟩,⟨⟨(R u15 Z632 15),Z6969,(R u15 Z632 15),(R u15 Z632 15)⟩,(R u108 Z2166 108),Z3195,Z4492⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z7126 u94 94),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R u127 (R u79 Z2443 79) 127),Z3415,Z4835⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5650,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z7521 u88 88) u94 94),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,Z2806,Z3771⟩,⟨⟨Z459,Z6821,Z459,Z459⟩,⟨Z1990,(R Z7708 u94 94),Z1990,Z1990⟩,(R u63 Z3036 63),Z4096⟩,⟨⟨Z693,(R Z7016 u40 40),Z693,Z693⟩,(R u108 Z2272 108),(R Z3228 u94 94),Z4652⟩,⟨⟨(R Z1046 u22 22),Z7160,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u113 Z2535 113),Z3501,(R Z4924 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5061 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z7352 u94 94),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u113 Z2624 113),Z3589⟩,⟨⟨Z300,(R Z6720 u94 94),Z300,Z300⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z7579 u94 94),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,(R Z2883 u40 40),Z3854⟩,⟨⟨(R u15 Z531 15),(R Z6866 u40 40),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2087,Z7796,Z2087,Z2087⟩,(R u108 Z3111 108),(R Z4224 u84 84)⟩,⟨⟨(R u79 Z744 79),Z7076,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2343,(R u63 (R u48 Z3270 48) 63),(R Z4741 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5244 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1267 90),(R Z7442 u94 94),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R (R Z2694 u100 100) u114 114),Z3647⟩,⟨⟨Z354,(R Z6765 u88 88),Z354,Z354⟩,⟨(R Z1789 u33 33),Z7610,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2926 49),Z3885⟩,⟨⟨Z593,Z6899,Z593,Z593⟩,⟨Z2135,(R Z7830 u40 40),Z2135,Z2135⟩,(R u127 Z3162 127),Z4424⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z7101,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R u48 Z2364 48),Z3335,(R Z4779 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5305 u84 84),Z164,Z164⟩,⟨(R Z1389 u95 95),(R Z7495 u88 88),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2743 113),Z3741⟩,⟨⟨(R u1 Z408 1),(R Z6803 u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1919 u102 102),(R Z7639 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z2990 u26 26),Z4028⟩,⟨⟨(R u79 Z648 79),(R (R Z6985 u40 40) u94 94),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u108 Z2178 108),Z3200,Z4512⟩,⟨⟨Z975,Z7143,Z975,Z975⟩,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z3434,Z4848⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5707,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1452,(R (R Z7539 u40 40) u88 88),Z1452,Z1452⟩,(R u63 Z2823 63),Z3794⟩,⟨⟨Z481,(R Z6830 u94 94),Z481,Z481⟩,⟨Z2006,(R (R Z7714 u40 40) u94 94),Z2006,Z2006⟩,(R u127 Z3050 127),Z4116⟩,⟨⟨Z706,(R Z7021 u40 40),Z706,Z706⟩,(R (R u108 Z2291 108) u112 112),(R u63 Z3241 63),Z4672⟩,⟨⟨(R u86 Z1053 86),Z7168,(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u49 Z2543 49),Z3521,(R Z4935 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5090,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1189,Z7376,Z1189,Z1189⟩,(R u113 Z2635 113),Z3596⟩,⟨⟨(R u15 Z318 15),Z6725,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z7585 u94 94),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,Z2891,Z3863⟩,⟨⟨(R u79 Z555 79),Z6873,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z2104 u33 33),(R Z7802 u40 40),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u108 Z3116 108),(R Z4244 u84 84)⟩,⟨⟨(R u79 Z751 79),Z7081,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2348,(R u127 (R u96 Z3294 96) 127),Z4749⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5255 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z7465,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R (R (R Z2699 u84 84) u100 100) u114 114),Z3684⟩,⟨⟨(R Z375 u40 40),(R Z6782 u94 94),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1814 u100 100),(R Z7615 u40 40),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2946 113),Z3946⟩,⟨⟨(R u108 Z604 108),Z6945,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u34 Z2145 34),Z7839,(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3175,Z4448⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7106,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u38 Z2368 38),Z3355,Z4800⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z5440,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1403,(R (R Z7501 u88 88) u94 94),Z1403,Z1403⟩,(R u38 Z2761 38),Z3760⟩,⟨⟨(R u1 Z426 1),Z6810,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z7664,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,(R u90 Z3001 90),Z4048⟩,⟨⟨Z669,Z7006,Z669,Z669⟩,Z2204,Z3209,(R Z4584 u100 100)⟩,⟨⟨Z979,Z7150,Z979,Z979⟩,(R u49 Z2511 49),Z3456,Z4888⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6073 u40 40),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1471,(R (R Z7546 u40 40) u88 88),Z1471,Z1471⟩,(R u127 Z2837 127),Z3813⟩,⟨⟨(R Z485 u26 26),(R Z6835 u94 94),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z2025,(R Z7721 u94 94),Z2025,Z2025⟩,(R u127 Z3062 127),Z4140⟩,⟨⟨(R Z718 u94 94),Z7033,(R Z718 u94 94),(R Z718 u94 94)⟩,Z2312,(R u127 Z3249 127),Z4692⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),Z7172,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,(R u49 (R u34 Z2549 34) 49),Z3546,Z4964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5018 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1130,(R (R Z7313 u40 40) u88 88),Z1130,Z1130⟩,(R u49 Z2606 49),Z3560⟩,⟨⟨Z258,Z6441,Z258,Z258⟩,⟨Z1510,(R Z7553 u88 88),Z1510,Z1510⟩,(R u127 Z2849 127),Z3829⟩,⟨⟨(R u90 Z504 90),Z6854,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z7731 u94 94),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,(R Z3094 u44 44),Z4172⟩,⟨⟨(R u15 Z728 15),Z7067,(R u15 Z728 15),(R u15 Z728 15)⟩,Z2326,(R u127 Z3257 127),Z4728⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5209 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z7407 u88 88),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,Z2664,Z3632⟩,⟨⟨(R u79 Z335 79),Z6735,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u38 (R u34 Z1729 34) 38),Z7599,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,(R Z2907 u88 88),Z3874⟩,⟨⟨Z568,Z6883,Z568,Z568⟩,⟨Z2113,Z7814,Z2113,Z2113⟩,(R u63 Z3127 63),(R Z4332 u100 100)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z7091 u88 88),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u38 Z2353 38),Z3318,(R Z4758 u100 100)⟩⟩,⟨⟨⟨Z148,(R (R Z5274 u84 84) u100 100),Z148,Z148⟩,⟨(R u90 (R u82 Z1334 82) 90),Z7486,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,(R u49 Z2719 49),Z3716⟩,⟨⟨Z392,Z6789,Z392,Z392⟩,⟨Z1828,Z7622,Z1828,Z1828⟩,Z2965,(R Z3984 u84 84)⟩,⟨⟨(R u15 Z621 15),(R Z6960 u94 94),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u34 Z2156 34),Z7852,(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z3188,(R Z4476 u100 100)⟩,⟨⟨Z960,(R Z7122 u94 94),Z960,Z960⟩,(R (R Z2396 u102 102) u112 112),Z3399,Z4811⟩⟩,⟨⟨⟨Z194,Z5507,Z194,Z194⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R (R Z7515 u40 40) u88 88) u94 94),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,(R u86 Z2788 86),Z3765⟩,⟨⟨(R u65 Z447 65),Z6816,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z7702 u94 94),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,(R u63 Z3024 63),Z4076⟩,⟨⟨Z689,Z7013,Z689,Z689⟩,(R u108 Z2219 108),(R Z3225 u94 94),Z4640⟩,⟨⟨Z990,(R Z7156 u40 40),Z990,Z990⟩,(R u113 Z2531 113),Z3465,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,Z7331,Z1153,Z1153⟩,(R u113 Z2621 113),Z3579⟩,⟨⟨(R u86 Z281 86),Z6716,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7565 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2860,Z3842⟩,⟨⟨(R u15 Z518 15),Z6861,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z7793,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,(R u108 Z3105 108),(R Z4196 u84 84)⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z7073,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,Z2338,(R u63 Z3266 63),Z4736⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5220 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1259 u26 26),Z7421,(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2670,Z3639⟩,⟨⟨(R u79 Z344 79),Z6744,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1773,Z7604,Z1773,Z1773⟩,Z2912,Z3880⟩,⟨⟨(R Z588 u44 44),Z6893,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z2131,(R Z7820 u40 40),Z2131,Z2131⟩,(R u127 Z3152 127),Z4352⟩,⟨⟨(R u79 Z785 79),Z7098,(R u79 Z785 79),(R u79 Z785 79)⟩,(R u48 Z2361 48),Z3324,(R Z4772 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z5295 u84 84),Z160,Z160⟩,⟨Z1364,(R (R Z7490 u88 88) u94 94),Z1364,Z1364⟩,(R u113 Z2733 113),Z3735⟩,⟨⟨(R Z403 u88 88),(R Z6794 u88 88),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u38 Z1879 38),Z7630,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R Z2987 u26 26),(R Z4012 u100 100)⟩,⟨⟨(R u15 Z633 15),Z6970,(R u15 Z633 15),(R u15 Z633 15)⟩,Z2169,Z3196,Z4496⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z7127 u94 94),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R u127 (R u79 Z2446 79) 127),Z3417,Z4836⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5652,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z7532 u40 40) u88 88),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R u63 Z2814 63),Z3773⟩,⟨⟨Z460,(R Z6822 u40 40),Z460,Z460⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z7709 u94 94),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u63 Z3037 63),Z4100⟩,⟨⟨Z694,(R Z7018 u40 40),Z694,Z694⟩,(R u108 Z2278 108),(R Z3229 u94 94),Z4656⟩,⟨⟨(R Z1048 u22 22),Z7161,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u113 Z2537 113),Z3505,(R Z4925 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5063 u84 84) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z7368,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u113 Z2632 113),Z3591⟩,⟨⟨(R u15 Z308 15),Z6722,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R (R Z7581 u40 40) u94 94),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,(R Z2884 u40 40),Z3858⟩,⟨⟨(R u79 Z545 79),(R Z6867 u40 40),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z2089,(R Z7799 u40 40),Z2089,Z2089⟩,(R u108 Z3113 108),(R Z4228 u84 84)⟩,⟨⟨(R u79 Z746 79),Z7078,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2344,(R u63 (R u48 Z3272 48) 63),Z4744⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5245 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1277,Z7458,Z1277,Z1277⟩,(R (R Z2695 u84 84) u114 114),Z3651⟩,⟨⟨Z359,Z6767,Z359,Z359⟩,⟨Z1808,Z7611,Z1808,Z1808⟩,(R u49 Z2932 49),Z3902⟩,⟨⟨(R u108 Z595 108),Z6900,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z2136,(R Z7831 u40 40),Z2136,Z2136⟩,(R u127 Z3164 127),(R Z4432 u100 100)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z7103,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,(R u38 Z2365 38),Z3341,(R Z4781 u84 84)⟩⟩,⟨⟨⟨Z165,(R Z5310 u84 84),Z165,Z165⟩,⟨(R Z1390 u95 95),(R Z7497 u88 88),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2745 113),Z3756⟩,⟨⟨(R u1 Z411 1),(R Z6805 u88 88),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1920 u102 102),(R Z7640 u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2991 u26 26),Z4032⟩,⟨⟨(R u79 Z656 79),(R Z6990 u94 94),(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z2187 u98 98),Z3201,(R Z4560 u100 100)⟩,⟨⟨Z976,Z7144,Z976,Z976⟩,(R u48 (R (R Z2477 u44 44) u47 47) 48),Z3437,(R Z4865 u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5771 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1453,(R Z7542 u88 88),Z1453,Z1453⟩,(R u63 Z2826 63),Z3797⟩,⟨⟨(R Z482 u26 26),(R Z6831 u94 94),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z2007,(R (R Z7715 u40 40) u94 94),Z2007,Z2007⟩,(R u127 Z3056 127),Z4120⟩,⟨⟨Z708,Z7023,Z708,Z708⟩,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R u63 Z3245 63),Z4676⟩,⟨⟨(R u86 Z1057 86),Z7169,(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u49 (R u34 Z2544 34) 49),Z3524,(R Z4936 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5099,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1192,(R Z7382 u40 40),Z1192,Z1192⟩,(R u113 Z2636 113),Z3598⟩,⟨⟨(R u15 Z320 15),Z6727,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7586 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2896,Z3864⟩,⟨⟨(R u79 Z556 79),Z6879,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2107 u33 33),Z7804,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u108 Z3117 108),(R Z4248 u84 84)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z7082 u88 88),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,(R u48 Z2349 48),(R u127 Z3295 127),Z4750⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5256 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z7467,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,Z2700,Z3688⟩,⟨⟨(R Z377 u40 40),Z6784,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1815 u100 100),(R Z7616 u40 40),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2952 113),Z3950⟩,⟨⟨(R u108 Z606 108),(R Z6951 u88 88),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z2146,Z7841,Z2146,Z2146⟩,Z3177,Z4452⟩,⟨⟨Z917,Z7117,Z917,Z917⟩,Z2380,Z3357,Z4801⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z5444 u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1404,(R (R Z7505 u40 40) u88 88),Z1404,Z1404⟩,Z2764,Z3761⟩,⟨⟨(R u65 Z434 65),(R Z6811 u40 40),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z7683,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,(R u90 Z3004 90),Z4052⟩,⟨⟨Z671,Z7007,Z671,Z671⟩,(R (R Z2212 u44 44) u47 47),Z3211,(R Z4588 u100 100)⟩,⟨⟨Z980,Z7151,Z980,Z980⟩,(R u49 Z2515 49),Z3458,Z4901⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6125 u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z7548 u40 40) u88 88),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u127 Z2840 127),Z3814⟩,⟨⟨Z486,(R Z6836 u94 94),Z486,Z486⟩,⟨Z2027,(R Z7722 u94 94),Z2027,Z2027⟩,(R u127 Z3063 127),Z4144⟩,⟨⟨(R Z720 u94 94),Z7034,(R Z720 u94 94),(R Z720 u94 94)⟩,Z2313,(R u127 Z3250 127),Z4700⟩,⟨⟨(R u86 Z1112 86),Z7305,(R u86 Z1112 86),(R u86 Z1112 86)⟩,Z2594,Z3547,Z4988⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17975 ok17975)
