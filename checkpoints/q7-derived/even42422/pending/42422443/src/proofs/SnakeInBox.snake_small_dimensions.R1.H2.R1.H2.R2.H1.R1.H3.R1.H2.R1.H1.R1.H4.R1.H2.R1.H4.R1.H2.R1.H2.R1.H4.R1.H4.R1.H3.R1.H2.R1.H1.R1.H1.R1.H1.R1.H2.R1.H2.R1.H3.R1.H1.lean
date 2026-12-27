import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s33355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 57349) (lf 57349)) (node (lf 221207) (lf 109961632350236) (lf 221207) (lf 221207)) (node (lf 118210990497927) (lf 74773770403848) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 120957285662756) (lf 7852630117) (lf 7852630117))) (node (node (lf 40133852209157) (lf 3440993) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727649128487) (lf 14630469684) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929432590) (lf 9002677717688710758412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 909828284765110320) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175837705) (lf 13087653934) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 9298276015816687157320) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 990868890815528972) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 9002857885863061717048) (lf 8389615707) (lf 8389615707))) (node (node (lf 13745439023113) (lf 116557896908816) (lf 13745439023113) (lf 13745439023113)) (node (lf 32439015923739) (lf 115455701016658) (lf 32439015923739) (lf 32439015923739)) (node (lf 105181121531399715726983196) (lf 9002947938064399990804) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050849) (lf 8117513256112264724548) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 2214830097) (lf 8265105201110486532124) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874309) (lf 8117414143935113560072) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 6789203551122010554406) (lf 16040911047) (lf 16040911047))) (node (node (lf 900812293645844612) (lf 3195245) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716168335497) (lf 119858981978166) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 7231889365801174908940) (lf 5436465169) (lf 5436465169)) (node (lf 112434676543674628493180980) (lf 13153894448) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936836693155233932) (lf 13826023502) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33538930286613) (lf 882780300131205128) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269653364932) (lf 738671709997269012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329235005) (lf 9002920936257845018680) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 900805692213133336) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 630578721601978376) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 747687701318516772) (lf 794719) (lf 794719)) (node (lf 3416479) (lf 115462009143366) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 117659019165736) (lf 1466531) (lf 1466531)) (node (lf 6107553867) (lf 909801898767892488) (lf 6107553867) (lf 6107553867)) (node (lf 7181262891) (lf 936839989206581286) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 12550758539) (lf 117661166649416) (lf 12550758539) (lf 12550758539)) (node (lf 15101206673) (lf 8117396131735627300876) (lf 15101206673) (lf 15101206673)) (node (lf 8121147495) (lf 114356457701424) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 756683904919994384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 11006631972) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 6789203541226405904404) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975676) (lf 7748515319844572790844) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51131384569869) (lf 13422362648) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 666607518889443336) (lf 1564859) (lf 1564859)) (node (lf 1153045214564942032) (lf 11006246948) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408153) (lf 134153975529546) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 4764803079) (lf 4764803079)) (node (lf 127005338443943) (lf 117659421818926) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315480589) (lf 74774039298056) (lf 7315480589) (lf 7315480589)) (node (lf 16040943823) (lf 846770195682263082) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 13087408144) (lf 5301739535) (lf 5301739535)) (node (lf 91277957943849737030778894) (lf 136353804124246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410953375891) (lf 7453376395475658784780) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393833) (lf 9002839868166017318962) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 116558702747794) (lf 9150287701274697891856) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136309) (lf 891820484734795844) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 7748515297854340235284) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 990895279094595644) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638221) (lf 1135043453861691416) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377182341) (lf 91268592222216) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 103365099356196) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 1098993765584797778) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 90119) (lf 3211569) (lf 90119) (lf 90119)) (node (lf 86441664369572614215221262) (lf 119857237147676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 9002812823478508863496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564517) (lf 990882084955062308) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 954873077803057204) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405666967751) (lf 6567779557548658819084) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880243) (lf 101162317971504) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 1597492) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1089971177395601554) (lf 8265123246295321624660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726246480931749908) (lf 738671705970737172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980599019) (lf 107764488110136) (lf 16980599019) (lf 16980599019))) (node (node (lf 84626873552489231146975240) (lf 136349106503696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399648939) (lf 852063) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766869) (lf 9002956945263654748180) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162371) (lf 13154189380) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 6509830161) (lf 9298275991627431346204) (lf 6509830161) (lf 6509830161)) (node (lf 12101424440460528091144) (lf 7748515291257270468616) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15503777959) (lf 9002839861568947552294) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3178869) (lf 2885787659) (lf 2885787659)) (node (lf 92919873962120) (lf 8265042165009354391606) (lf 92919873962120) (lf 92919873962120)) (node (lf 5436416017) (lf 801717702841729036) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028069) (lf 1098986069003108400) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 14631067738) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 74773770788872) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 93468420816916) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852675792889672658288700) (lf 115461069619256) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 1134992876326060056) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 6272559592575707807752) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 91270471270436) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 134153707094086) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3424585) (lf 11074084997) (lf 11074084997)) (node (lf 10773348921001831055364) (lf 138549740404776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173398212802) (lf 9002947931467330224136) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 11140956198) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946263563) (lf 3506557) (lf 1946263563) (lf 1946263563)) (node (lf 11476967565) (lf 138551887888456) (lf 11476967565) (lf 11476967565)) (node (lf 63227757748243) (lf 7231970430594467725324) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986667575) (lf 14764703792) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 9663873040) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 11140849702) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 801722104512135188) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 9002893916859104002108) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 14630469656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 6567779555349635563528) (lf 581699) (lf 581699)) (node (lf 1153045214564843680) (lf 1098968476816900132) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522841) (lf 115462680232016) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 138550143057966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315628113) (lf 6272559594774731063308) (lf 7315628113) (lf 7315628113)) (node (lf 16040714415) (lf 11409358890) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 92369915805720) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260774) (lf 138553095848026) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 8117477196528920117260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872496543863466164280) (lf 107764085456946) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 9150341744470226436112) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 990899676537126980) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241869853) (lf 882786898073387028) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 8117459212916736180292) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 7822176177757792567324) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 7453250292487068925960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 107763145932836) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 884840) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 1106053) (lf 1106053)) (node (lf 1269911) (lf 7600959364060951412764) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 101164197019656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369543845) (lf 765703199339659302) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454791) (lf 3342691) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999397) (lf 1135017065582231604) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297862) (lf 7453223273088327909388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 12616958000) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059469) (lf 12482723875) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864371) (lf 9298276023513268551766) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330785941) (lf 7231862348601457147924) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315707) (lf 9002893914660080746552) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345598984) (lf 9150539902853831098384) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393259) (lf 6051162634893771505672) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890928797) (lf 134150351650836) (lf 123709890928797) (lf 123709890928797)) (node (lf 3227907) (lf 990899677409542212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 123156108116112) (lf 11274715176) (lf 123156108116112) (lf 123156108116112)) (node (lf 114912455614601) (lf 882780301003620360) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 7674728331454972461094) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 32438747488267) (lf 116560715481146) (lf 32438747488267) (lf 32438747488267)) (node (lf 14027448521) (lf 9395634188) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618513108) (lf 1098987168514752560) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10403094675) (lf 15033172035) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 828743701672427540) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 882786895388868628) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245789) (lf 12348915768) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8043618171440365453450) (lf 981877083783626776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 6936642379230459625480) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 6789167521225479897124) (lf 1843297) (lf 1843297)) (node (lf 3408145) (lf 7748569370736682729546) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 15369314469) (lf 9298167911833444024360) (lf 15369314469) (lf 15369314469)) (node (lf 5436432453) (lf 945830695786921992) (lf 5436432453) (lf 5436432453)) (node (lf 8389501029) (lf 11408900138) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731940491) (lf 3408255) (lf 9731940491) (lf 9731940491)) (node (lf 12617859236) (lf 123159127523406) (lf 12617859236) (lf 12617859236)) (node (lf 102158438020455122562727954) (lf 846753703007846412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 120953259130928) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801155093) (lf 1116971880478343184) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 778288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 828743702276407316) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 909830486070214716) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186389) (lf 954873077803057176) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 90169080578056) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 97867541135396) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 990906274479308880) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 9150539919346505515054) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241689613) (lf 6936642381429482881036) (lf 6241689613) (lf 6241689613)) (node (lf 17181819088) (lf 93465736970282) (lf 17181819088) (lf 17181819088))) (node (node (lf 13892706443) (lf 1597464) (lf 13892706443) (lf 13892706443)) (node (lf 1369121227842846736) (lf 8265069196502723313736) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 51132995625029) (lf 8117504218126684389388) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283577) (lf 11946229810) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838675991) (lf 900799095143563280) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297257) (lf 13288333382) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555767837) (lf 891794097328144404) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 111063828348996) (lf 1958079) (lf 1958079))) (node (node (lf 8117288054694580748428) (lf 95667980976156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834057990151) (lf 9002776794681489833992) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 7453376408669798318116) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 1098999263142936668) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 1237135) (lf 8265042150715703230492) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 9002839845076273135624) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 11140464678) (lf 7986815079) (lf 7986815079))) (node (node (lf 110512261177481) (lf 3260777) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128457) (lf 1135026961187029044) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 7231871351402665394188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 1098981670956531760) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114909770817677) (lf 13422362659) (lf 114909770817677) (lf 114909770817677)) (node (lf 29140480991253) (lf 9298276029010826690656) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 7748371182666264117268) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072701) (lf 7674755362948341383224) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 9298140877041540218896) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 7305541231908302716936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008927827197329564) (lf 81371109064724) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293443) (lf 1098986069003436100) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 102265856147496) (lf 417827) (lf 417827)) (node (lf 110514207752328) (lf 891787500258377736) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282196222757233557544) (lf 108862791794726) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 138550948364346) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14027448465) (lf 97865930522636) (lf 14027448465) (lf 14027448465)) (node (lf 1135041812513980628) (lf 111057922768944) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161207443) (lf 16912769148) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 9932890132) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553951382) (lf 990873288056373268) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719037) (lf 101162318364728) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18143888187405) (lf 426008) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150198940) (lf 7748299118475156291592) (lf 138551150198940) (lf 138551150198940)) (node (lf 106390194929471084095471648) (lf 828752495148138532) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277077) (lf 115462277578826) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3490127) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 102266258800686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480645) (lf 134149546344456) (lf 7315480645) (lf 7315480645)) (node (lf 1958123) (lf 101166478721066) (lf 1958123) (lf 1958123))) (node (node (lf 10537246853) (lf 878287698908119056) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 8117450174931155845132) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781943) (lf 134148204068912) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 702640710196887568) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 12819300408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 103364025614356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 120958896275516) (lf 974943) (lf 974943))) (node (node (lf 121508719730843) (lf 1008926169741606936) (lf 121508719730843) (lf 121508719730843)) (node (lf 5704851525) (lf 9002749773083725561864) (lf 5704851525) (lf 5704851525)) (node (lf 106994141370981130044981282) (lf 101166076067876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 14093746258) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3293533) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 13422362676) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 81373255860236) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 936846584397054000) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 1008913529384468508) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 92484965266054652776169490) (lf 8043744296414825070664) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 46734814781461) (lf 120955675049996) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477880) (lf 7453331383668640809016) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 990902975072010314) (lf 136351858475176) (lf 136351858475176)) (node (lf 8389369941) (lf 909808495837659156) (lf 8389369941) (lf 8389369941)) (node (lf 8658067553) (lf 114362363281476) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615890572) (lf 1008892084880834588) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217785703672605851654) (lf 882780298319101960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 111061680865316) (lf 7315726437) (lf 7315726437)) (lf 3162411))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 90117) (lf 90117)) (node (lf 221199) (lf 113260167282716) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 74774038839304) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 11006705700) (lf 7315693637) (lf 7315693637))) (node (node (lf 22541666230281) (lf 3473761) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174537) (lf 15033172020) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300615) (lf 6125057699778824273932) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662547) (lf 12348489776) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 426019) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 8043744299713359953998) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 990868891083964428) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 7305793459875714990136) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759301641) (lf 117657408552976) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558541550665770) (lf 115455969452114) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890978005) (lf 115458653700116) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105593) (lf 945863680867319876) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1204363) (lf 3506487) (lf 1204363) (lf 1204363)) (node (lf 6509830173) (lf 9298140883638609985564) (lf 6509830173) (lf 6509830173)) (node (lf 44535120437257) (lf 846751503984590856) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 7231952430489609371686) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812294115631238) (lf 3244397) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 101716168319113) (lf 123157516910646) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412361) (lf 93467883945996) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104933028083) (lf 990899676335603760) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155217544) (lf 14228676692) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64325524332597) (lf 891787499385962504) (lf 64325524332597) (lf 64325524332597)) (node (lf 990909030104334484) (lf 9002749779680795328532) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68726792364093) (lf 114361557975096) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 981870486713761816) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 630578721870413832) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 6789149506826970382372) (lf 778331) (lf 778331)) (node (lf 3383707) (lf 120959567364166) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 119858042454056) (lf 1351717) (lf 1351717)) (node (lf 5302214667) (lf 9002920909869565952008) (lf 5302214667) (lf 5302214667)) (node (lf 16040943819) (lf 115459861659686) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772115115) (lf 119860189937736) (lf 15772115115) (lf 15772115115)) (node (lf 1008921229322158224) (lf 828739304229896204) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147479) (lf 14093533232) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 783705503086870544) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 990882084351082532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 6936777493816350752788) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606779068) (lf 107764756545596) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85835946946058649289785356) (lf 13825064984) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 9002677715489687502856) (lf 1564855) (lf 1564855)) (node (lf 1013431976714698912) (lf 990882084149395492) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424537) (lf 990902975944425546) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 4765048839) (lf 4765048839)) (node (lf 100616656707719) (lf 119858445107246) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241787973) (lf 1098953083654569992) (lf 6241787973) (lf 6241787973)) (node (lf 16040943791) (lf 107763548586026) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239495) (lf 963859940119330832) (lf 3154239495) (lf 3154239495)) (node (lf 96218744414351) (lf 138552827412566) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 108861046964236) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 103366038880306) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116558232961156) (lf 9297861653864642740240) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772715033) (lf 909834883244310596) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555816989) (lf 107762072190996) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 990895279363031100) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 756690502795198492) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276696404162) (lf 747672311913824264) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876131) (lf 9002857874867945439268) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 14764802140) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 155655) (lf 155655)) (node (lf 1319067) (lf 123155772080156) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 6936804508817045258248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6778560549) (lf 990882085223497764) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869319544422404) (lf 3162467) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 963880277192015924) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858267791) (lf 6789140486433576091660) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315731) (lf 1098979471933243440) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 116553870114851) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376418857106) (lf 9298140914424935563348) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12544308438262509764628) (lf 6567779561946705330196) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980599003) (lf 8117450199120411656248) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330320810210796666888) (lf 138548129792016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399648923) (lf 884831) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733455517) (lf 120956211920916) (lf 121510733455517) (lf 121510733455517)) (node (lf 3187075) (lf 13154222148) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 95668786282536) (lf 10805813393) (lf 10805813393)) (node (lf 12101532530700077006856) (lf 107761266884616) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1108016365720617126) (lf 103365233573926) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5033287691) (lf 3195253) (lf 5033287691) (lf 5033287691)) (node (lf 101166412513416) (lf 8265123229802647207990) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510223377) (lf 828739301008605196) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028053) (lf 945864778902454320) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570207763) (lf 14631329882) (lf 5570207763) (lf 5570207763)) (node (lf 33538661720085) (lf 9396019212) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 801722100888240148) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 945857083797553208) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 11274616856) (lf 12550627467) (lf 12550627467)) (node (lf 1423171021246464028) (lf 666607514862911496) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1827035) (lf 8117315080136474017828) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 990900776921169990) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 7822320299542938452008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 981897982089117834) (lf 115457848393736) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 134151559610406) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140957189) (lf 3539325) (lf 1140957189) (lf 1140957189)) (node (lf 12684976269) (lf 116562057658446) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020456222141603906) (lf 7453331359479384997900) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 852016) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004497941) (lf 900799095143333904) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 11409285162) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 6936804515414115024916) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 108864268189756) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663780156267462668) (lf 15033171992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 6789140484234552836104) (lf 614467) (lf 614467)) (node (lf 843877) (lf 7305712384087305895972) (lf 843877) (lf 843877)) (node (lf 3244315) (lf 13959495760) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 8265042160611307880494) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241787917) (lf 666609713886167052) (lf 6241787917) (lf 6241787917)) (node (lf 17181819088) (lf 11409391658) (lf 17181819088) (lf 17181819088))) (node (node (lf 11745239183) (lf 286744) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260750) (lf 136354475212896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206032956583854226) (lf 909804097522712588) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417144) (lf 9002902918560800620594) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677910035) (lf 783705503489703952) (lf 1677910035) (lf 1677910035)) (node (lf 66524279119913) (lf 107759119622212) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605853) (lf 9002893894868871446548) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 9002902928456405270596) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730837) (lf 8043537106642709839900) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026937276495052932) (lf 93467615510536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 8117450188125295378468) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 16375513192) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 1138821) (lf 1138821)) (node (lf 1269903) (lf 7822320292945868685340) (lf 1269903) (lf 1269903)) (node (lf 1646665) (lf 8117396129536604045320) (lf 1646665) (lf 1646665)) (node (lf 134155788124324) (lf 801731996492890150) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 110512261111943) (lf 3178857) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112224777) (lf 1008922871206674484) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 90169349013516) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 990895278289027120) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 12483584058) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661834789) (lf 9150593986731289870426) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470319301) (lf 7305649324896429572116) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846250203) (lf 108863999754296) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345582600) (lf 9298113855443775946768) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 102816351084699) (lf 6789032397843495747592) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 990873288862040084) (lf 139103322218653) (lf 139103322218653)) (node (lf 3252619) (lf 9003002007648207601732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 900812289283096616) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 9002893888271801679880) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 107763280150566) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 10994520702000933650442) (lf 119859250413626) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912858284177) (lf 990868890009862156) (lf 114912858284177) (lf 114912858284177)) (node (lf 1135043461982863588) (lf 936859778536783920) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 891794096455729172) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 891794094777827348) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245757) (lf 134152767569976) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 1008898681950502936) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 7231790284410349322248) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450695248) (lf 93469494558756) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3440913) (lf 114362765934666) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 11074183301) (lf 11074183301)) (node (lf 1026913085091496068) (lf 11677368366) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7315529803) (lf 120955406614536) (lf 7315529803) (lf 7315529803)) (node (lf 1639378441399517284) (lf 93465736511530) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537246859) (lf 3473791) (lf 10537246859) (lf 10537246859)) (node (lf 11409850508) (lf 136353267253326) (lf 11409850508) (lf 11409850508)) (node (lf 102158438020456222074355730) (lf 7453367388276404027404) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 120953527566384) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 1134986279256260624) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 11946156082) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 828743702544842772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 115461338054716) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 1008916274136809496) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 8117306057544056471560) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 801730900605157412) (lf 843811) (lf 843811)) (node (lf 3473693) (lf 114356457898064) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 13355901063) (lf 13355901063)) (node (lf 1384489) (lf 9150593962542034059310) (lf 1384489) (lf 1384489)) (node (lf 7315431437) (lf 7231790286609372577804) (lf 7315431437) (lf 7315431437)) (node (lf 17181819088) (lf 828760191729549360) (lf 17181819088) (lf 17181819088))) (node (node (lf 11745222791) (lf 756694358065217564) (lf 11745222791) (lf 11745222791)) (node (lf 167129056083984) (lf 8265096218100487585864) (lf 167129056083984) (lf 167129056083984)) (node (lf 64327672045651) (lf 936825695555420172) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200477940) (lf 134152364916786) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5838921751) (lf 954842291477315600) (lf 5838921751) (lf 5838921751)) (node (lf 12416630952) (lf 108858631249990) (lf 12416630952) (lf 12416630952)) (node (lf 8389402717) (lf 9002902902068126203924) (lf 8389402717) (lf 8389402717)) (node (lf 9445859000902036996286) (lf 8117477227315245695044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615939732) (lf 10469408796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687883271) (lf 801715503818473480) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990819) (lf 108862657576996) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 134148204101736) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 8191210140627507527822) (lf 8265096193911231774748) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729796874311) (lf 7305757404690416893960) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 91266444820518) (lf 7047274567) (lf 7047274567))) (node (node (lf 756683911430455428) (lf 3309929) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57728185999369) (lf 1135030259721961524) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712209) (lf 91268860657676) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 891820483057057840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114909770817673) (lf 13422362691) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987412517) (lf 666607518017028104) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 90169885884436) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727732084845) (lf 111063023042616) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 9298167898639304491024) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 7453115184498247565320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232520860) (lf 1098959680724336660) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3318163) (lf 111063962566726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 109962437656616) (lf 1351843) (lf 1351843)) (node (lf 114362699792520) (lf 9002902895471056437256) (lf 114362699792520) (lf 114362699792520)) (node (lf 1925227) (lf 8117459196424061763622) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 12550791339) (lf 9150593969139103825978) (lf 12550791339) (lf 12550791339)) (node (lf 15101206729) (lf 7231952416195958210572) (lf 15101206729) (lf 15101206729)) (node (lf 1135043461982748884) (lf 13959299120) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 882795693293994020) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 81370840170516) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224522429) (lf 1098979471933636664) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 33537050976269) (lf 109955995041816) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 81372987424776) (lf 516155) (lf 516155)) (node (lf 12987084341976450596896) (lf 882795691481890852) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293461) (lf 120959835799626) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3162451) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 109962840309806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5033730061) (lf 990866691792273416) (lf 5033730061) (lf 5033730061)) (node (lf 1958119) (lf 828755796904312874) (lf 1958119) (lf 1958119))) (node (node (lf 702640716170477700) (lf 756694357259911184) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941189349415) (lf 138552693194836) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361361107) (lf 882782499758440460) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577650871) (lf 134148204101680) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 85771570872336) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 12348809272) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 846758101054357524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 12617318460) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 1135026961187029016) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 6789149491433807593480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 828752498369429540) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 134154512400466) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241189) (lf 13825065012) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556295) (lf 8117234002149041668108) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 1098976173398310960) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 11275624488) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 8265105225299742343240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 9396092940) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200461496) (lf 103366441533496) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14429642887) (lf 102264245534736) (lf 14429642887) (lf 14429642887)) (node (lf 16644513960) (lf 13959422032) (lf 16644513960) (lf 16644513960)) (node (lf 6241820701) (lf 9002920916466635718676) (lf 6241820701) (lf 6241820701)) (node (lf 8658034785) (lf 8117504248913009967172) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 1134992876326256668) (lf 270363) (lf 270363)) (node (lf 98531217821732469624815622) (lf 936823494652854280) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 8117477209723059650596) (lf 7852597349) (lf 7852597349)) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 155653) (lf 155653)) (node (lf 188431) (lf 116558702215196) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 1098953083654111240) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693605) (lf 11006738468) (lf 7315693605) (lf 7315693605))) (node (node (lf 40133852274697) (lf 3490145) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999399) (lf 16643981364) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967755) (lf 6272631652368769122316) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 990893079265738800) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398541) (lf 1335348) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213598867) (lf 8265105228598277226574) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544200348022960848916) (lf 76973062553612) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8255135803) (lf 7453367412465659838520) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143619751945) (lf 119856431841296) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 14764728412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 8117513229723985657876) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018081) (lf 9002956971651933814852) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335435) (lf 3522871) (lf 1335435) (lf 1335435)) (node (lf 2214797329) (lf 9150593952646429409308) (lf 2214797329) (lf 2214797329)) (node (lf 57729259970569) (lf 9002857859474782650376) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 101166210285606) (lf 16577781959) (lf 16577781959))) (node (node (lf 900812294115631236) (lf 3285391) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 828755251310133384) (lf 136351656640566) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523123217) (lf 765688909446594572) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641320661) (lf 107759119401008) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1204243) (lf 14362632278) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 945830694914506760) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 747678905225494548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852675792889672658419804) (lf 8117504242315940200504) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 1008892084880637976) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 6051198663690790535176) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 6936723459416915230756) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 13288407110) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 10773132748219717271556) (lf 123156577386536) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107521035) (lf 114358336749576) (lf 6107521035) (lf 6107521035)) (node (lf 16040943787) (lf 120957419880486) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 123158724870216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 828739304498331660) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 115455969345584) (lf 8121147447) (lf 8121147447))) (node (node (lf 29138736029715) (lf 79168327057424) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123407757334) (lf 105014367158308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 7305712375291212873748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054572732) (lf 8117450201319434911804) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127537679366701088780) (lf 14227767320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 6125057697579801018376) (lf 1564847) (lf 1564847)) (node (lf 1153045214564941984) (lf 90166933192740) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473689) (lf 111057923014730) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 127005875314855) (lf 123156980039726) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315529797) (lf 1098953083654602760) (lf 7315529797) (lf 7315529797)) (node (lf 16040911055) (lf 882798992432857130) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 123159932829786) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 7674755338759085572108) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259515496) (lf 9002857882564526833714) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 954848892909928580) (lf 756683905725431824) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136297) (lf 936856481008582724) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869909) (lf 8117450179329202356244) (lf 6241869909) (lf 6241869909)) (node (lf 2105535) (lf 103361341620284) (lf 2105535) (lf 2105535))) (node (node (lf 121508719763613) (lf 92369446043676) (lf 121508719763613) (lf 121508719763613)) (node (lf 954873085387358340) (lf 747672312182259720) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925351) (lf 7453367401470543560740) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 14764834908) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 155659) (lf 155659)) (node (lf 1319063) (lf 136349911810076) (lf 1319063) (lf 1319063)) (node (lf 8486430125394151096454) (lf 7231952413996934955016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 90167202086948) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869320014209030) (lf 3260771) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 981894675969933364) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 6936714439023520940044) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 882808885621522480) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072136) (lf 12215148598) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8929061901273685835922) (lf 9298167936022699835476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 6789140490831622602772) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980598971) (lf 882806689014251576) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598996) (lf 7822320286348798918672) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393267) (lf 16375513183) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 9932963860) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195139) (lf 134153572876356) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3178813) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 7600842277067709333544) (lf 15100813469) (lf 15100813469)) (node (lf 114912455614661) (lf 8117450172732132589576) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755017) (lf 846767996659007526) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033385995) (lf 3277173) (lf 5033385995) (lf 5033385995)) (node (lf 101166412497032) (lf 109963645616186) (lf 101166412497032) (lf 101166412497032)) (node (lf 53331750363153) (lf 846753699786522636) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641205973) (lf 13288128560) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5570453523) (lf 15033172003) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299813) (lf 738671709124853780) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856248672278) (lf 828743699055116308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852565098911132447113276) (lf 120958627840056) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111115) (lf 900812289282998296) (lf 14698111115) (lf 14698111115)) (node (lf 11658900734477227950108) (lf 6567707497755597504520) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827031) (lf 747687705076613156) (lf 1827031) (lf 1827031)) (node (lf 3293453) (lf 9003002008747719229510) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3539273) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 8265096200508301541416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053955576127045770) (lf 8117513223126915891208) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1126030764498567338) (lf 990883184735125542) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1946296333) (lf 3359103) (lf 1946296333) (lf 1946296333)) (node (lf 12684927117) (lf 117661569302606) (lf 12684927117) (lf 12684927117)) (node (lf 102157552558725185994768402) (lf 103363488743436) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 884784) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 927820693310210064) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 107758515421232) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 7453313349478921994260) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 111063291478076) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736230924) (lf 16643981336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 7231862342004387381256) (lf 680003) (lf 680003)) (node (lf 942181) (lf 7453286336677250744356) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 13959528528) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 11208351879) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 8265069182209072152622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315529741) (lf 6567707499954620760076) (lf 7315529741) (lf 7315529741)) (node (lf 2097390) (lf 134151828045866) (lf 2097390) (lf 2097390))) (node (node (lf 13892722831) (lf 1335320) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664227982) (lf 138553498501216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 909804097791148044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710125199416) (lf 9002920932959310135346) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1677910023) (lf 95667175669776) (lf 1677910023) (lf 1677910023)) (node (lf 66524279119897) (lf 107759388057668) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321749) (lf 7453376399873705295892) (lf 6510321749) (lf 6510321749)) (node (lf 2023615) (lf 7674755369545411149892) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730829) (lf 9297915703657241051164) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 765686710423339016) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 882795693897973796) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 16375513196) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 1564827) (lf 7896107269240841109532) (lf 1564827) (lf 1564827)) (node (lf 44535120453701) (lf 828737105206640648) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 828753594659766310) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454789) (lf 3211625) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061833) (lf 1135023662652096564) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297806) (lf 738667311682322444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867093) (lf 103361072824368) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520417976457) (lf 12482797626) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538661834773) (lf 9298167939321234718810) (lf 33538661834773) (lf 33538661834773)) (node (lf 117112149942421) (lf 7453223277486374420500) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250171) (lf 891813888269008952) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 8265105194513416765456) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 6936606350433440595976) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053717661) (lf 990873289130475540) (lf 139103053717661) (lf 139103053717661)) (node (lf 3260675) (lf 107759388131396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 954855485616848936) (lf 319523) (lf 319523)) (node (lf 114362699792580) (lf 108860778528776) (lf 114362699792580) (lf 114362699792580)) (node (lf 108807751456828358694338600) (lf 882796793409601574) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380318601250) (lf 123157785346106) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15101206735) (lf 76973062094860) (lf 15101206735) (lf 15101206735)) (node (lf 1135043461982863572) (lf 13556596784) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161191059) (lf 16644333688) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 909808494965243924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 909808493555744788) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067049149) (lf 990893080071340088) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15944730714125) (lf 11677319192) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021021) (lf 7305577260705321746440) (lf 139100906021021) (lf 139100906021021)) (node (lf 12986944728738600452128) (lf 8117333094534983532580) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457297) (lf 8117504252211544850506) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 954858784151732270) (lf 1368103) (lf 1368103)) (node (lf 5436432397) (lf 9127657480) (lf 5436432397) (lf 5436432397)) (node (lf 1957999) (lf 6789203553321033809962) (lf 1957999) (lf 1957999))) (node (node (lf 9731940485) (lf 89619861536784) (lf 9731940485) (lf 9731940485)) (node (lf 12617859212) (lf 138552290541646) (lf 12617859212) (lf 12617859212)) (node (lf 120410953392339) (lf 7674728317161321299980) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880247) (lf 1098999263142838320) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840614172431630340) (lf 6198808649475800924176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 882806688410271800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 9002839851673342902292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 945859283089244220) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186381) (lf 981897974504865816) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 738665112659066888) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 6936804524210208047140) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 120960372670546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663461) (lf 12214255668) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315628045) (lf 7305577262904345001996) (lf 7315628045) (lf 7315628045)) (node (lf 2097360) (lf 882803388063301680) (lf 2097360) (lf 2097360))) (node (node (lf 13892706439) (lf 13087506460) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 9150539933640156676168) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 115458116829196) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 1098976173398753330) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159251) (lf 963849490866274320) (lf 12282159251) (lf 12282159251)) (node (lf 16644513974) (lf 945866978798223434) (lf 16644513974) (lf 16644513974)) (node (lf 6510321693) (lf 111060607123476) (lf 6510321693) (lf 6510321693)) (node (lf 2105473) (lf 909834884116725828) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939724) (lf 900805692213329948) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768226848834) (lf 828737101985349640) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8929278100447367282850) (lf 891802893421166628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 9150539909450900865052) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 7453331357280361742344) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 91266713255974) (lf 7047274535) (lf 7047274535))) (node (node (lf 900799099506311300) (lf 3342697) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716168335525) (lf 109963377180726) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436465225) (lf 747674510937079820) (lf 5436465225) (lf 5436465225)) (node (lf 112434676557187077582389332) (lf 909834881834975280) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 720655664502898824) (lf 13423370312) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987412501) (lf 738665112055087112) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206549) (lf 8117306064141126238228) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366109) (lf 8117477220718175928376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85232590957988797898440714) (lf 756690501989793816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150619963546) (lf 76974940848136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135028616763703452) (lf 1098959680724369428) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326211) (lf 8117477228414757322822) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 113260972589096) (lf 1368227) (lf 1368227)) (node (lf 114362699776136) (lf 111059801817096) (lf 114362699776136) (lf 114362699776136)) (node (lf 7315742795) (lf 909818391442309158) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 11745452171) (lf 113263120072776) (lf 11745452171) (lf 11745452171)) (node (lf 123709085524113) (lf 7453313345080875483148) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 990906273405468720) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1008916278633300040) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 909817291058266148) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 81371108605972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 1098979471933669432) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237020685) (lf 12214255640) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 8117233999950018412552) (lf 516151) (lf 516151)) (node (lf 141302345474257) (lf 891802890870849572) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326229) (lf 13556842570) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1006706695) (lf 3195219) (lf 1006706695) (lf 1006706695)) (node (lf 100617059377319) (lf 113261375242286) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315628107) (lf 990866692060708872) (lf 7315628107) (lf 7315628107)) (node (lf 1958095) (lf 9002839863767970807850) (lf 1958095) (lf 1958095))) (node (node (lf 1171471) (lf 783705504496336912) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 119861129461846) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410819158163) (lf 882782500026875916) (lf 120410819158163) (lf 120410819158163)) (node (lf 9150697582724241866934) (lf 6936804531906789441586) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85771907383428) (lf 7379400270195359711248) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813353) (lf 14966784056) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 9002857866071852417044) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 12617351228) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638229) (lf 1117015860944044056) (lf 103914654638229) (lf 103914654638229)) (node (lf 125908377215173) (lf 7231871349203642138632) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 828752498637864996) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 9003002015344788996178) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852209159) (lf 3375457) (lf 40133852209159) (lf 40133852209159)) (node (lf 31339370061863) (lf 14227767348) (lf 31339370061863) (lf 31339370061863)) (node (lf 100948774286038799349235726) (lf 666609717644263436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7718199347) (lf 846777889042399280) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854093) (lf 1116985077504344104) (lf 26939175854093) (lf 26939175854093)) (node (lf 92487031319405306755432466) (lf 8265123239698251857992) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045637) (lf 9396125708) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 846777891995222072) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 109960827043856) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 14093639762) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 114359142055956) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050873) (lf 936856481880997956) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 100066027552796) (lf 270359) (lf 270359)) (node (lf 98531217821735768159698950) (lf 9127198728) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 909817291930681380) (lf 7047258181) (lf 7047258181)) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3506479) (lf 286725) (lf 286725)) (node (lf 778263) (lf 117658213859356) (lf 778263) (lf 778263)) (node (lf 127007486173319) (lf 801715507710803976) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852564549) (lf 134151425392676) (lf 7852564549) (lf 7852564549))) (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 16912449588) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300559) (lf 738667307924226060) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880275) (lf 101162049536048) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398537) (lf 548916) (lf 44533509398537) (lf 44533509398537)) (node (lf 837769598262853778) (lf 9150593980134220103758) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544308438262509879316) (lf 1098955282677858316) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599027) (lf 7674728341350577111096) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759285257) (lf 123154966773776) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 852031) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977949) (lf 945837292588253204) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105569) (lf 120959433146436) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 6509830169) (lf 9298167905236374257692) (lf 6509830169) (lf 6509830169)) (node (lf 57729796874249) (lf 7453367386077380771848) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 828753597881057318) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 101166412513444) (lf 138550679928886) (lf 101166412513444) (lf 101166412513444)) (node (lf 53331750412305) (lf 765688909715030028) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664576213) (lf 107759387836464) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1812111379) (lf 14362894422) (lf 1812111379) (lf 1812111379)) (node (lf 64325255864357) (lf 9127583752) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 91269397528596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792889672658419772) (lf 936849884811231288) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 1116978477548142616) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 6124985639985762959368) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 7453232293481722200100) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 13288439878) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927599102173218) (lf 136350717116456) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 129207314800843) (lf 936823496532164616) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 11140923430) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140957195) (lf 3441021) (lf 1140957195) (lf 1140957195)) (node (lf 12684976293) (lf 136352864600136) (lf 12684976293) (lf 12684976293)) (node (lf 50033618231379) (lf 9002839847275296391180) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798679) (lf 1098993765584617520) (lf 7986798679) (lf 7986798679))) (node (node (lf 46730922074131) (lf 837748699420622864) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957927) (lf 882796792805621798) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 97866467393556) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609204125884) (lf 882808888305942588) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663781805736280084) (lf 14362001432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 738665108900970504) (lf 565315) (lf 565315)) (node (lf 9445746397716005126304) (lf 90167201628196) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490073) (lf 1098989367538319434) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 136351119769646) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436383245) (lf 6051198665889813790732) (lf 5436383245) (lf 5436383245)) (node (lf 16040911023) (lf 120957688315946) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 107212852920344) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 136354072559706) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8043744303020015894674) (lf 111060070252556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515448) (lf 7674728338052042227762) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558702747780) (lf 92368640737296) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279136281) (lf 13154115652) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369947) (lf 882786897804951572) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 108864805060676) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 7379454319987958022172) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026930679425286276) (lf 9002758780282980319240) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990887) (lf 7748515306650433257508) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 134155183489116) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 138548935098396) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 7305739390291907379208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 1098968476817358884) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869320014209028) (lf 3309923) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 1008916274136809524) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 7231862344203410636812) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 909830483788398640) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 13087719478) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 8265123247394833252438) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206611) (lf 6936714443421567451156) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315739) (lf 882806689282687032) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428896601853558792) (lf 9150485859658302554128) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399583387) (lf 5460866824533992112136) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218709) (lf 9932996628) (lf 139103322218709) (lf 139103322218709)) (node (lf 3219847) (lf 990899677141106756) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3244349) (lf 1089541) (lf 1089541)) (node (lf 15100813457) (lf 819747494782468136) (lf 15100813457) (lf 15100813457)) (node (lf 110514274869385) (lf 882780300735184904) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500754985) (lf 7453367402570055188518) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033517067) (lf 3309941) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 113262180548666) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 882782497342357516) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104664461525) (lf 990900775847247920) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 747678908379611156) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104422856248573974) (lf 846758097833033748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792886373586534460) (lf 12348883000) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373275) (lf 927833887449874456) (lf 14698373275) (lf 14698373275)) (node (lf 1423205656064065564) (lf 6789068426640514777096) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1827023) (lf 747687705345048612) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 108858899759174) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 11342749829) (lf 9298113868637915480104) (lf 11342749829) (lf 11342749829)) (node (lf 1053962173196812426) (lf 945830695518486536) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389501035) (lf 91266713714726) (lf 8389501035) (lf 8389501035))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103365502861452) (lf 119860592590926) (lf 103365502861452) (lf 103365502861452)) (node (lf 102158438002440724053245970) (lf 846753702739410956) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 16375513136) (lf 16712130775) (lf 16712130775))) (node (node (lf 29138736029701) (lf 981863889643962384) (lf 29138736029701) (lf 29138736029701)) (node (lf 100617327796375) (lf 115455096930352) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 101165002326036) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 8117477222917199183932) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 16912449560) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 7453223270889304653832) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 7674647265562168016932) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 134154378182736) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 9150512897748741242926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315628101) (lf 6789068428839538032652) (lf 7315628101) (lf 7315628101)) (node (lf 1949904) (lf 990885383489945642) (lf 1949904) (lf 1949904))) (node (node (lf 11745222795) (lf 548888) (lf 11745222795) (lf 11745222795)) (node (lf 26941189333009) (lf 138555109113976) (lf 26941189333009) (lf 26941189333009)) (node (lf 1744981) (lf 9002920912068589207564) (lf 1744981) (lf 1744981)) (node (lf 136905775554745) (lf 115460666966066) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 9664102416) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 945864779774967878) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057749) (lf 108861583835156) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 7748542345840383574084) (lf 1958111) (lf 1958111))) (node (node (lf 6936696433977169445004) (lf 783712100559470620) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834058006599) (lf 765686710691774472) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 882795694166409252) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 120953527664732) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 1826971) (lf 8043681221830785957916) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 828737105475076104) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 891803990382477350) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111941) (lf 3228009) (lf 110512261111941) (lf 110512261111941)) (node (lf 57728186064937) (lf 1008926169741606964) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125265038) (lf 738667311950757900) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867061) (lf 103361341259824) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697043081) (lf 13087752250) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299827) (lf 9298276025712291807322) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470319253) (lf 7674584206371291693076) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846119099) (lf 9002902921859335503928) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 8265123208911926280208) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 7231754255613330292744) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520916) (lf 9003001981259928535060) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3285391) (lf 1098986069003403332) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 100066832859176) (lf 352291) (lf 352291)) (node (lf 936859236700815496) (lf 8117459179931387346952) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196222757367775272) (lf 882796793678037030) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 136351925076026) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709085573265) (lf 1098955282677366796) (lf 123709085573265) (lf 123709085573265)) (node (lf 1117027414004498644) (lf 990902974870536240) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 945837291984273428) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 999917328870719638) (lf 9932505108) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224719069) (lf 990893080339775544) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537051025429) (lf 927837185984806936) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091037) (lf 7453151213295266594824) (lf 16980091037) (lf 16980091037)) (node (lf 12987084341976450695200) (lf 801730896981262372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178773) (lf 936859780415881290) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3457359) (lf 13221798021) (lf 13221798021)) (node (lf 30239724216359) (lf 100067235512366) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738821) (lf 9127690248) (lf 6241738821) (lf 6241738821)) (node (lf 7449731119) (lf 7231952432688632627242) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279629) (lf 107212047581200) (lf 10537279629) (lf 10537279629)) (node (lf 12617810060) (lf 123159530176596) (lf 12617810060) (lf 12617810060)) (node (lf 133605092925651) (lf 107761535320076) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781975) (lf 7248609328) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371454885892) (lf 6420169578360718196752) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 12348547128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 7231970434992514236436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 9002956967253887303740) (lf 974959) (lf 974959))) (node (node (lf 121506572230797) (lf 1117009263874179096) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 738665112927502344) (lf 1613893) (lf 1613893)) (node (lf 942115) (lf 7453313358275015016484) (lf 942115) (lf 942115)) (node (lf 3522845) (lf 14093713490) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 12482723892) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249052440094292082700) (lf 7453151215494289850380) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1990771) (lf 891810587452260400) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 900827138327379996) (lf 13892968591) (lf 13892968591)) (node (lf 32439284441139) (lf 9298113886230101524552) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 945832894541742092) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905708437688) (lf 7231970454783723536440) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429642899) (lf 1008885487811067920) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475176) (lf 13556768842) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057693) (lf 8117477200926966628372) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 9002920942854914785348) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414155484147122316) (lf 927827290380206108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98530627489893313900199942) (lf 846751500763267080) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 9002902910864219226148) (lf 1876069) (lf 1876069)) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 2214830105) (lf 9298113862040845713436) (lf 2214830105) (lf 2214830105)) (node (lf 57729259986953) (lf 103363220307976) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1098969576328527910) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454313395251101828) (lf 3178861) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 113261912113206) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223439) (lf 747674511205515276) (lf 6510223439) (lf 6510223439)) (node (lf 112434528969722038816768052) (lf 936856480001851440) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936828446616682632) (lf 13825761358) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 33538930286629) (lf 74773166424072) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470204565) (lf 738671709728833556) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329366077) (lf 909828287046959160) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 10469212184) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 8117197971152999383048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232471708) (lf 6272640672762163413028) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3350935) (lf 114362497499206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 116559507521576) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 909801898499457032) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 9002920926362240368678) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 3219847) (lf 13624369291) (lf 13624369291)) (node (lf 15772016811) (lf 116561655005256) (lf 15772016811) (lf 15772016811)) (node (lf 14027399313) (lf 101164465455116) (lf 14027399313) (lf 14027399313)) (node (lf 8121147507) (lf 114356189265968) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161436819) (lf 1008926176385433690) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258007) (lf 945846088077295652) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 1098959680723877908) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 7453367414664683094076) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569877) (lf 12482723864) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 666607518621007880) (lf 516143) (lf 516143)) (node (lf 123709890896033) (lf 909817289648767012) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375385) (lf 13556875338) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 2617319431) (lf 2617319431)) (node (lf 96218610196615) (lf 116559910174766) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241738765) (lf 9003001974662858768392) (lf 6241738765) (lf 6241738765)) (node (lf 1958063) (lf 103365502009386) (lf 1958063) (lf 1958063))) (node (node (lf 3154255887) (lf 10939924496) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943850287122137102) (lf 123159664394326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361377491) (lf 9002893890470824935436) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 101167015591986) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 8264843985735028801552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813337) (lf 12617244732) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321755) (lf 7453367392674450538516) (lf 6510321755) (lf 6510321755)) (node (lf 2105591) (lf 134153036005436) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 1135030259721961496) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907571875973) (lf 7453232278088559411208) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 9002839860469435924516) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 115455969525842) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 13745036271621) (lf 13745036271621)) (node (lf 26940786663433) (lf 14362001460) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 666609717912698892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 882806686598234160) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 11678277678) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619585683) (lf 9298167929425630068808) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 134149814779916) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615731) (lf 846777892263657528) (lf 8389615731) (lf 8389615731))) (node (node (lf 963870385950048390) (lf 113259361976336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 990907373118521426) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 936830093601931284) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 115461874925636) (lf 2105597) (lf 2105597))) (node (node (lf 778273) (lf 102265050841116) (lf 778273) (lf 778273)) (node (lf 127008023060679) (lf 990866690986606600) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 8117513238520078680100) (lf 7047258149) (lf 7047258149)) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p33355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c6c796844f0a7e151c79484f70cf21342003c5e10bb6104c20b840f1e25000e1248f3100063bec00386111e1200f41668cbe800f092479880031df6376401d8cbf000e0b2c72c4007849237640348e2504f63cc411a806b1e26186c02d8e8305b640bc81c400380d2389400182811d05000e2fb907f1e66016c0348e2500d63c4c30d801d0492422c72c908f1bb21844784841700061e2c4498632800718fc00182350bc6177c003508f8c7e000c11a907f1e6617dc2f185df04f60cb412387e30f16001e3f787f9101e096c15c800706760df41868edea11701a4712823520fe3ccc2fb908f1bb209ec1968f312116091a847c2490c223c2401e90a08493423c1248dd9213a396484f90a1859232fa84fd08f00d2389484a8f0908e63cc284ed08f00d2389484a8f0904923764798806b1e26186c02d907f1e6617dc84c863f046a0b3477d8e830e3e0a0416d865304b2409444f509b9162228a84cc473197d09260348e25046a17dc1245095846a17dc3088dd9049309ec124508f80d63c4c02d801d212a3c2484790978c223762847c05b00d63c4c3f1878b0fde01a471282350c3609ec12c908f1cb20b6c74150958fd61e6c41d87e30f1620fc30d83c920fe3ccc2fb85e10bbe105c1fd83db0a5613bc27b84e91e51423e798908b8bba178c0358f130c3601a471287e30f161fbc02d823504f6096416c82c504b60cec121888b0792019c032907f0bee17845ac8b5d2116104c20d8f23211e176431e8f1b089e06bc10d811b054e028a849c32d21231c7c350508f803a3ccc2f185df0cf642361848edea1171f943c7889500d63c4c844c61b0c6541fe798908b20fe183c6ec860d1e12010c2fb9088a117183478490831e6142268039087851a3a0a841c45908e63c6c05b8cbea0ff1f8c3c5883f0c1a3c241e38f2f0bc2177483f8d4f21061164237847308ca3c6c7968cbf1e4607a402680db022e3044226908588f2120c789861b00c20fe2841c60d1e123cbc2f185e10bb62d645ae84130842105c2128f231e263044035840d008e122c016903d0236027283fc7eb0f3620ec3068f0920fe420622c8f1aa0ff183478485e10bba420483f844ea103183c6ec860d1e12010c1e38f2f0bee17842ed83db08ca104c20b84251e463c4c608848300d6103283fc4f909fe41f283dd07b0a0213ec83ecf2d0a8e3ca283dc85f115a416c350871d1e5941e6198803f04660b2c8308efb0fd21c7c3cb88ad0d4141de79782330bee178c2f085df0bb62d645ae9061200e09346a78273052609ec196805502663044712830b06123bec034834f04da0e2c01680ef043607740ae50758db605f41aa50738a8e13aa838cc1102023a0a837c483081941b62ef8025004618343088f331bb200ec126831b06163b7a835c461197d41a63088dd920d2353c798802700260f9428d845d1e5941a6798863d0796183479985f7014e004c11983cf16ae2d6c01f833120d232fc05a8e5907ca13bc83087e30fd21e2c3cb87890ff21ee445682b908ba3cb428690591e52065c33c812b0d421c7c02e506988c23cc2833c01b002602723d1c01b0026045c04e47a18be2177c1f5405d82ae0554007821f02da07243e687cf0f461e843ec87c1041201740c850658d1a1c5c185506389f604ac0ab50618c120cc4126505f8db605f429c505d844608242db87d9119e21f282dc53f0a8e3ca41e686790256134282cc23309de14642868f331e520cc4095824d20af055c82ac7e920a722943dc41b9807608cc2778b5716b606f40dc81b51e5a14642868f331e520cc41e68679025609343f187e90f161e5c3c487f910b61ee4456800f056e13440aa86a102da038c380854520a3082443988c50fb5413e02883e6a09b0644375904b8f8e221c45d50498cba19c2823c65f05d9059e1de816f0d8a0d14375881b119e22ca0b0c70b0aad02960b3801502c1028e0528011014541162d485c8a0870f4c8214675a07a0572337c66f0ec219d2821c64b01821132820c6530b9e18ca81ec131025e086a7fed03d0fdd0bae1e282ea8e8f073c0ed80d3043604bc7fe47458e8a1d743a34ffd847a036c01681cf03b63ff224ac5af09291fde3cf87f6908b21ec422503f8f1620fa818c23b04a5001e0038005062e40c281ec8bd112540b61e7902ca07722f43fc5039800e000c31f82b6a06f1e5c42f50358c360fe2819c78f112940c61bf867b05f921063c78840a0530f3c3089028992b00d40188c94a05f409c12c47f1917e1fc2816c60d0a3e0faa173c3c505cd40ae1e79029885a0f9a813c7f1117e1fea812c8bd0fdd1ff645887fca047220c3dac8a70f6940860bb817b0059407e0bc81750059407638581a50aad406e03a826ea03304cc18446bb8122025401646b58d76177c35a5017a02e2a941ae8a46a02f0d841b58a36a02b40541b6836113794056552835f1399404e106821103e940468088f1f08e63c12808c46108b63c3a807c4731e7d1a762fd86e30d394036107821303e9402e20b8425186940261a38374a00f08cc1245005847a179c1808270a0071d943ae82c1073940063b2875d03460e6a7ffc06d1ffb01c410d4ffb853a0b5a7fcc05107d53fde026816497232e447fb8031006a319a7fbcb91174a00ec5c74b91806600e401f8b909feb3fd467e84711fc93fd6239846f19f1) (ReplayFast.packedGroup 6 0x1f3a383c7090e0e17d2136c23d04d93df605b844c9d6708f480d4cf39d8211647594cd599e63df466a8f6c99e73edc22d845919e53ede7db847319c94166385858d0e853f460cc854499ab118422c8cd49ef702dc2274cf18e1e136c2ab4b598b1a0edc3a24b5796ae3df42388cf296af11bc23a8cd4914733c47e884731ef5221644388848ff30f0438a87ef8cb21dca3dcc5a90b2217123d3c05507cd1e7e347813f061107e633f85f50d9a1ada0fbc1f7041607e23cbc5ff04951e4e30f806307f51e2e04486fb8fca173e45f87a680bb197c338400380063cba01ec04d02b9000e798800318220174712805f0c3a1e7c6ec8293046641fc2e7803d1e363ccc2fb85e30bbe401c3f1878b0fde222c12d9079067619ec82d908c80bb000c608879f1bb20a4c2e7803d1e3617dc798863d200e1f9c3c988a30ca6000c608879f1bb20a4c2e785f70df63cc480387e90f2e1ee43f1878b10b61fe43c4803d1e3618f4119907f1e66178c2f085db0e321c7438f8f2d1df6118465f805103da0b2c1568e59015e0adc02e82d908a60f942cf826d1e46006c25e80da912b06cc2ce405d89de08cc1e58b5716b61c7438f8f2d0a1a146c7948d4f0cf204ac82c8461066201740cc84d0907f01340f3815c8df71e7c83f86128def1bec3af86f68f3f3cc40018c110c223c242e7803d2101173e01b8035212e3c2201ec03d0bc217742e783c9079a3c4c7948f31089e11342a384831e5a11a4791478f8efe1cfa2e7c03d000630442fb85e10bba2d6478486111bb23cc4149844d20de32fc02890070fc61fb43c5879f10c620fc2e7906d1e45173e0018c11084e17842ee803d089e14fc83f8f330bee178c3f287e70f1e1e4c44a88a30c6618e42e785d10c3618747898e2500ea00b409284691e5a151c79484d10d2a194a837c293200e1f8c3c5883f20da11b4791506da10a120c20f8f12a0d321a446787be96b341fc799803d000630442128b59106a1e2c41f85e10bba113484290419e4611947984b598bee17842ee83db09fa13dc83e844e807b00f4798489f8526401a01ec03d0006304405b8cbf0062030472c82370046006c83f8f330bee17842ed86111bb23cc4149863f200e1f8c3c5888b08da3c8c23a8f2d113e3ca41e686790bb2186c789842d20dd227e2f085df0a1a41ca3cdd03f106906e622c8f308007000c7984007851a401a001c003000e3764308803da1063c22003c00320fe090c309800720d210cc2298f22800f41fc121861300063ccc2fb8f1b016e32fc01d80070ff21e2c3f19077205e0c6c76f400780063c6c05b8cbf0076030472c863f20fe090c3098233014e004c79985f70bc20ae41be906d0fd21e5c3dc846d08ea3c8c796843307ca13bc286851b1e52353c09583310372055a001d07f1e6617dc2f185e10bba000c01e8dd904661e6c0038f0900963cc4016889f1a9e00fc82d8b591c4a187484a87e30fd21e2c3cb888b208241e61e5863d0bb12d6683f8f330006178c2f0803d1bb21e6c0038f09009600b482d908716b141068208f1aa0b719e433d8f29027e3b7a5aec71d0a021a825acc03d1bb2227c6a7803f20fe3ccc001879b046617dc12587e30f16222c3fc87e90f2e178c2f080071e12012c0168f310bb62d745ac8e590c7e416c78d83cb015e176415b861b05b23c4c138842f081e0f9426c905ea0b717dc2f085dd208341ec2274b59807a376444f8d4f007e41fc79980030f3608cc2fb824b0fce1e4c45187e50f1e22540038f0900962d6483f8f33000600f46ec879b000e3c2465f889f1a9e00fc11985f704961f943c788090fc61e2c40785e30bc2012c01681250bba3a0c16b904105e20b64162837d07120bf476f50418096423a81cc43301392d66798907f1e6617dc2f09079059613bc77d83e50e3e104c820489f8006178c2f0907f1e6600f46ec879b000e3c24025802d024a08cc2fb85dd16b22d740998edf0cf640e412387e30fca1e2c3c7880f10120bf41be908b1cb20b1444f8e2505c6427481e8cbf022a076c06d489f8bba41fc7998003007a37643cd85e30bc2001c784804b005a04cc76f8125046619ec2fb8f312072091c3f1878b101e0bf41be908b1cb20b1416c81351e52227c3f784ef0c3a0964031905aa13b0b640258e8305e2423e07d8105013a10cc791508b807a3764119907f1e66000c2f185e10f36001c784804b005a04cc76f867b024a17dc7989039048e1f8c3c581351e52227c44584ef079a18fc2ec861b20b73c4c21783e4848f08cc1235039807a421c6ec502f846600ec126489f879a1f8c3f4878b0f2e216c45684d10d42424c29f87190e3a3bec796851b03d616723cdc5e30bc20cc418d8d4f1dbe011c099802c800f41fc79985e10bba227c3f1878b10b6001c0228047197e353c22d84710a063c6c796905b089d001e44f87eb0f3620ec01e8dd900860f1c001907f1e6617dc2f185e10bb600b40038d4f0a060f6c2098421082e3c8c789809d081a045c2418cbf08b63c6a003c1250fd61e6c41d87e30f16216c1e3907f1e6617dc09981351dbe3ca433d84f7099e0f6c2958006913f00f46ec8043046617dc843824a84930cb4126403d800641fc79985e30bc2012401681250c223c241e38f310bee17842ee8473197e0b341648efb1cb21c7c31f8653113e1e2c42d845908de)) (q (ReplayFast.packedGroup 6 0x96216fc3bf05bd0d061de834087070eec1c142e1877e0b82125c23304950ace11b82b2849b08cc12642fd84720bf2267c3cd099d0fde1e483f687f30f241fc43fd87920ff2265c3cd0995134e1e684d2899b0f3426645458b46151223fc5a708fd150e2d185428fb320cc3ec4825906620923e4c8330f91082644382088fab221c3ea4831910e21623e3c8870f8d003e418800e8fdb20c43f6479990f61e6243cc87b10f11eb643d87ac90c321ec4304857914e215a425c8a710952016453880490cf22e443348179172205a435c8b910d5212645c8848912323144614873918a21ca432c8c510c920a64628828902b231440a488b919e222a3cec8cf0f3921c6467887090d3233c4344851919e2142413c8cf104d206e467881a911f2294456419d91620672417c8b1105d202e458880a901322fc40447e1917a1f823c4c8bd0f11216e45e885a8eb7234c3ad488d91a21d6a445c8cd0eb5176644685d88fc3222c2ec47df912217623eec88f0bb108263ef82088fb31f8410447cb8fba08223cec7d9041106763e5819c801f1e7400747998f32003a3cac795001d1e463c8800e8f1b1e3400747898f12003a3e7c2230b4216e443f88c50f9e065c0e388c30e061ca443e88cf104e0c741c2424984661804124510380aa146c1f5438587760e121c3c3bb070d14b62d2852c8a5f1694297447d8b4e11f2240c5a7090113461e684d0a20316842db45b38b4216ca2dac5a10b6905862d581608b9316a42e450d1853e4342863c23d218d3fe61e78ff8a19b0f3c8664d1d87823472865c3d5219542563209094a0df0f4c837507387a641ca83ec68f20f93dee1e98f7aa05f181481747b9845a1ee2832c24120c93df61e98f7c8f270f243c947a180a21e823d3c3cf0f4d413e1e7904e99e316ac6785047878a411a80ec58d20390ba61e282e8893316bc24c43e9879e0fa21f3c3cf07cd154e2d5855287cb0f3c1f243eb879e0faa1f1c3cf07c5112e1e9844a88930f4c224501984824062249c5af092512462d78490892f16bc24b435387860d4a1abc3c306ad0d661e1835889cb0f54272439f87820e7a1ccc3c107310e5e1e0839684df08f4137426b847a09aa138c23d04e10c1e12083068613090418444ed87aa13b2273c3d509cd09a611e8268881f0f44207453d8b5a14f229dc5ad0a7514e62d6853886a30f0c1a8435587860d52186c24106190c2e120830a858b08fc162441187a21042206c3d1081910261e8840888170f44205444d87a61132227c3d3089d13ae1ea84ea8a6b16b429a45378b5a14da2e2c5a90b89156e2d5855a8aaf16ac2ab45558b5615522acc5ab0ab1170e2d485c28b8316a42e045c78b52171a874c3d121d143fe307907ea11f08ec847505f8b5a417a3cfc2410f3d41d61e19074a05b015481650fd831a43ee44087c391721f0a87cc13502c91f6e3ed8208a1ef01041ed508b82ae422c1ed50f58bce1aca437c88710dd207e45c881ea1e701b410d50f18cbe19b2877c1a303dd094e134826b0022176c12950ed8f7622ba875c06900ea10e2874c0750c521042873c0f301de00b21edc3c707b5400e0d59002a1cb439427d84f71ac543966c185031efd13a61ea84e89f070f1407590469f0313ec7c04de78a0613ec7c14d1981ce086a3ebc8330fad344668c8de71a2213d46f545bb8b4216ea871cc1f173a06ec5dd50e19f12363427f8fe2a1bf196c32c85f4a1bb220445bc8b9116d436e2d082230ae216da1b2c36513560d9c51b436586de0d944de4fdd9fba436c0df81c1171d436e5de81bb173d3f765d88b95037a3082677c45908e633ba7c9cd971f2613e47ee44e98d1e13a2867d0cf139943661ea83cf0a4d435e0d080d303dd3d5e3bf87409e9335747ab84f91e913b1e7548d3f09f23b1a274c13f09d143563bf87ef1bfe17d2869c439087a120c208439b87820e6a868c04900d2026a400c8311001433e52383631549433602b83eaa19704d427550c9803a026a863c06904dd37fe31386230ee50bee11c82fa9a3b1c341cd4d199bfe34642788d1c9bff13fc27c8dfe8fdf1dfc3f750c587aa13a2861c08b2183226c3d5c87b0f5542fe06f82dea17b176412d87f711210e761e0839ca1770f04386839ca173068c0fa50b78eee42d634b8728a16708ac06b812085db0f1417650b1846e02a415950af85d2198e33386630be942b611b80a90571172625d87870b9142ae21e843909121042854d0a91f12107c7b350a9884a10647d250a3a146429466c84591a05429685190a508ae3372853c4250bfa0f6a852c45d214733b4674846f19a5405680a90a314ea0d9c54250a3a02a26e2850c05302b9427e1e086810d0a0e7a84ec45f08b63e4284bc3c10d021a141cc5095846e02bc15c483b90f620ea847c61100ae094a846c60f0d651eee43d87ba90bf1824119885f10b6229445e87e91152092c1b7869ea11720f43dec8310f79421e237847117453ace3148eb2a10b054c0e3474781ae034c3a3806d0059420e81d87e2a10302bc15b480f857a0afc2274123917a203a08fc123041e047a83fc23b00a6094a83ec13f09d90d0e1de8342a0f7173c41b507987a201bc07b8410a0ef00b480f830306a941ce05b844aa0df06940d0844aa0db16b4810802d033e086a401c8cf1005416e2d085b9038a406e43f8fb7918a) (ReplayFast.packedGroup 6 0x496e20f861b00c20fea82ac03f02aa415412552598eca1db437c45178a2e495e09a8162a4ab223c3f4525394620d8c4dc525187860dca927c049249b183c8185045896a411224bc4b9092d492e1dd87031115492653c83a5155920f641e9006a48f179c2069242a48b08fc11e82e8a487138c29e52418f0619b28bcc68d22f148fe4b784ab150548f6381872aa36700b487391b2848b00fc122523b819a08840e452398c1a413a91bc787221948d63af853aa2f703948bd523388e6358a918c75f0ed619b2917c6c302e214ba8e1c5610e021de411191690752470a916c22901c2473c2dd44378d8605c43bd8227031a1efc3e18869110214bc2dd83ed093610da915c1af0e2e155a8e2c779238948a61138085095a4632913c0e701d200b2912c59124471e1488452218db20d627dac55f0882127c7da521f8452129c8cd521d845212b42dd521b8aee072290cc1710d8614b290bc7ed0fbd485676b8c6105163832909c28f1b89484630583daa41f42bc3974bcb9796483c6ed828b1d0d483e14c82931b712f2e5fa8c15051a2f2a906d1fd005920962dd9207104a2222905d0210a75482611181990ac6445688a91009f870d9c7e1520786ce05bc3628344a40b143c2ad520382fa14f24d4c561135148061138190a3ff1b0c3734fc382de47ba7b9d0a3115a3dcc2398fc2a3fb04f409c821aa3f713742cd51f982e247ba8fbcfbf19fa116c7c54a238ae615d42af8a22a3eb10cc02580a0a3e7135429a4ff59fea3e1a8f8c4332315287e2b985750ada287a8f7c77b22af089c8ab51ed8782068c10d51eb83460e728f4c989094e2b4a85dc3b52175479e0d18d1ca3cb1a1435b480f819a088425591692046042a130c66921a603dc176880f04be09842078498a3c703cc13382ec8313135429c40fd832e0eec11091e3038603f408087cb0f8606228f1c7d10f9a1f0c3ce80ff0311478602f825aa3bf08641ac51dd810a06428edc611220547660a5821f038d475e0c887c71045475618d8c04944b15cc2bf8a24a0cb0c2c832868f0aad474e023809ca3a305d41a851cf88fe473642b8882a3970ec485c51c982660c1a8e3c17d0a75471688091c3a15e1ca2537c0e101be29ba8e0d0af0b7146fe87382eca37b0f541e98554a3771a1429051b9803a05728dbc69b02a6365a8aed15d10a946d646685f4a35f1d7c3b091aea2a7454c084506180be187483047cf8aee1f3a8d9c2bd05d546c61dd88270f3a0e140b482f506a946be12e82ed04320d5a869c0f721a546b63cc87fea35701e412a82aa8b8708b42e151a98e2a0b0c1ce51a7808e41dc01651a5a0ee026a8d1d0af2201462e02583e4a1b7088c0a6918b21b546860998162a33f06bc1cd4cf399e63a7a8cec5dd0bda1ada8c9c2c123250436041810ca33703840855199907a0f6a8cbc7870ce544a63c09128a08b1e1c822519590d221f42dd519385fe00b288cc7812231458e0cb9162a323067c0d0802ca2c70e9c8b1518f90e6214a85dc1a3217546362dd918ba1f6064a8c4c75f0ece1d0a8c3c0f7208d46163bf866ca3071dfc3a187690cd9460632e866ca2ff1b4c3b9517d888245ee32b847ea2f31a243b942dd8cae0b728bbd0330fc945960d19164a2eb1c2c2c28742a2e71e1c878513b874e44ea8b8c7b5110616d28b7c77f21e145b63ce916b90fa16d28b4c57722cf1de42dc51658576232c3b4839ca2c71c0c1c351618ebe40548afc25d06ae0864823515d90d614ba8adc08502194566114808522af16ec87d8190914340cc450515580a20f928a9c7c30f6545460cb914f839245367db887f0b6920f63f6883ca297200c3d751498e0a11042a25147a03e0d5a8a2c099023d450e0728480a2831c5c2ad513f81aa0344016513d8ab6156426a859ea277065c2bb822310fe3edc06681c8a273177c1845137809a036a89ac4c10cdd44ce86f8672860b1c440d38305073d232e15d82ea8fb73edc3ed47d78fae232a898c49b0cdd44be16282d2a16703ac859512d80d209b2895c171032144a611685930b8d449e1169044a24b06942ac51238c52103a890c1af0e2e156288fc76b0a7544761c382af05d5446e07582eaa233164c8845117809240c288ad01b0391444e07590d4a223072480d85b8a21f0fbc240510d845e1712885cfb70f8112f625e822f2089442611685c4a20f21443d7510581d60aec86ac65f05d5434e33482ea9d8f439476350cf8f6a1f4a41cd037107142fe435852ca15f224443f50a7a0460432852ce7f195611cc744509d90761f72849c8010fbd4206445887ca0ef0194033821aa0c31e643ee44978cba125a82ec01b0135416e380887aa06b03840864fd18aee44025aec4bf0cdd2d5e32f82e891a704fc347830a91a308f486a4747809a1d1a467c3d321a523361e19076918b168482e48c3878a42ba42fc32710bd22fe111905a917b157485245b78ef616da45cc60116b922c6304909282cf0d9c0b348a396ae228a456c4612139229e01b90a68fdf1c243f748a5877e42fa1b2c365219d221e3209080901f0f4c407487b8b463f4242cc3c9206920ce01f90608f2f08cc3cb40078bfe001a17cc23905f10916119824485bb0efc16e42b5846e0ad215cc23705710ade11b82b68b7316842dc43f587920fd21fdc3c907f50d161de834484b708d412d4259846a))) (q (q (ReplayFast.packedGroup 6 0x417c1be830c8a83177c00a838920be0c3225bc44f089a14fc23c84cb05fa14ac2078c74870f0a4c2fb9006836b06d46c74345852619e409692730f2d06d62ef85dd0bee176c0da8d1b08da0a4c80387e3207e0d146c084611af61134241847905fa35ca1a2c293200e1f94819834508c232e42628d6d081e417c18443458cf20a4c80387e310b640fc227844d0a7e11e426884cb001614ac20792cb1add06d62ee85f7036a1f8c44f846d1a2e342c2308d15089e1134241853f08f2344c95c861b083e018442e884107f106d62ee8d4710b64ae4230853f089e35d2064c5df0bba0f345e08ba517862e3c33c80c9205e1f8c3f4903b10b6223c4588bb1036a2eb495c853f089e11845db41b586160df41c4925f1751032611985df0bee0c6c1968327175a2ec45d7830906160d1c1be8389174e2ea430e863f2126497a03ec5dd0bee176c01780150026004425b807d17a219e409583cd04660cc40648ba3258e133c268852b0a7e103c2278b991736186c31e85410bb22e7c44790530d42418c38c88948193315c1988679025640bc3f187eb0fd2216c3dd888f09a2418c35088b90a7e06cc38c859d18a501f633c812b0bbe17742fb8c2500fa0324198829304961f8c3f587e910b61eec44784d120c61a8429f81b3037a1c64227859d01c73f942308fba819319e409585dd0bee176c1e68e05036a08e418e80e30f762184831890b00c203243cc41b588da17746e781b510ba21042308dcd089a120c23c8dcb05fb186c20f806107f106d6268853f089e11846e640e381c61edc42d8c8881c722bc33c869f0dc21b8c70286a10e36322c09583cd20c605540da8181190e40dc6e8881304720bec17e80e30c5e193c2ec40e386fa1fd4071861d00be09642ec82d90c7e0b146d940e3901a1ffc1a2881d104220a440283870c7e02a42ec82b70f2a185c071807b05e60b7a03ec5f70bb62f9c03e827305360a1c4008ddd190636ba400c6790256177c2ee85f70bb6322c89c830b050e0a6c400885899170cbc84881bb115e1eec831485990b21ffc43084cf09a214ac29f840f089e323242ccc8b068e2f2a400c41f00c21184400844f089a14fc23c84d124fa2162400cdd7068e369a03ec5db0bee2f9c33c812b0bbe177403e832f06520c24185880110c6227426784d10a5614fc207844f191a32e630d841f0c6532366fa84611be120061be833b10021fdc62f8c8b068e37746ea925f071236c2645c37d1b5e497c6d283891b3d242e267852b081e37ca03ec5f717ce04ac2ee83cd1912218c3de906302aa2a2403e890b0192003a644c6790256321e268853f089e32167028c4988c237e25f3c12b079a08cc198829317cd310e20f8fa6984b19e409583cd18863124649829304961f8c3f587e910b61eec44784d120c61a8429f81b30e3215ac6124c83868e09ba62fc61d23c13126198832f06520c241858c97191a322c19d83470712320c64282350c3a0a1c02f863f2179310e621831d06623222621cc4305320a4c6434c438cf233f46498cb9258e092c95c87eb0fd214fc3dd888f20c61a8445c81b30e3230962ce8cf8896f12dc67f46358c36107c31a44b7896e3fb25f8c7f10f192f9e93a824a896f177c2ee85f7005e00540098e3f17b22f9c81787e310b612dc60492b90a7e113c2308c42896f04ac5ec902f0fd61eec0ab81bd18be06ec61281b30616118423680cd0766310c62489730b3e12dc2264be786320cac6048c251f9e0c2c5f3837d071209ec8568bf09f9f0c941848347183138fe2368e0708c23f3c01782930bee401c3f587ab0fc6177c2ed8e3f083e3f04776d2c51f5138fe42d812b052608cc017801500220f3426292cd00be01847d4840d081e120c244848b0a56417c71f84cf04e219f4465830d1dd94b369668788a59f0d1c18452cd818e0222965c41f10b149d63f587bb02aa2a2403e9274a59336347f5812b0bee00bc33c8fe91c0608cc19892c7106613443f587e90a7e1eec44790630d4222e40d987190b3a3f8a963c23310c61fb441950ad8c7e401c84190aca4071b6c90152c58bba176c241840d2587006c22652c1808609321d6c24d075a20bc3f352bf858206ac1cb52bd84b20bc440587f2a197151c86552bb8c1219ec12582fb02461f8a95cc12d0cfa134295bc00d05f920b617e812310594ad62ee85ed0d614ace3c487b6a563409412c526f808a49ba957c0150046036a848c4fb0cf24242956c3c107864722955c6e30d3d4aa604490c10c654a9e34190c4a54b1a0c2fa52a3953a0d9c563507b806e0f6c83d8088a54321143ee529f8c82424c84a529d90ae21b294dc17123fe494e825818c945f494c517529980c2022a94bc6e315094a562f686b2a527004400e8162a523193c3f0528fa332092a93cc61b24f14a3605a82c4a51707b416847658ee21d943365277a4ee20da944c61b083e49e2943c3c1078a4a1632580c1058949ce93984ce8f2f00d418d8796a507495445c52818c7e1f8283fc29d20fd49fe2f2844ca4fb40dc42146fb8df6401a93dc8410f1949e63f29277a06618ca93ac7e30fd61e243dd80c902ad49ce43087eaa4e318a403a8270a4df0274936c01b01b549ae241904287eb186c1fa52698a8e3dea933c60d0a323fe2932c04b07cd498e84d8652a4c3008c0b1525f8c7e42b292ec1e91fed) (ReplayFast.packedGroup 6 0x9b25e2cbc505022f5297dc07125f54b9630e8c751ffb3ff43194bd98cd62f62805c7690ec24b92631c69902a2364261dc6970f6e16ea45dc69723fd222e62a900b18551e4661d8c63082e30ca0cec6970eee03842d382250dce22ec45987c710620824925888b031a064423f8127015a1c040a5814f00f606743c8531987160c2a98bc2270d8a05bc3bd85bb11024c563e1881f116e0d0c0c6831d0dcd4c4e6b38d931b354c463b0876b0df14c3e3bb86970dcd4c36009801b01414c2e70182811b514c26034806706b14c1e3bd9305844e16ea981d0eb04dd4c0641888baa5ff05bc8ab52fda04e09623c9c7f5108a1e4a97dc34b04dd4be6244807508194bde0198bcc9bf71dec6fd52f5826e086a979c1eb01494bc687e85baa5df0fbc29752ed82a20632975c18d0402070a974c21902394b9e8608088a5cb163c39f52e38dc63fb2970c7610ed61bca6fdc6eb0b7537ae24290429bcb37ec6f5845d1bc937ee22c846f1bf54b7e0d7855a999743742dd4c91999611646644c8f992237942308c8e992311cc22c8c90a567116c6684fc7a566055a7ccc20b04260472683cf991f8e116c68352dd826e0c223d2c037084a017c63a87a501114b6e11581eea5b312147be52d782e2455a96ac06b08194b4e115811c9c7f04a471f4747847a1d1a4edc4fb13b54a7e1e5929ea36749148d9518d844e4632466c5f111994b0636992c0a55717ec9554d7189ea35c2848c32f21214aee18d92ba8b6f1ddc2db471b8bf21c6a916c6032511486e253922ca36f088c90d457d8afa46da8acc4ad22b11f3e1d287cea17b088c85e4d218bfe3482921c03b200d37c62fe8df0a2fb03948be5165876245928a4c19b2291094e11d8252a27305e489c489f806a227a62fc28718bd45a63699242914f088c8b443c7878e229a443c237110d125e0768496a03b16ac80e52d1802e006486f52cd97960a2414b8bd4a59702a431f82b6a593151c22752c18be617c4810802d080214ea95cd03d02c9471e36d91c6a503162c94043438d8a0d0a94bc0b501620baa947c5b9239a1202940c4d524e549d601180150232078c06d5273834a155a92fc76b0ed21a4486f525580e6102a923c211041a07c2909c01d02ee491a904c621081947863b8876b0b5a05ec29d919580de086a89cc26306ad448e14a829b2425447688e8d470626346a88ec32b062a3742876ca6514ba29a43bc922c9deb08ac074821a9b2713f42818d929dd70a8c0514d738c3a09626a2cd4506360c646b94d459a8a0cc47754d49a1da3bd41988d48a1db0c6c18c8d9aa19b45e418550bd8ac644027a7d0bd08de11647a750bd9e8a117479f4a1d934e054450e50ada15a42f453e814b138942f60a9814d137142b64cf89f302a22812849c64b018216342275083855241f632d8270a0c719842fa50578ec21da439f50538efa1bca817c19504264472814c223038d3f3e11181c89ddb1dec8ff4e3f8cf60bea6fac77b044e465490c4df1882e43da6eec68309d9375e45b86e69b9f1a149674dcd8d0a1aca6d9c03f20ae092a6d7c60f053a40c26d3c77b241120ce11988332106221a6d2c2fd1b3f21143f54d71865e35c26c0c13302c935fe19492969af70a7c9274d71837e1c844ed4d6d853a423a690c2930495345e92a824a82ab00fc0aa47a5a04a1e9268ac043251d16be2d685af10c1342e2ff828d0c6532e611b85f925013236184839e962f157c58b4c8b85b64af2644c02302b9321e099815c800f00ec0034c838c2243323b1c7630ede19b263ac61d00be0a1c12c489f8bfe227a636c5ff200d31a620b83da98cf01a40504c258d0a2f9e099830a97930a8c88b4bb18c164b025d7c0630c3e0fe24edc67913b6418a375d0dd0dd52eb60b882270ef22ea687e9100974f10cc9324b9f8d0a0c2a5cdc0572051277e1ac837493b743b435047978f2e277c4ec857713b5277e2b1856b13bd0b7607282dc971f0edc3a149a983fa16ea4d2c2db04b1268e09990a0921707bc2cc48b987aa41f2457c3310495225641b903321112186035840a90b31de439748218e2e06bc1ce4813874e26fa400c5730dce437488047ff847a08ec15347e180ea448a2dbc5a10ade1a542db87b7a1ba1b9a3cbc9a3135226923cac7830df11c6e14c86328dc3018c12c469f90520e12335c66b06360c745d2466b975a0cc45e4462f8f061bcc30bc76b0cd5176693e84ca8a831c2c2a943df846620ca0dac64b089d01f68bb900680170144025805700aa00bc00980110c1a0f7c1f0807d001613ec62c8011002600bc00584fb19fe0044009802f001613ec7038011002600bc00581b509f63fb20dac011002600bc00584fb1fd60a4c2fb90070fc640fc27d85dd0192113423c82fd1dda19ba064c4611f81002e6c68bbb0bba17dc2ed8c790192002c2ee85f71a3606d46ba44b78b2e06942cf43878b2e167c1a2c1a50ab506d62268293200e1f8c81f847905fa35bc23684831af9002e6ce8d211af219e4149889f089e11343f187eb0a7e11e481f885b0f560bf46b8840f090614ac6bf84d3084e040c0058088819311846c7407d8bbe17742fb85db005e00540098011079a1314964807d019206d463f8c67190208cc33c83870fc61fa481d903f10b6223c4588c71096e31dc31e87e10c3631d4207852b068a31b42a08c69212a)) (q (ReplayFast.packedGroup 6 0x712a01c375055550063bb821f029a1a549294a35829a28d29ffc68327914ff626f9202a7f715d445f53d38b164f4a9e6c2272382220445b87690ed637d49e691fea62b05bc36293148f6f1b143db46eba3821b0c37553f9844e1de49fa53f78ed644e483a817d24122f6429e4ba98ef22ea29fac4a307de4fd42dd510f81ca443a9fad1cd228529c607284a314e10a9611e823b05494fce26f8690a0c708a425385ba8faf12ec33747058b4e45243829062838f071c3eb90b6a4a705bc3629252a7e3135c106853890e721cc8a453ef893e45f29f6c7710ed21dbc3b590df11a208fc12093e2a7af0d541a9817904d9453611387690ec2126c39f855d229a4f5a0c6c77902960632090c21902414f8e9f18358a79b13149e653eb874603f2412c77b104940a60809028a7cf1ddc9f353e984e20aaa9f3c22327b14f960a683d91ac542160cb83a321092ea611381510ade2ea29f1c211073d4f863b487610b2a4f7e353873e831b15dc0c653dd847a09041a953dba1ba1ba29ecc3a927b14c9e469905e831b087c880888110fe1f0c7db932703194f662bb869727634ec488053d7844e052c0e3820121b5418e439888c8ccb199483153d58d26149a9c3c225270d43ee3bb86950dcd062e87d818aa7a305f49e89202a5673d449598f46a7a7136c9394c8182a6033464050999e62426478453d18d1e0d629e7c14b0dd94f363498690a797135c9e4c5390a6a05ec20651ab87aa0f4429a4bd984820f5434785f4904b20948d58fc28cd72f6433553c7808a02829e2c32f1c0d4f0e18e8dd0a78310440398358a6174f0498543f1844e4704440886b0f861b0c0b8852f23de06341f8803301114f0614682751c8d48ce34186b68ddb363c9198c788dd31bb43a586e8a77f1cf435a52cda59a0a545e553bd94aa29a29ddc01104e1298e2208a62a76b1de49da53b981f2086a9d9c6970ef64eca3dbc77b0d3215b43db53b78b62130a9dac5730b654ece2d993b1910221fc45b88910dce4ebe3a890b6a75b13142ad53ab88ea335a580d1cd22f92bde5808af70d322a429d4cfcb1ef2105c7cf53a7a2924e968c7917ca74705444f453a1844e05bc86d515d81ca29c60b9915c94ab2954538939f8d362a1252ac6970d2a29529cec89110a5216634b8858a7374a0457247278d2e1c9a8aec3ef0d92457294ed29d09014e660b79394a72f0a3413a8be2a72b1de48ab53938ef2089c94752f9a5f24b5415447b78f6e16ca9c8c28b1c0520063bb8573044e47143a8880090b31ddc2b9822710b136b614c827f051636b2805c6af20152196042836d0942038411281510d320f640c787bf0f821f1442888650f6a45ec285845f02114e3e0a8857907b2063c28588650f8130263b0876b18114e360a88506a717163489253898ef61a5c2b986e70ea21c929c3c08520d1494e92986e6a70b1b1492553838aea4d929c0c4c30cdd375e6eb88c6a347052c8d151c18ef616ea8b8d1070211207e011801d01f10e0e2b991c1216d0d062dc888110fa207c413834105b60e0a87ed1710211436e87e85b48ae315c4112836d0ef64d9408090daa6cb052c1b6877b26ca4bc29bfc17d06b14df62308c5683fb128c0fe5323882e2eca814c14b0752229c2bb888110fe1f0c7db818b040240a268fc28b1a3d468e1d4932290b3468c42c520f8ef61a5c9074d139a8a344c20f866a8a5b05cc296520f8aee229c1d4920ea03701e41544dd3844e16ec43f8fb702964bc48c682010202070a6a4d01b22012f6614c828b17b135166a48bd99a8a374c707466b8cd62f62393c7270ea21b9a6e9c31d0662374a9bdc14b14394de63bc856f22014dde3da8108a6eb082c2ab515da2ba12029b9c4c70a594bd60d392f5073541a60b8935f20d206429b8cfb703954dbe1ba82a6a6db0f6466b536b9ac635bc20b8d8ca6d32144240936787da471a9afc17126bd4d9610088bea6c737b41458c2ea6c305bc1a145cf8112173c3c6535f87de1b0c2974825844e20926a2cd491a3d344e6a28d12a6bb0f642bd814d1ac94d6e2208ac2a6b316142ac5357855209741ba82aca6ab0814240488ba152222a973c06125ce42229a9c7710ede1dac1ac93518726086a9a7c13b0435412e8258190a69b40446628cbb08b232f29a5c2a9187f09741ba4be998c230fc2308ba097bf2f7c16d8be8a04f409c620845b1745409e22c8c3c910f0b6c3709027110d4d2630f83fca68f1b847195345835e069c2754c4398ae310c7f45343806a227c20f80610f154d063d58088a67f1dec0c8904b0dcd4cf644990250dc14cee0be8356a5634ac43f15339803a027299bcf8b082e3e9a99ac4ad0ef64cca931d2630fcd4cce11485bb2663408c08446e18c3e1b82997cfc51a0a116c7ca532d82764c62995cfe919f611cc7c44c098d5a1bca335c2430cd62f0c18c8c0883f721c48a441cb839607ec0e65329807e401a0fec77b2319064e26a922a831f064c0fe818ea64f08040e35325827e148a991c577114e406c0e653218ef21f3a83cd0e920f20b9a079c40d01e60b9a98fd31b00ea19a49044df7834e1aea13ec29704fa36b24b2c36d12c9372e038826e97b7372c60a828117b5372e14c827f1c4d344e6fb8d13063a372a6fec04b0139325e6f78c9708b637f298ec1af073d37966f28dfd1bde115c705531b80ea) (q (ReplayFast.packedGroup 6 0x1dac1ac821b269e4c62a4fc06325794d3e3b8876f026e4d3aa4ec7690ec20edc3a187410b2a1adaa4dc3b105a92e3e3b487610b262e3aa4cc2c10185525ea4b8f389a331dc43b79461290a3462a4bccc308e63c326fbc1ab1bed52563b487610e821d0c2c786b6a9270a841ba9491a03e0d62a47c2a3053e0d5a372d471133e273c96f86970aee1b943a891c4a90b02f4a304b17962e521299fc227267d5236021803f1ac5522e15089dea5eb0b4497a823f0d754bd63b887690ede0b4497a9460a9131dac8d5853921be138c960548794162ad41d38aeca90b289458c4b17944a2c5aa41c6b70e7d5206015830aa8ff1884208547d859251e41a382a8a8f7116c6b45459a8f6156a6a2d19328b251824b8c9711a8928763428308892703b424949d793ae2872a3dc55909ba167aa3cc76905960e6ca30547793460ec45f354758c361c6aa39cd631aea11646c74f9f80e241f2622c06100be38e261ac36d27cd1076622841d084e106c61a441d98aa10747d24c45988a3e7c20f8fcaa8e3088c113899ea8df3e1c62984191f452a365488a8f0ac22a32a36ce4905b639aaa35c59f0b3614342ad54699cce0b6c722546786ea1ffaa32c7710ede19d2a31cf5b1e86109460f54618c8a0b12a2fcc451ef210947e5545d8026093c897545b8456035c08e545980460c2aa2bc62108114ba610692e8a81f007c00d801104c6407c03b537b93be0aaa770c3151dc13b767808d4b063a3b7296fc9b9133e0ea44e749d7a6f6054c4eb421d8ed21d843538740827b2a0c5768a0b13964b7c57240818cde44d404080d516ba196432d865d09360464088821d055a0aa497c940f079e48e409e83e4a8973e8c7f1841f18a504f63b580d501a208f4905835b01ae031407d82730ee21dbc32a83750696098c10d913f032a06a409e81a7207a0b1429282d10aba0e841f88d6f2842089c2da887d10fe21447db81c913e2280c8be8a08a84327344da89c3133e271c3bd9420a81f09cc07d865d16ba44d424d821d055a0d6c32d92f90ed6020406a80d1055208f4905944a843b02040888119093644d432e86591efa034406a8b5d0cb61dac11d825107ce503c10e829d28a606e678d81b91e11515689c88cca8a74054a2191b5a27246d2905d1ab2415087606a825107ce034407d827305560d6c10e944b91160fc2a07c3d108124084a0747058d861c12a21c909126e0db44785423921224dc34b893aa41b508c4e0421d84760dd414e817d241903a630e8e388103197432d8b5d043a0474a1580e70432047c260849b0cb203ec04080e9283f0b4c16b83b1058903a65ae811f0936130410e811d01ce197432d942b01d250f43b5824f04a20f9c445941f055641f4466891d21bd507e3b58219285614ec07d827306b60fc617983f10f562032040c76b0a761974a1386590cb609cca2182d305ae0aa415682c506b640241d9808105ae0e84a1e865d05e620343d583f111160f3ca2581430f4e17dc642941f289f272c10f8a0aa89719745c8944b190a17dc86f421d823e130424d8b5d0cb2196c32e80fb04e61dac10e820d0456503c29d944305520ab4040c35b28a602940a182d707420b4c82182f3101a1eac1f8888b0f4e40b428d85f720ae3214a0f89cb15d62b4456f808120d1507ea27941f0ef602048c643f19582270455e8ac707e22b12a29cb9106b60b5c1699043287a4024a2294530bee0bcc642c8090fca401c6428c92a8a70f3c1d083e70bea004c16283b32897512ca28cd6f1589512ea25944f939a51365428a0d031a2bba6b7c9cb15a22b7c5058a8307de052c6b7544ba866507c9e6c77b279951164459444a88750f4127825107ce510c86f888b123951261ba829d06b1510e127825107ce222ca21944913465112a24c76b06aa511e80a9098a82f1a14a0b5445938229e49e78a00a887094412786590cb61dac1ba829d06b20c0c3428bd902ba149c55f89c114f2318c563540f8ed64824204807525f214e41558251281e0dd28c7cad114ca2ad45729143231e4522a20c9f12286280aa1fca7b2286294aa1ec23f04760b4a855d0ab0c4210e2a1dc2d507360b126d3caed141e369c574543995062a046d389f2a86f1abc82b520d8ee21dbc3b580770a7a0f5490647b795b61edc5534acd959a2baaa1ac39f0771509e321844ca7d3509c9f4543395c6281c9f38a7e93531b0c4d454318d0a42324d4c3ef09022154428886b10fa26a49774acd94ce2b1c5708ad314e22a92530ca61159a45f456e542f8ee21dbca16c0b30162086aa15c06f08194d5643588510a5f1b0c1f793550a5d50a62248ceea84f188c155542587b22712a11c49d1385508611193f4a83f26e44e793e7133d50763218f7ca53b0fbc94e92eea8370954170541987aa0f3c290541797b2149aa0acad718c62a0aa09c933093e2482a08c3750542480c0be940f97b20d62a06c4251739502e8be8ae8a813089c1b693b0a80f089c9fa52df8296071a4c8c3d507a624ac96f8916931f1b8c7f34929847e0904494931d122525ce24f85b492e31a4c3744121841a04824b0c96113224f944c7495992b225cc9f28970a4a7052c10f87770d2e494a26bc4d721bd071e380856b0332071a9d8c6970ef64ec2888c575222146de0b786c5044e1a5c98b8107267d35262bb8d49236d501643f82011f6e) (ReplayFast.packedGroup 6 0xb428f7c5b1010208c41ad874b06ea50149fc8079008a036ca17816923de2522a02c0250b6208c4a38835b018a093c128866f01b6009ca1788a121be05f41a4940512b625248d1898aa80b25149e68974a7f302049db837528e21d2c3bd85bb10fa21442d882310cba1954154834b285e036c02893f8a70751c44b7895b270625229fcc43927db0fb44b6914312fd4dce3b48761059a1d0282cc77b0b7647bc441820526ed353615682a700d241f2468c8910e49228632c92d90ed21d84166824f04a23d5c3a180db21be02cc6a6474b939a2a142d880c501021dc43b4876f0ec21dac9fa88a101b2034c49a89370956196432d865d1efa354457783b720b219bc3a087430986499c2ae81d703c616546a9874b055a0aac12888d115c35154879474b94de089c3b8876f0ed601e483b843102124cc407c920b0f661d2c10d8ae110d62b9c56c816926e543ce3b8876f1f3e43cc1384d538ee21dbc1ba901f043603e403790770871354611387790ae6299c56985b9110221f4433885122fa2b9c0d2855b0ab213142c58ad902a21a6c2834d4d843a1a0c2ad859891434fd41138a85018a020449b86590cba29bc506814b280a4fe4337849b25b2228480a8a670aea16d432e8ad30cde126c3b4887d10fe220c4288fb70f6a45f40e281cb02122b9c0ca8197074201e42ad8ab71eae0ab4341860f27d922860408659018a2a1432e93f90cde4b6438c9405141a052c13993b708264abc01e8d531aa2353431e85f90c72228432953b7810219749db866ea80b2a14506814b018a0d6c337849b0aea500611385b5280a436a9fcca0d044e2bbc8f491a2a7eb02044c45331a66216e2867d0cf02111bae3bd86eaa7c34abc01e4e5f958e397c4e053df827e13aa788cc1908323c424d4c98912fa25b44bf898713060394251877b13514dbe4b7898906da25229a4c06326914cce022809ca5d71de494749938d2e1a644c9497992f2262c4c0940112b54b6e01380daa4db082c2e35201843e052c9754fcd8ef602142569159040a4cca419c2db10651bee37d808a9ef33de47e684591f65463e09a8520a29b1da4a1781ab06920e7a012c017004a036a88fc65d01024e02885c76b28aa0d54a4090dea1b30a7486c810117d60b6c5f050d999360b6c651508d8552045413180f89cbf0db453c4d6f983e04046664d1999c6107c67d4aa586ea1daca30901f0602512245ece5f05b638aa26bc01124d90fc63b4876127bd04563b8876f05a60ab41548375069635bc10d410f8a4614a4341908c810344d408a80810122043c68c907d01ae519c11580990122197490480950ed60dd41538251223e08440bb85352356135c86f816309be4b6c0f883b70b2d043e33780810132043c32e86550936272c4e6877b138626d44e089c701ca26a2087c11501ae020488583f11a3244d408743f18ed608fc11e823b04822a940908358821f19bc0408099022a442c06b822b0cba025403c8655093645340b4821102ea043c0b192db03e20edc9df852f240247bca0a410f822a020404c865d0caa043c1f894430a5e4f8486f43f18102026408a810f24ca035c1f885f1293a1acc86c941903d622f21f8c08101320454885810f229a05d4108816901ae044c24d822b0cba196403c80fb04e61da486f86bb27a64f8422480c305820fc245ec8bd05ad043e0408115221645340ba821102d2035c24d80990456197403c80fb04e619542f082510d762a94087904305820edc1f8852f8a5e0db45438a7b1506294c53c8a7f0eee501a297cad315d6299c5638ae127f22bba1f8c6550a5e15742c5920123de0fc4568918f07de2b7a900d36f0f864804575452f8ed219540f885590286063c3df87c310a221a49b791ef07e22b442978a60a6df220457593b515dd135e3b585352356135a885c09901ae40541ba800324ca426208ad13502293216885818e822b020408a8c8526de19ba94ec0e50d864a729e7c0e505c14dbe04c914d02fa197432a89cb2842270268cc17d229a19ba642c66f190a020408a80990cba19548a68d1902fa0db454182270ef629e45298a7b27ea29fa97ac417211134660408115229a05a408d81130936321404c80910cba482432c865b012a01e468c936f23de1dc43b7867528a1453608d8113022e1dc43b7876b291e086c55282d71adf0e3ca424d198102046c089849b190a045404c80910cba482404a807901f609cc3b8876f0bc20944552810f1a3205a40be91ef0cea35bc1f84d198ee21dbc10d838f1a3132163378c8525ea0202642c0810236044c08b865d012a03ec13985f704a22a948218a8528ca0bcc5068c85029645329b7c76b28224fda97ac09924ca046c0898117012a2a14a3293cf141922f61519098822b405445e410f85ae034408a810f25e92a9608b82d2917b020445e809913822a94040514d9a3600ec63c48bda02a020445e809900f219bc24d8aa5153a3f0c5624aa581321974048907d154a4994904914d26dd51363bb8aeca29b0a8c566cf131e5e105c7844aa584a24dba45ec081202a24dca50943d012241f404c866f117a0e841ba82a704a2437c542866f0cb6197432a876b159a2bac506944d27fe453245ed4a10132197416a82d720860a8c1288a8524ca126c5758aa5141a089c0b7814b202222f486d54a1822e19ba98cc7710ede))))) (q (q (q (ReplayFast.packedGroup 6 0x3840429153279912a607f84a913961f5c25489c1010249bc96f9069059a09448279462a0d3020426b926f1a9a12a44e0865d2412267c4e7857f021e270c250822125be26d4062865523de06540e487cd238e214488789c6895303fc32e810f01024b442548a0b0fae1f164f9836d1406089426b926f241228046a6808520d2471c50344a9821e03fc32e92d109520db454187d7021e197407f808125a20db453d84a101c240541ad82250cb61964062865524de397c156808504a204249fb87b30f5e4d5453f44a981fe1974087808125a21d8425487c50aba4e0c2e0c4bb0b814e0e2bf8aec8f8b020407f865d021e4b4425482250cb23df406287690fae04f65768a830eee1a5c1d4814b027a073494d87d515be232489e90b7035e1c0c55a44a9a55e00f426b80c524de48246a682252706037c9d78085279a1f143da84a902114f360c78191029605c49dbd1c714fd4ebe53c8ac902961ddc34b929b270b471c560538394a6296c0a5937b810a2eea968c0c5141a29bc4e68aeb15de2a14110814b0afe0ea40e687d30f6a2b4c2508109010a1f5c563410f810219bc07f810f0976261a087c08109ae043c337865925b219749378d4d25a21d843b4873f2472135c90484c3255e00f46c152db930225f49f2895a9b071d843b485c5238e082c9ac8d8307e213b429152d189ae1974904866f09864abc01e858f0b0a471c6c1c4e7215a26144c08983098e360a854c2ad06960aa24c6c7710ede50bc9dc495d8b1e402c1f890de821f02044a4808101fe261c957803d0cba135c3b0898b215217042e284bb041648249378d4d23de0944827810f11161ad44ac898d0afa25728f7c769055a0aa48a69009059650d28a6c2ad05a202d4a3e50a98cde020407f8987097616fc937914d21520ab28a6c2cd049e47bc06d50a98102135c32e920924de35348e3850713124dbc96882cb0772453485452d189ae197490491c70a0e47bc854c0db00a225f44bf8983215241a28f7c4d70cba482405a82d104a2413c445897c9a9b0dd49f44a5da2121ee40f686b51ebd23969d7930e8f6f07b4884474b86ea3532283c21f12b506e6059839c81ff196c32e81b9095603fc3ff8507018a1d2c06c80d3153e220c3da8a5d00f20ab416682ab04a22b843b5865928a60b243b491eb110222dc43e8f7d0f6e2a8488547b790a21dec2d087690caa41f47cf87b700da23945308a570d8a4c3a54fc2292381141e32e81b9095603fc3ff82290cb619643a5877b0b62031404085bb11061ed452e8079055a0aac166824f04a20b2433788a104521dec2dd8881116e16c4118876909ae036c1388027016650bc2fa839d02fa0d3c2838a6311aa0db44cf87cf137d298e4e7836d150d2976114810901c2037c52e4a6194ea4e1453b47b794d22a1c87687b7034a162c2ac48d593e644ec53b40ff8cb2197407f8f7d01a603641ad81b90452196c3a5877b018a1da43b585bb11061ed446a8079153e08ec166829d04a20b241ba91eb14c24dcca4e85f10d0a5242530c5b104521dec2dd887d10a2220445b85a10ed219543b58aa126f62f6482c834514c643b434b91ff20be2982876d40b15a9298e52e8a6321d94166428943f150e29dc1f6924b24061b0c53f4a5994d2294c1d28a58954305f480f892728463bb254fc0c50e9619740dc835b04521dec2dd88830f6a235403c940701fd295e52b8a9f22fa2a82472c7710ed21dbc0d2855903c6086a07fc1b90e96020407f866f06ea0944127823b06b608a43bd85bb110222dc2d882310cb6196406d88a1004e50bc2fa817d0692141ea1993cd1dda26e434b89ce81ff03143a5865d03720d6c114877b0b76220c3da88d500f216c404082310ee21dbc154823d04aa0dd48048263069650bc07c821b11ca196432e8f7d00a2006400a8195018a08a43bd85bb11061ed446a887f1f6e21f4428888110ce196c2d887690caa03fc6d383a1076606c428385f520b2267ca2093cd07da4ff4503505984524442283c3a10c261abc349873d215a154c0e184c5140a15b42834da78cb21da43b082d10e863d5c94681af0b32087435792d081ff03fc114877b0b7621f440185b1136e0b8415782d107420ee40d794391b4e15cc9d849b78ef627c453493d914a523962d88081046203143a5865d03720d6c114877b0b76220c3da88d500f20aa41ba834b285e036a46ac2290212416407080df136d06e689888d50cba19642d8808111ca034c226936f23de19bc2618433037147e622c8f08a3df02043a588d511ca4dbc3ff865b0ed20ab415582cd04a20b248f58ae1129225bc4bd898b1a8b1a5c1d2880095c3034c06c87690ec21dac3a1949d03ae078c57048e58e960314040938291ab44c446a48a1849e4b6c45048d5a3de034c06c874b01021da41ba88d504760b34151829d04a20b248f588e10cb21974226865b01021dac80f85f526f60c0c469802d1292195411391c110fa21449f68227238221f4428876900ee084c2ad88e392da25fc8be898491ab020432e91ef01a64edca03809301f201e41ba835b0e9619bc21891c711aa351446b91f911c9235646a91f911c535161ba80d301b21daca49802d06064d3c6a293f8a80f0dd4069865d01020aa413180f9280b034ca0281a303aa5184168540585520d2c06987710ede51f410d93f983c2) (ReplayFast.packedGroup 6 0x3572297c8d3240504f629789cb010219743b4881d0a5e2baca268a8315da1a5c112836d1416052c94d8adf04621dc43b79253154605f49c180cd027a509c05f80bb043514be3b480810cba2074139865528e221bc3bd852f139e270c4cf89b9136a23bc47592df01c2129c2bb8697241e1f3c453928f238626fc440887d10fe272445b880310a222440d7847f0e5210fc37f857106c21b943efc63d0c3617e43ef929f0fee0b8412dc06304b515c6776913d138d14be32a80810cba2074437877b0ed615c429789f1140627cc06f84a720c60db434b91b7110221f44fe88b710a247fc2409367140d14be3b5865d0ed2020440e865510de15c43bd94710d3e15dc44187b5128e0d6c80a944306da44e45298a7b11aa037c253921b251e10fc1f6852f019a11040848a8100f206bc2ac913d28d642aa297d0150cba19548e3852e928f1954040865d0ed2207443794710ed615c434f88830f6a21fc7db887d0aee1dec4db93d9077e037c53d84a724364a3c21f83ed036e251c066923b021250e40ca80790ab251ac21c494794f203347e641b78b4203340849401036e06043ce48a186ea20964128a748ae31deca388a63150e2b5450784a7029615c497881c515b605a40b88ae903122b8a437d471150a27345068aef23d240a48d1481d930e4dbc4ad898b13124f9c4b74755810a063a2b1c171209647fa0e2c2250ac6066485e888110fe1f0c7db818f0202071234fc7771fa112a6262905e8473052c0b7836705ee065c9f593610eaa1a7c40e40ff87460e94507400f8472003c07f822d0cba02043eb88a10cde126c040800f01fe1f5c11c886f0ed2196432e8f7d0f8a2e3c11684a9139a273c3bb89bf139226d44e189b90e060e942b3917d0d2e4e74394494392a6250c4a6894f128e25c62b393a690df003c07f8239045a197404087d710de228616681d511424ccc854898c91431dc43b788a090e729ec53c938714fd21be439886f0102003c07f822d0fae19bc24d8b8f04721da432c865d1efa1f143b080d301b20314254928d05a2094445d89710d2e29b452e47278d2e1ddc19c8817102a231c45a8f4f0e4d29b645d822524920e9452c808515662abc06f8109220e45f24b8c23b0cba1dac4848a7b14a629e4540901f010a1104a47910b053a2f7a45dc22515aa2b243d980e1010a45c2439c00f01fe08e411680d301b2197404087710ede24dc49a901f10e60b340ea898d1143098c83b82a890e7003c437893501fe2e3c11c80d301b2020449b901f15de08b43eb8a850ed2196432e8f7d0f8a1dac254928d08020b44a478ac715a62b9c0428441183921be00780ff0ec21edc040865d001e03fc5c787690cb23df43e2866f093608b43eb82390952208e4c5897f11c625ec4c288530ace21ca254c7710ed21dbc0d191eb059212a483b93328f8b161c89247b395aa29a425090ec8e0b3bdc77f84591df110061d28ab6847303fc3eb800f045a1d8404087710ede1004a019333047241da200c761001e03fc116865b21e608e60eb910881ff03fc4e5808101fe1d84007892f1266034c06c865d0ed208e480f8705076e19bc20087430986078c0eb809313191c1604080ff04721974062866f0802126c26180790862471c575944d130e08941588a8302120db43d98aed15be22dc45d440181021974007866f0986036406980ff0ec224cc11c87690ed610041db87410e8612a40f1859503ae499c11d82510d6e354ca2a4401801e0364069808101fe24cc11c865d125e407c20082cd03aa078415482631319100604080ff001e24cc11c80d301b21da432e86591efa2bac337892f203e130c32a876b0952094416490df23d65154a2488d306060d140168705080214f2382d44d15a229945768ae515be2ad41df85670e0912a615694050426453211cc4a900f2020407f893315d6196432e8f7d018a19bc24d84c308620dd480a874b0ffe0b3412882c921be19dc3e293730d0a3b7c7898f311df63cbc78d8e590472186c2fc837f253d1f16a268987044a2a8c1588a8302124c543d947bd8f7a2272254c00f280608f432d84a9076e0dd43a5825115c112a6040865d001e19bc26180ff15d6034c06c876915460d9c1ba874b1a9a1ffc15582cd04a20b24010801d04aa3e7c8f58307240e208c40d886f11665134254948915bd12a690c91ff098a1a4c92f42b181c2037c536410f808a036a017c3a9038d003e32e80ff0102009426b92af007a12a400789cd139626e447887d724de48244e0895d215a271434c888b24723642007c66f01024abc01e86590cba3df407f87c50fae282c541814b001e10cca39400f81fe12a43e287d714162a0c0a5810f15d60db432e8ad101c2169c04080250cde22843a58931125a2994118822509364abc01e84d7018a195415682a921520954804942f131a036c0ca802f1b4e0e841d981c3156a1f443e687d327d622dc40188510f6a05ac0b8816d05c2450c08482b1001e25c4423925a8f8b043c32e8081176a1f145064bb58102135c9378d4d0cba12a433784c324124abc01e810f176a0d6c72f82ad04a2413c4454bb58cde126c32e80c50ed21d84834814b221e15743a1873f076648e48a98085177e4c8c5da515382962af455685a727d605c49c2510fa6f6196432e8f7d157a362c6ba858526b541a61128a7b14f2)) (q (ReplayFast.packedGroup 6 0x51742df906707ca222c4e8857b1ee5073688f81c7001e04f4a1e865d0cb21d2ca2e87c7103a137c0e688f512ba27c45018a0110ca28120e6c00f027a071c88f86590e9651743e3881d09be50f4040814b10520294007865928ba0fa40a581cd157e2ab434c80cd0af60e8c6408c7b0e7a31c20e6c00f02960db4112865d0cb602043b48761010a1d543e08fb7102a20ac1d081cd0e7e1a4c19c82430cde0b4c97c946120ce222a0e6c55d019a0732415c2d528c2419c871482992ba0f4c1e780210056247404e815d010a2edc5e084591765137ea1e865d0cb619643b5890912ba02941f484df1cbe29f49f289f2903b04f432c800f0e96517488f865d0cb60204128866f20160b4c97c80a528c20f9483394448f8f04f432c800f0e96517488f81c7287a197449b8a0d150a25740a580a50f8e0fa40668c7f18e611bc22c8c7b18ee161422447c78cb2003ca2e82510cde0b8416985bf250a0f9406690a28e97447c007813d287a196c32c876b07661f4c16b82d5292a087412782c10be202945529453215a353a26fc4df13e51c9e0528a0d150a275c0668c6e85c3003c08a87d2838f02044a4911f038e0204007813d12de0b84393895b0cb25174a1e865d02961d2c4be88e112ba02941f489810d324d7439e85851ad650a46ce474b8ed21d843a182d70b1e320c05292da8e4f447c09e8659001e071ca2e80810cba196c128866f20161f4c08a82d325f21d2c05285bf250a51841f280231b050b8688f813d0cb2003c0e3945d287a020449b895d014a0f944b04115801e020412882d328c202e48338114838f0204007813d26de50f432e87690ec20ecc3e9874305ae0b5412781c7292a163c82183e70be202942bb89490ec21da43a1858f12b2256c0a5901118dd071e09e876907663d5c00787d3010250f432e865b0cb219543b589a911c24ffc2fa413d827a1f5c39381c70cba196c32c800f139a23c43e383b911d61f4c2fa82d5139e26fc38183bb138603842d38777133e19543b582af28c2458c00d882b10524824402888d0d861b144da89c7137a0b8412a93d08fa7094416b47c78cde1f1c0e388f10cb61964007943d0bea19744e189cd0caa1dac24d87d3060220741ad8e5f27ee0d544da89c702d24a7240ec49b038e27344e787770cba270c09e865b0caa1dac4da89c113721a5c37289c702fa20741ac80a50d6a41d43b5944925f20a8468946e587de1b948ff47d3801e0dd480a874b049e0f9c84c47c78e4e071c4cf82210cba270c070800f0caa094433782d705a6126c15782c1071e1f1c1ad82ad054e26d403c88ee8f8f04f432e8251001e0b4c82182d7074219bc3a581c7139a273c3bb899f01021da43e389b90d2e15fc3e98dd7216e1c044e485590b7e160c84680a5215a47c437647d3838e1c9c4cf89cf0afe26e4128800f05ae0e8432e89c301c227343a886c3216e271c46088030fa51f1e0e389b48e4f02040e389488dff196c32c800f0ed60b5c16a8577049e094416091b48aef196c32c800f05ae0b54127825105822a942fa4571813a0aa20e3c1c7010204f44ad8a0d0cba196c32c800f0ed650f43eb8a0f11ea280c4f98a0106da1a5c0429387140e15c42fa881d014a1ad48568d5517864b54a084571941a27cc1b6865d140628049c38a070cb6094433792f9238e1d2a26fc9050ae1071e46a84df0dfe04f432e865b0cb2003c32a943d0fae071c1dc857706b6510c1b690151cbe17d453d830120ea129453f935f07de21b442b943e8aef071c1d0865b027a235426f86ff0fae003ca1e886f0cba19643b585710d2e052c3938243067220643ea87c70aed1c9e37f84df10de04f43eb865b038e0e8432e866f0e964be445d4571921221cc4a385f5103a0f8a0e3c0810cb604f446a84df0dfe1f5c007943d10de197432c876b05ae0b5412781c706b60db480a8e5f28a629ec9fb80850582419c53f945714ee0fbc1d38c1a838f093c1218777043e410c1f389470d2e052c1d487272536071c2b8858312562b7440e85f4928f242453c88730bea207405293e514f9235643784df0dfe087c09e865d0cb6003c32a82510cde0b4c16b874b0fae126c97c82af0742235406f88bb06b6397c153808511df0954066810922960b8245dc49b11de052c10f80cd0afe22ec9d748ef819a41a246aca5314b60db40a580cd0afe22ee0428c85039521be09e87d7001e04f437f84df127624e432d86590ed2197443785f5150e052c5318a6915aa19543b58ac9010a12949c3818f15c61efc40e8851014a1ad456d91430d320fb46aa9411178521be5348ad5150e094433787d705ae0b4c24d904315920ee40668865071e22ec56d85830ab11fde2208ce489bf1bfc10f813d0cba196c32c80810ed64dbc3e7886f0eee235446f88e112de17d434b814b038e4a6c4c2898309be20744bc86b50fee497c18083b891d708fc11d82ce91ab1bfc437877701024dbc10f813d0cba196c128866f0e961f5c97c896f0d2e052c94d91c7130521be040898a903b4f2c9f885c88fef264c2b847d3801e19543b582510e960b5c169817d07720abc1c4941b06b11f3e4c583a912dd1bfe9fa865d027a2bbc56984a1150a052c1d4866f14de087c25d80cd0afe073456387d3010a4dda372d301228506761b686c302e206722bbd2010202063a2b8c0a50d6a) (q (ReplayFast.packedGroup 6 0x48243b7801d09d51f7e030805f1c2d1f4e34793de8f8f3ab475084171d951f0622984651d391ece8e6917a8f2351c4a27476f8ed618849e494568eab361427b8d648e9732c4750845b1d691c9e7648ea108ae3ad237fce831d961b8c76746e9931e3f8a372cf5f0dc63d6a34cc3d1079e10e22bbc13f0a4d137e15d81a307620e7226dc5df061512760c4859a870b06a4a2c43838c3e527a1a1c4db0b3d0b863bd8c3a856306549d642398ae616e210ec77b19963bb20e6c643090a11220e3c7710ede191416294850172086a0e1c34304020e120dbc24f05ad04562c4873e81fb08a40db40818d2a15bc8e2400f81fa003c478865d1386273408a8b8f139e1f5c4dc89b5241a070c4df83a50e06071c4e4856722fa4e7485b400f839a03f408a8b8f01021f5c00783d100320f3c2f080210be2508c48e809d0d6602143c8400f8ec2197407e8115171e073400787d7043a08e411686590386517417083e7038e112415884a10746164435a91f701921a5c1c18a548193032467f43a3a1463dcc456847508e23dd21c1ca7712e22a02158ca7b157a2b3c1b68697010a159c9c78f730b222b2a0e1c1c301f908e65438ad514d22b2443287b915b5087608a81cd01fa2e3c32e8aef15a61284533821d156e071c4b88ae6843b03f449b81c3801e50f41d881c30dfe40520e6c081039a19744a688d701fa04545c787d726de252c0e1849d038e250a0e6c76101fa02044c48115171e262c3bb88df11c219744bf896d045a196c32c800f0caa1dac3eb936f12de25f40e18697093a1b94a2e82e113060f9c2fa87b92426260435a816302a20f646b541c78ec207162c39108838704543eb80fd001e50f4116865d0ed2068c1d891eb0aee07bc3e990430f4e4d3208ac76101fa003c3b4876b022a0edc3e98f570e860b5c16a949d0b2a424c127868507d6479ca4294610046058c0f7820d28920d5480a934c827b45f48e68972822b020408a813d1292273c4e689b9137e0e9438191310eee26e44e582290705060e85790b6827b44c407e800f030604f40e18a8315da1a5ca268659022a517432e87690caa2ad4532892d12622b441dd83a50e06067456f81c510a6224439485790ace4e6c56b41c58cba2b443b4917b22fa10fc57281a50ab64a0427086b515ae058c63141c3830612ac0c1813d0ef6168411281150cba19548e0887d03860d6c1b68a63202a29dc92590590d86234c83a8a7e838703f408a8183027a08948e0887d10a22204433865d04e619540e181c5044a470444088b7261e1afc34b86e90ef64c5443f889110fa200c2b99389100229641d280df155e244448a928f0fbe486a0e2c77b0ed219543d98ad5034a486c21f855b0ab213142ae858b15b61a649c641c3822a060c09e8225238221f4428877b0b42197432a8a77150e2984a1f924b07da1b0c9db413d844a03f432e87690caa2bac2558aef15a629bc09e87790ae610fc8e785b883070454040936f131225bc4c589871a8a25ea08ac0fd001e50f432e865b0cb21da43b581a3076247ac160839b0fa60b5c8218dcd049e04544e789cd11e226e434b857728a6331c79084611e79045689887690cba03f400783b123d6410c08a813d0cb2196c3e981a307362f641a28dcd287a060c1b681c312662b445728aed0aee110434b8f2083870db4112876901fa19741d891eb2086196432d800f0fa6068c1cd8bd9068a0b5c12782c1287a1dac8e09317110221f445b88510f66295c34b86ff15423bb41e8853d124d060e00780fd076250f40e6413d95d612ac5778d511509045689880810cba03f40078769076247ac82186590cb61f4c0d1839b17b20d144c48987044e470443e885111c503f6007813d010204543eb866f093603f44a489cd133e23c44dc8221030626fc0cb83a313961dec0dbc0cd2221060ea1e865b0cb21da41d987d31eae08742fa40fd827a0454337849b01021f5c118800f287a197432d86590caa1dac0e381c528ba137c0c1836d01fa23d45058a030ef64c5c90d89fd087e110450481b70bea070c05283eb215a1bb20e1c58907e106de3b887690ede177c12882d3290a518405c85590ab6008c10d858902fa431207ec36d044a19540a581b7156a0ac45688197074608e42d380cd01fa2a8c0e181710f9a4da456f41b782960db411287690ec21dec6e9918d074204043a1855d26c9060e54189f30ef608940db8a7b14a629dc07083bf032e03342ba88c503064cc20dbc2252382220c3da887f1f6e21f453d8a5314ee03841df8197019a15d40db8fce89bf08945758a0d14de2a142d0814b019a15d426f835b202a2adc0cb83a3117e3f3c3a491b10f99137e2ba80cd029650020e2c1c7027a0454337849b0fae003ca1e876906fa0ecc3e98f5709be1c9c10e90df11ea0db40a5893313221dec0e2421d8ec21da43a1821d0d0a467c2cc4727801e04f41d982d505820b5c12787d3287a196c32c876b126e15dc2fa9453043a1c9a26fc00f076650f454281cd9506242437f88a0838f0454337849b0fae104c040827326de141c4c4896f12b6052c4c382f30ef64bc48c6880d0aea50040b6803126810456007813d287a19640e3911f039a267c478895d014a04543a5945d07d227048569425019a31ca08ac00f0cba196c32c808104a219bc3e982d325f20ecc08a928528c2) (ReplayFast.packedGroup 6 0x3b6076865d092946de3678538a36b1b6c9bf4e7b9cf60c6469f51b18a8e1f4a264c061079a40fc3c484c924b517662ec925aa2c7143c8b151a389064952404c7fb10120bc2565c0311595152e323854b089d467e2418d44a33306d4869844aa32f02ec243844aa2ff152c5cc51718a362e828b4d2c509060f9c008801324fe103212cc2db04b1458e341915d8a8e13aa8a9c25d05d907260cb83a7039114be2979074a25f004c0228049225d453e1499342a29b14649df514b8a32320a4ffc9f301fe27fa63ac2db18e916b62d6917ea28715ec842514184ba0dea88fc519222b18341f55111877a05bc3ec510f8daa442e1bd835681fb12ac07e50ed863a3722871c5db0bce1ae20e1c3a50385436e2f285ed06164f5a235c46b08d2337217dc12d05f541a62ff82469fe7119483446038c0617f43038ff2a19737a4462c5fd118942f67848f2909f2353a85bc5db081d42be8e389d7141142ae1e287870cbe1dca851c78306e21be2848c6d106a92fc686f866c84b32fc412c508d8c3a18ca24ac4b9092941a61eb88a308ce118c6815059a9424cca82acd8f1f1613e47ec4e1b8cae457268bc0571c352b2e0808aca90db182468b886c89a304ac27d867909a1414e02880da91674bf415b46358bfe0a4c44f91770c69206e958900683870d8417b86c50e06070c459930e8387206c41381c2a09b0694116858703e5412e3678534a0531ab435285f48ccf0f143338772a02308ac06b81f49c7b088c88a41ad8d06144c35841a9835a06a2318c0451c79111e38785f5088e1562043c631010d402e340868324e53ffe0d7871707353f8630683e29fa3197424841a9835200b27e6ceff170932260098c889eeb1c2c2ad4a63835e45023acc7810b0a49b4531470f8e1e1c4c2fa4087810e1d621f4c05507d11d661b787589073181c41c47598eb207fc103874f20992d3638d8b4c9ee7014405b80da9e7b013c8184f2188260f9a78bc3f516453c4610885389dff140459c4ef98cba2b42638c78518e13afe1fa8b7094bb0cc452e4eb789fa2e12754c511219520e627b83db10723a762d185a50cf2132a71ec0b70059389e93e8e0e9c3718441f343f58b4e16941fa4e159072383e2d185a5025613326eec06107ed0bee33e82fa9baf00c40444dd38e3e180432942df81ca0b7a6d3d1170bb644b26cec6a30d5219926cdc3c30da21dca6c2c65f15a1360e3c384c10ce506d606081b49aa712e407590471a8b01d46a24d519ffe09c26a6ccd719c6105c67d4d458c5210324b8d30b12e12bde36b853a95eb2bdc6898a890d2e2bd2690cd951ad2115c6bc4d138d2a4e7a66ad04301de1132665ced31d6e118465946878d161a1c3b94cc7866236ca077c0ef05d532ee340867f0ee5321630786b88e2b3dec38a864b073932060ac815b21cd22963c384c100b91b3632b825711491b2e36686cb0be931c636786f28f7b12d432e919682af1ef40ab4c6f844a477261dc6ab20a530762c588b8811f1df439f408d8d9e14ea000c08f000202324c7cbfd1d9610947504277931e09dc14882851b41306e2049457180318943b94bdf8bba17b45ef4bfba4922b225fccf111e2d2fd630883e897bf1c24a414289a48a00b4873806905d909d613a82891c4d027e00b801f013d2ac62948ddd0a4520c61d28ab085bf195c8bd883105bd2f1634184e497871a5c56d495392a63e5a446c88d1d412ede2f3942a929f253c7518ed50a0634e24c7ce87131e36e25dacea3084a2ffa5d0c05507c92e663238448972716543a24b8f8ed21d743364ae1a64e41d256ec75d0ece1bca338c7690eba19c256bc2dd22f620c6418880695a31e0c3394acf8c1613e40959054959701842fc82990c36107c9544ab39fd6107c7d44aa593ca29241d38a389547140c46a4aa18c024242460c60b118121ce0f488728b8f1e042e34a6d8ef65132283c2250a0d298e385935894c3195c8a14a5d806a348252cc6052485295e38793d294ab1c2c9c54a098db64cea4ebc629263526de32192d8935305dc8b44993876a479a34cc699215509de70d82771b892646311931e89131224904498f84f6385222accd508aa1194236845319a526362298f048317089c0c54985822e10d24bfc015003a02824bdc643089111564bd845508ce3dd24bdccdd08a233b24bcc017003e02824b9c06b241125c66e08ecb04f638624b0c06911412566108855692a73f8427c8d9a929f253c69f84fd1a61253e28084ff1d510476075811c929b3cbc1408e2492972b4c8bd8a66928f188c13548d79d063cbc14c8c1090cb235c43249438a1a320a498cbf51d0e0a1c70a424b8bfe107c030824a925b300c1498dc6922b3c8c60884271e5d244611390da91df2e4c2128cba91d73a1c73f842517e9238e5cb8b99082e2e823d2c2db0f49235e6d69397178923565d8860b00864662462c6071c1d230630185fd1c1922ee2ff86050c163e52456c4511c792286311826c8f4b0a1c3d2488d9d9e140c69b4873809a144487c486f98020a445e3486d8cf21a82432cbfd10a7386413c8dc090573ab45fe841f1d9520a65fe8ecb050e386240ec5750446453a406c80d17f63afc2128e9e901b2034210842717f1203660084231d4920065fe8dc105263b2a2e3c58f0b8d1e2e20492090ede20042a491e0849700d43c5824a9003)))) (q (q (ReplayFast.packedGroup 6 0x12fc499891d0ae64ed4440887d109221c48a4892b25a20d142c58767124610a41f791ab124d15060b783bd0fb647620fdc3d307aa15020cdd13b114d017632f8c2d124223842f8802b0bc200641e983d503f624cc02e891714c624ac220819b08f6033447a822d09be0ec40d182bb1bb61d9c1cb82e9059e41fc818915f0611066e616892103f624cc02e891703360f541e98a631256110447084a1004e0f3c00c83d101b6232c2c884df0432248c3b3853d124e131c7b78fb107b212ec48e447b87a6339a0cdc3d507a6298c495844111c212840cd83c519ca12ec23d891c878b009c00c90ef01b5066e06280cd11ea08b48e5405d83f624cc616892100ba066c49d88e109421d641e2847d91ea1e1c3dc88d888f70f3c1e883d319c2334c20b8cea878b12ec48e88e10042009c1e7801907a206cc06680db11e2027404288e2833701740fd893311c230b4490802700320f4c38190ef11ea036c11080cd0afe0e9c8b68ce90f9a1104413902f237a24aa02ec1fb126623846168921032e24ec91b805c832f23842508027079e00641e987590b2616142c784bb11ea036c4958923123a033422083d919a501762ae83bb185a248407085a707a20f4c1ea870300ba23d40cb83a722da1f3441388710f3a45240b4892b205e156c3b3853d124e05c4478405d8aba0eec3c38c2d1242128407085a707a20f5496c892b088245240cd887510ee1f6442b816908fa017425d891d0a6e0fbc49341fb91c230b449084a10be217841e783d107a60f5411491290aba07ec4958a63122e1d341e2893b0ef21c0c2dc887f1f6e22448b5847b117e24dc8b688f50b16248c35886950e4a11647b5516d819a07228b5d1290aba23846168921094208a41e2893b0ef216e443e83d507a607ec4958a63122e169c92585ab126e22fe3c190f090f70e9448445ab87a20f5436286c3121e480c49343c587aa0f4c0fd892b14c6245c1dd85ab225215744708229185a248425080e10b4e0f143bf901d0e16162447a8773124603340cb887b126e1dec45f814d11e121ee6cd86cf121e249c0b9916c8e9b44a42ae88e1045230b449084a101c221ec3a6847f10a245aa43dc8e1185a248425091290aba08a496d81fb1256009c00c83d307aa16e443f8fb710f624ec80e80db19cd21ee1ea83d314c6245c2ae81c910f54b6e47081fb12560f4c1ea80cd10f723d41a2875d21e107ee6168921225215744708229094203840fd92db0b7221ec43e52db8eea43c243dcc2d12421104428887108fe45243a9891710f60aeca4d88f483f723841148c2d12421284013801903f6036a894c8e1045230b449084a1004e006496280db25a224ac0fdd0f10abe30b449087750eba16e426f887d03f6245a3fbd2d112551d66470802700320f4c894875911ea036c49580cd0fed4b662c392d097672ecc493523d874e48f291bc22511e130b63348c2c989b245c3808a63125530b61e883d301ee1262614c6d10f292ee6108820d03e523de46c892311ce23da5d9c6cf235523e67ea8f8709ee3f9a473c8f911cd24fe27c8d8a91f34b442b68565127d23de46c892311f215b4473c3cf07b23e1a46cc923005600841e78019246e43bc46c85c111ee0274473815f010a2ee45d98c2d09f22ef25d9c4f509e22eca5dcc3cf07aa2ee462684ff185117063c385c0a5a306948de52c5879e0f4c1d152b787a20f4c32e84989ba30cb46e852a58bb6179c5f85295a2aa2e840f84c978f060dea647cc8f192d0e3694a838d1a8a1be4952438da52a0e348c38f8321e21e1c9c052a5a52a028a6f6c2bb1bd9127624e859e871b4a541c680a2a2671a1c27550ef8f0e44226edc3b121dd0e3694a8ddb071a1be403593c70142012416b85b107da10342f2912f076619bc24d92b69bb74a54035897907a20e3437c840d0bb6179c52284c10f0e44ca4bfc3a105ad1be625c866e871b4a5403580a100920e344eb837b04e916be0d5949887231bcc65286f884fb19241c882c484eb09d413e8dda871b01ac94a92a5091212e408b806b252a10342f3878310c20adc4eb85af014225fc024879524a20e343b94a4f8ae615b452752b7945628f452489ab148a039432b8573272510a61ec8428872b28ac5308a3c871b0dcc8da830b072a0e3416752a5a52a1e0c33989738cba25ca8dbc35f146d0ffe1e883ff254a46da958d42d277120f6305883c8d731a0c35c52a99b22346c18d8d46a53f0d3c9a8529d8da24a6e3be86f8a52b10c4337525fa30e509c92f528fa00e45dc31c527d8bba4a5293bd1b524db04fc82f4f1988b23c6292fd04305d137be05b91249bdb0ee416b48c18d0613aa45dc8bb118237bc2fc8deca4a71a8c35485f4907b010c41e83daa493380c3718e06a4774b8c7f452138006445a907c75f0a7148364e783a5137d48068c39042a3ff0ea455c51fb8ed20ba26b9c61d24ed0ade31286cf0821002616d863f1ae6002415b4ca58546493a64ecc9d05b632928f7c6d106b147a652f82ef1301479e2cf859b0a8e149a8f0d1fb0b3d47761c2859aa39f147497951cd9c4a0b6c72c44e387a20ffc0bb853909c617d26edc2751b460a046ed4275851a09d28e1c65f001d185e16b80b505a10dfe3af861685730dfc95b82b89a2b182c68a51c18cba51fa176c0eb05d9125604e8049054d002e1f2800b07c5) (ReplayFast.packedGroup 6 0x166c53183b884b71de46a4422f88b23d720fdc45908e6339a0e4c5270e7a148a09ec6d1214503b66158c3d08b2315a075cea108b23ad202ec61f04b500ae8728f8d1b2213e47ed40278ece1d02010c27504ed006600c83d1004e24cc01588f50446008424d85750b6a21f4428805d120203ac495917d092d03ae0138933005623d41118021093615d42da887f1f6e03b449d83d307aa298c0fd85890bc2245a015c01907a2125c1e980ed1276295449580190456008424d802700ba24040e489170e1a0ed40d180eb0b2a00ac8be80d71eae248c42a88670279072602e890107a603b449d8a551256008424d80271266065e2af93a681d70ed40d19010805703ac076802b12750086075802712660064076893b079e0f441e984931242128c01088f514aa24ac2208fb51eda00ae2ca83d912450086013893301d60f4400c83d309262484251805d1202039432b85a101da24ec1df85f1005600841e785e907aa088c2ba85b510fa2144240917d07de24ac4938a6303f616241e29203061a248c0ca8271121e0f643ce8e31067a3b9a075c019123a03ac1e883d30966124a075c027126603b449d83d307aa504c075892b14c640740fd8589122e23d42ae892304461d642da40eb804e504c4908019088212fc1e98fb2804f0064076893b0f0203ac076893b0b0a24ac00c822f07a20f4c209802709820062075c4bd1239009e24985c71242248c220874c803303b449d805d1202238406f8019039215740758933045211ec0138921256e1f642588213041e086448e85b511061ed41e281971246165447a80cd09210f161e983d51ee9065e076893b1266157423d82290b6a220443383d9027a13bc1e883d5125616641e281ef032e050c3b385050a7a131c49343c58b3203b41db893a832f03b47ab893a827b13bc2ae83d307aa1a4c398873d0a16156c0a1890a804f2384075893308f608a40e4855d003201744808027027a24aa013c0ed127611ec114855d00ba009c2f783d307aa298c80e82c5122e23d406682d507424542075c1c901da24ec075819712410726962801981da24ec47080270032036c1db81c9124616543a286930d560f14499847b126e16ac076893b07a6295449582290abe1dec2dc8881116e510c37341c987a603b449d8a5512560edc0d980c500ba24040e48593126608a423d847d12421c943ec84b112391c9602e890101be0f4c076893b14aa24ac0d983b70392164c499822908f615942da88830f6a124642b810888fb159409e41c98aca13bc076893b0efe017448088d911ee1d0c499891d0e1a11ec413891709624e9c49040ed839223d4248872901da1cac23e858b12461a6c484447d87a211f43928497892e2482392c92b09220174392890088fb24ac248872908fa24cc3bc805d1202238411485b910fa21443ed917d12411f6e248872901da1c6432e924128451cae24888a50e5311f449981c911ea15742b087f6892311f4395447b8936129c3ec892081db11f44998779039223d402e890101da248c23d92d1258a24ac43d88e1045216e443e885111ce24748be88270962248223dc0ed08fa24cc3bc847b0e320f4c1ea849111c208a42dc887f11221ca43ed8596892321ec076847d12661de423d871900ba009c2f783d307aa165c5318875058a21fc16a889107421ca2076c1c911ea017448083d3114a162c495849111c203b44908725960221d2248c725039223d4452858b125611f4499877908f6017448083d3045216e443e887f10a222448be872912420e8495b8213041e12440f7851d0191124623e8933039223d4452858b125601744808779045216e443e885122fa248432e83d307a21244258891d01be21da452c47d12661de40e488f500ba24041e783d125a24b1449580c510f6238406f8229266216e403c887d10a2209c8be8921096251bc48e487b8392035c47a472588fa1c94395c49b0fb2504a392c47d126615cc3bc81c911ea11ec02e890107a21c94968892b104e21d443e887f10a222448be872b12420e8424b84b1256e238448e80dd201a08a443bc0c52662215e04288f0904f0f4c3ec8fb512411f661e883d31fa11c9638c847d104e14fc2cb89330ae61de423d887510fe215c44881430e561c9447889090fb2508a43ac47d276a24ca42bc47d126615cc3bc847b079e0f5443f889127aa1c92413c92b08fa24cc2b9877908f616cc43f88910e560f541e987db94c621ec48b47d986462eb45d9447d839223d496c892b045a11f42c8892301d6248422085c90e9911f60e4847c88f70f4c1ea8703189907261e8847b0fb2125c49982230ef215fc02e890107a60f5449094130b7221f443f88511f6e22448be917b1256298c48b81c908c248f23ecc47b1266088c3bc857f03661c6401383cf00320f4c1ea88e101b612ac1d185b90b3621fc5318fb722da245a23dc1b3004e0f3c00c83d308f6115489a80da88f703ac49081b3004e0f3c00c83d3098212ec47080db123a03341d1847b088224ac2c1936d124503ae1e883d30cba12d4248405d9212017488280eb114a0172075c0eb22de245c49d88f5185a24cca0993208eb321fc7db914312111d361e783d3123a0f647b845858b0a07ea2f0c923210a2422075d16f127601740759165122e08ac06b811d00f242cc24d8c2d12420f4c1ea865f1b06)) (q (ReplayFast.packedGroup 6 0x1d8c8fe48df8ec6249a46dc76320ed1fbe3b187ee90df1d8c6ff47478ec61d1a3fcc7630ff119d63b1867490a71d8c81e47738ec61dca10dc7630435213e1ad9123259a21ba409c763039e19d2404c76319de103212cc12b079608d405782588ea719e465c43ef94fe0fbc53d46fd8a364bca366c2db10111b2600891b88d43011c643467b94760da44e04673808e05722a2c8830f6a042a263c171098d00960128a9a88ef1dac92041998332110423b884f10a221c423f87530a89125e11284968bc70a441478be88b1306642d180e120a212422b8c813133d14b6364852c8ad7004c82e4495808a469223ec9d7238d0e0624a80a2857319ec300871f0c7e1a84454903b02460ae2081ccd302ee14da04fc5730ace2a5a012c9f90ad62a5a00fc905013e15c401285890fb60904014801f0476178c11e8017013619cc23e838111b623a447e810306da0dec6dc438187020a0c1bd86cc8ce715c46ce409f804a19743c186730ae2027c2b8823b047a219447d46cd904e090411d823d0d9a1bf416d8da31c520c6c71047b788ea3a9a2b8c0250ae21d6e258866e8ce712c433946fd848208ec11f8e551b620c6c72e4381848208ec11e8380820711e4767807f010a0c6c19886091c2634ac0ae816303ce13bc65481031cf2401c41e87e31cea40fc5d7902b1ced11f6120823b08f91b36120823b1d1636e418d8e728b13009432e87db0be61b3437e85e30b121aca37ec0250cba095c56884b11aa51b3648088fa8b131ce4336410b8452042a23ecbc723aa2fca1c0ce131b420c6c70f4341844215fc8b64025a262009217bc4d50a6d082669f8d2b06363422012c02505ee1edc46f82090fb60edc49c4209904e082449785a104521de448f86fd121a195c23e88fb0b1208ec11e8852841308244974257847608f415442098fb6247c10483b11225082641386570dfa1de411485a101be0efc120823d047e0d0447d82570d9a3844709838104110d063bc82290e320d043ad85b8868308ec11e88830f6a406c81a42f78f6e1f6c1d08827047608f446f8d83123e24bc2d3865707620edc114891312722414381877908fa243417b82a706b623b40b7875b068111f641383bf048208f48da847d124a24d43619081153d15c600f823b047a005c2b84d9d9b06237a3dbc7b70049360e41382ef11f5354e00f8017013935269d284908f6f1e1c3ed87b72879341e26e81590a4533be039919499d706bc38b922b09d20e6a674c4b1209133963518bb281eb03d4016408184520202670c0d901a6243a66fc73d0d064d1468e4cd38a6a471c3698308901320249654c81a5420fe2626ce0508b237e2503c657279d27f64f889fd1406386c5034c2d8a5e35145044c018ed61d8437a449781c205c40428481092d1e4e2c185c5041a062231cc3b703ed18de02a81350a2a058a02ec79300b9172e31c85cb0c6d18863108c00803300649294c0f80324a925fac019237d2fc600c90288c63006431844478032111a387c0190e1d2ece00c8bf0835300640d4428980320a225bdc01919012d9600c91908d9700643654b018032451a538c0191b39257600c895c927700648c94937803237da499c019281d199600c8664925700648d949298032489a331c0190cc5249e00c91a69247006489f49218032437a461c01911851d1e00c8746923b006483641f9803207e2383c0190e0d245e00c901e921f006481046bb80321aea016c019005917d600c85f481df410c8cc897b01dd242e17282d2921343b46db4901847608f44b848ff8762057247bc6cf0f29085e10a821690ef090411e91ee84b7177c43b42238446096a248c567092123d624d8ff2822b1c2c08a48f1897e354a366c2ef0d99239e05a947890eb17cc43a48698be621a23ecc1a70fb1231632f91528c17182c46248e3853e369a2d4c5a921552386216916891b3015c5fa48d1a2622d92466d13116f5229600c82d9104e439a3c5c6210f1521ee114933090ef179ca0b48758daa51520c6c3a9031921a636a88cc84970a4c12548539b5a214a34fc21f0d3d188e31190f2900f434c83c480586da4c5a3adc57312710cfe3c091748413201c4028209067e1d6a37ec6fd0e021c0c49448578f0e1ee223ec241047a0dc423e482791fe1fde11e823f16ad0096012943c8fb708ec11f82d08e9313bc00183eb21791cbe2f486f70da20dca396c72f0e921cb2240c3ef10a221a4240875725dd1f6617f839e8eb307a405b91368e9b2bfc50c856b15f91cae30585fd1b890e9e1d38a868e53088c2ba84ab019a4cc2392c18717f917c620f8f028bdf195c53845e98f061bca2f0cc0f082e30522e3c419084a3c522d5c2c90559164e3c186f48b13038425390a720c5161636883568a7b1de4880450b8ef616ca282cd0719de3ddc2308cde893f3d3c7a88f4708ae3d8a0cbc49f032d131e11392f0898317f46f8861b213912f62ca85228967470c336411d8456035c08e44a386d20dbc54244978f5e0422249c8d110fd1246220905a845f3d341178f42842f085c3b9447d8da20d4a23dc6070c023e2a20acf4b082e3d6a1ead3a9082a10847d243d38b4a168c26943d18396088486743cf8466181431e921704990f167c383b59f7611647f2433d895608a487e430d865a0cac6c84277a0823c220fdd1f703f63dc42308cd684eb) (q (ReplayFast.packedGroup 6 0x149c8f391e10d7523b63c190f106e623b412b88ed06e60d6c23b811f097e12e424d92e90f061bcc9208c0f0cb22f2c5f885ef011a4f246a28683190a0aa22f7c5b1081217bc4e3888b0ef22b0458384c691db0d6c03c866f09363e4c4768939273224327c9c3730cde12e4151878308ee49041698c0f0cb2410c04c86f3179607ea55dc77f181e19b432c8aba9f0302f41624f759f263dd47c0875495eb222c57a8feb1d9e31647f68cff15963ea24fec5ef044627f20e3d2e9038e0b4a7c1d00f20611b3e367929a8fff09747c140198ffe1dfc3b29231181e1bdc3f78018a2eb3cbc7898003159a107c5d38c10a2db24843b9438385b60e0a2d6c5ad0ee545ae6a2888aa2d31e0c6074909828624228a9c77f0e85454605f844aa2933624136514798a638041458ec8a2870a641468bd086f30de4741513f8e1a3d5a3dfc7690e8506460b8819109021efa7a0c50309f63d02126d26304990fc6a1b83f0a26748ac274906ca25309ac437c76510dd0fc61f88920879f0f2c1e74bcb97e23f8223ec47d23692a9e10880c3122d27ae2af857513d527a6274802a8a830f0c48b802d043604ec1ac40e581ca15022f7cac915aa2a9c57185ef14d1271e4e089c71395106e20d8ed0909f15d42b689e88947213c5e5441b97fe107c75743d5a7520f547b3841b1f110dae251912906d62732894d129150944c61b68a46a2530dbc4dc51238fb600643a04ffd850e18747fe8c5e9c83214c4748526915b39044568e36a01f183c3794c91a01e3242880c60d07cd403e230900e9e8f3d1c61184251ec938168da8d45238d092e62b8fe91c0a092c7d34e95884a300a5fbce9517ee10947464d858c22413a478d27111e236126b8c5fb1ae143f695189c0a1ef3b2c2108ea0a1e71bfc5424b0794f227040a88abe957700649704a7396262c1c55d93a714e51d36511874ca1db2bdc13850e78476014c4d1815912524b4a872c0411a11437e1bf8354a19f23141ba50cda1520dd2859d383141542ae8ef9046a14f1b541ac49a98c9a17d2271d2c109c626a21a1c3430b35428e3b28772a13b02dc24c4acf830e2b3a840c4571f7d41fe93690749edf0f043b987f91edd1c46388839ea0ef1d9c83b46cb8d961bca83cd3371fd1271e4de89c7136a17bc4e150778c9a1b52836c7172639209e32c882682ff006c0bf402f829600ba831d0eb04e1417683a87e08d0f1a1c862505b95061a5c5755051959240f653c8697158d40be57090e8a05719d40ae86c9004603e236ec9350d6e176c36e50299b1209a2810c22b03e1407e02885dd07cd406e4378924a02f08ec073805303d624a409a8d2b0745404608c811104350a2600d82889fe7410c9a64fd186e64c427dac40f111521665238a3110b226aa7d9c2e306b13ec60708728886b0e3421a4f9b869a1dca081c79f02053dde27f87549eeb1d542818f92833315a40cc4f6f8e2217d2144c011051116b62d686d70be93db6101872886c31b141b082e091574aa445593c31c0d020611480810ea216da68ccd1917393dae21c843d096243a2662c2271291300600c8c0099831b8461c40018202000265eccc5197a11746604f4f8e1e4fca6bcd47b1af131de6398c7f08b231da36cc5030a023e1a206c62108191b5636c86d50be9333e0d48558904f2fc497046678efa0b6441386ef0cce0062323c6470ee5062e0c5930499931bbc378877292ef380c6f484171be525165e88e03084a37a20bfc02302fd10de4a28975086e25da5cacccf172a33221afca9d06be27027a5c0b901f11aee35d892901853c865f58e69084a398a78ac0370bfa4b9a781ccfb281a335a477c8ef19853c0698892408dcb1b9477d4ef5a0861152773d04303f53aae87484389cf71d9410d8917124939e61378b651cef245c10d4289803a0a220f9c213041e07ca739c1e303ae086a6d9c1251b65331e0958cc69a973c041988d4a972b10945ca4e5d854244b272ac5db04e138c61a39270895b12b45414de38652378a714c86f04e13886099802c9bf31c743918e98921337e448446b98c1a144c35c4dc9864a0ca46e44e1f8cae486a70dc0bf0435384e387855293fb27f45004e1185de294a6ffc2d3071e0b5a6fcc3311cf522be304803f115d37dea3686e09bb748ac9424db78d9e4f226d8c3c9079a3aaa6d6c3311ebd240648083089b4f1c3c2ac4da391a6448445c48aba5520cc418c8ef2852f1b8c9558297115640cc2e54da1987a2b2c7cd4cf38a263f823e0ccf30f823ae42288ea69b3b12e482447b38f66229a6cdc1750281365e24190e89b1301c4036821a98d317ec2818c68827f04fc34792ce9b0710941498d14978b143c5e2408b80c20a6c20f81870066022a6b9c61100ae3c826b5d22102ea13b2303c60721ed358614c8d728a3b147492e4d538a7205dc0b14d51808e19d23aac7551aa2362427e8d609aa313c42798d6a8eab1d546cb4aa386622a8a695c44d0896191c2ab4cef85ca5182669c21b16ca19d265dc4310a75091e30282469953405c51847638ec633ba60dc763234912563b184948c431d8c3104bf38ec64ac25f4c76322652a7e3b1929e8ccf1d8c3334a978ec643324fcc76328591a1e3b18686926b1d8c65d49278ec6306a492c7631aa1247e3b18d9a92271d8c95c49058ec63bd2480c76322f123f63b191ec91d3) (ReplayFast.packedGroup 6 0x91c06487e30dc6048c7788e3f1b19062e08f80e516ba1ffc04a866f02261be40e482d320860a9c132943d023607ec93285dd028239ec2d783c3043605a4001918b09362e3c03c81431aa218dc28d83450d76003c3368775189226fc1b6818b15d51aee7648cb108be3ad20e4c11f16ba03943ff8091012a1bd437c88610cde044c08d9231287a0f0c14f948f1a2e0d4c108817503f6410c16a88e30392426468b8b070dd907260e494310d7614a460e8526960f13a458387c7001e19b43bf943100562712471cd5128ee058c0f5868f23751bd6a1e90751412238c16986f9127630b208fd43d01ca4ba408f90910032490415686590de9047e08f84b925d22d7407282ad055648c468b82511a8a0d540fd91c71116410c16a8c8b0dda2c1c0e48dcd1825322e7cc89a3202e516a4e4c55b0a1a369a4dfc9c9137e272c4da8197138531265298a7715022a0c0cb8a7a982714a42938547117107261d988d3039127164e28a7d06da2b624a6cee705a524de53d917b14a51fe668b82ac823b3c9c783846f1e49039649b811d04e6039437c8b5d0ff2528415582ad1a8a345c07d894c8ff304745ae86f9126e03943fc82ab202a35145544aff858e50d2554cc111e263cc465f8f2f12e72b2c74147f98df2039449b89730cbe1fe466a90151e3641ac7984a398c1a2e9a4b9c66f023a02445ae80e512e6345c5d38e55054d25ce49b80e5288d253680a8f091e5e30444458f151e2507f62b98ac915aa273c0fe8aee928f376441e8f0891d70b041cf411d823a24dc1b2411d823a1dfc072866f0cda2d744a389b711d5251e08e877f21e219b44a38d9d01ca03ec4a68931147232fc7989043182d253608e80e50efe19b43378b5d21e225cc4a69175147525364a3894c93df116478e49299e6e3c2c2328f2491df04ec10d47f9857e444a129c76512690476072811d04a6035ca5087f9126e2d7437c88ef0592345c410907306ca166c6098a4514463cdc78e84591e1523be12986f916ba24dc3fc80e506ca0b4482188eb80063cc478d904f23f11fe612994a101ca03ec33782cb059a2d74251893706ca28ec51c8eb322e9094e08e80e513de3e6408f84b9097e2e3ca1e825305ae0b541cd8d170586410c37a836526991bd69188783181e1bd45f882578d0a3212129c9ef023e12fc7cc811d220a039407d82571a2e0b1c12987f906ca24c451d88ef11d62aa4a4b84251cae2bfc71147f9a87a48c43c18c0f0dea1fe45f8892884af04741d0923113de047c25f84b9220a039425182d320861e541b28a3b04ae32fc60bc4611e35304e2cd885917b7288c859485998263a1414c8f3484af128c08f917510b2095a4f7c0e513de48c43ca83648b2748c4927859293df27bc0729212946f008c0d58c8c93df04741e080e50cde37fc08d88db23ea426208ec0e5126e047406b8a3706ca0ee45ed82c9211e2d7488989ee98173bf473e8299181528e67418f2f1822396457f8e24946f528408ec93701ca0d9451c811f0972305c847811d1fe60b5208ecc171472039449b8365077204741298931146d305e51c893701ca2f6e2518a3693df094c4f74a3981ca24dc1b2921301ca24dc1b2866f0df20b4c8218a370042431c2ed8ba7269928de5238a37147229240e18a3090b321645244aff80be18746454aa9981a11cc60b4aa588c23c724a6c94d1d0527be4988aa514763bf460584251ded24c65ed8930926f039478048f18af615fc5864257a4e2219452240e586e6039412b89ef01c917be22c8f4c81cb03943ed8373226a17bc49b80d706ea1e0c23b86f329422d743379241181e48e432c89b717e2167c4788f9f290e127a478c78308ee1bcc5ae9239226a0aa44788a6b91162b1249bc0e506e6271c1ba893705ae0b5468b8ee693a744746ac8de106323b8a49bc4b91df1050649b8f8081cb0dcc89a85ef0282035c16582cd22262d74a5086f90cde04641ba82a91a8a08f43b28b8f24620e843c19241181e1bcc80d8791077219645e58195035e222c50c89d315522bc45358a8f0e9a169c072492f9892324a0a0c375125e047c25c8f9906e6271c89a8783246250f49208c0f21e21bcc32c8bcb17e205041dc859f12522bce82183a292530b4c84f8c84828350f408f84b925d23e6411583b128b6071c1278c8512521a0c3429017028124be89a85ef125e3e4c1ba49f78b3e0e8a2becaff14322a3c2be8af28d231c3c34845ef86e617bc4fb8257a9420dd412b8aba9f53518400d907c93ef17bc4f7d43d15760dd21d3c3a714ed142e5118a850a1621f4401887113de124453d49ef93de281c4fb40ff81fe47fa248ca8709222a02476c5b111d927f644585b10b36288c6298f871f463c547f14939921e14e2476c59b14463f8c7008fa3229e314a2f7c37512721f6c1b9878308ee1bcc47680d116ba528433792411b3a43c46079239093619645f885ef13fa3e7e1649097190927f63c180d70fb611dc37992410cb2303c5f88a1f0b62167c4fe8c528bdf0d6ca3082d1190a1a0c6db85ee93fb3f8c07d82a91c0223c48a78fa2938f12fc8a2493992720dd24d4c921135124e649c82cb22260dcc5ae82cd01ae03141d087830cde49046ce94a10eca0aa424d8f9f202223c40ca808d13f924e64768374921b16c42cf8a1f1fce39147648e6705b64ef235dc0950a52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d7408d87830276039436883c30fde009402c8b8f21e219b432d9123076602840ba80d501a20b340d7823d157506be1ac886511f6245a0bac11b027650f455d40a1a61244bc050413b81ca046c36880250f0601646ce866f16ba2e3c878866d0cb619640d78211043205e40ba826725d2516c473813b1245099e1088117014247d44bc930d287644bca1383b104ce1bca0d7c6d127ae0f0c07d887706b235144b088a10022006c036945b09724044379808d24722fc46d7850b05a23e040d784be8a17167c16583b9226612fe4768a6a8973509c3798bcb04cf2fc44fb424788de3af208dc11b01a20354012805901ca48c41bd822b86aa4f7448b41c7848e291209dd4350fb5047e9c88c548237009408d92e901ca48c408f83548243156c2ac850d0b3d046e08d804916ba009402c80e5014248c4984411b81ca009408d84b900b248c41699309208647d40fd411b81ca009402c812106f6437a012c66f023600943c180e507861b4408880d10482035448b8119043601647c182670276071a08dc0e5004a016408d878304821b441158301201e2eca205c9c102962802115c6d1038e00547c141c78da22e7c379411b804a1e0c33690f10236090416b8389038e08ac55d83b8823719bc25f80250f06090460780e500b2044c08d90f10cda44b432c934f261a0e4c88b85930bbe0d24185931926a60b521c9c2d307120b121c2cbe70bbe40c2133c38b07260b420d8c4f51eee3e12012c6f90049047608e846308d23c3a012c0e5070a034412080d5122e047c9188357078619bc808813b1246099c5ae8d45171e528406b805901f6102c0d882cd211e40c42ef860f06163d5c410802513fa2912012c59b06d600920d8c0e500b2047c918838501a2090406a8917078619bc80883570276248c133840b03620b42205c13b0726436c7c041b1870a528408f84a301ae035464380e516ba03441208917078619bc808813b00b20e2c99688d307722e7c0d885df0efe04541f3802b147d0e1633784bf023e0e14072923125d20d5c6a28059081511ee00d826c87130b4c1c482d688172aa41f0c36b135644c4518438581ca016408f866f097e48c4120838500d2319c8fa804912990e169868b010092012c4a6402590b21d345118b1717f2009434b8aec848f272c1b78aea834f0dac33d8a3282832b6c1d48a04823f0dec02cc6f916ba069c3bf80e5023e0dc41c280592942035406881410fb6245c3ff83c324620d6414e8246834f039408f838500b2528406a80d102821f6c48b80d70ffe0f0c07d866f246240441ac8263053a351449181a905a2069c4768f81203e29aa1c2c11f00b252840a080e506e240241f087db055209441c243e181ca047c02c80d501ae321c1b89009294203440a087db122e0f0c07d866f055240441648d17286207f429480bd049600ac53e8bc315b1092e347934511a507f62cf859b0a92149a0a0c6f9023e0164a508b5d059a03941b887ff078605043bf81fd048f38145ae80fb171e19b4493800f1d5a3704765914f17f907f60a0805929422d7412082468283039402c80d729420b3416583b9171e0aa43ec823d04c6248a05ece6d18b23fac7c68e4b0f4a3b3a04ac77b15dd01664e380e5023e0dc41ad87ff078650f433792310df2126c02c807905420a8c04880950236044c16982d70a82410c05e80230582086c0b4834902fa07ec932918b0c1a177c12583b903fa0504064c0c91fd907f60fe90211156162c62441fd828618dc28d81fd122215544df424b89de19bc089811b04e61c643bf83b7022a19b46a884ed001e22ac69b8ecf1d86370401f886c80b31be44e380e5023e0dc402c90090552345c773824a870b2e3c3bf8f5717661a9c8f2424b81ca047c1b8805920120aa41278251138e345c37c943d0ffe0b541238dcd0496439c294852711a60ec4152d1e703f5092e16a92e91f320f0c57a824b07622414469905f0815092e643890d0b3e15f47818ff508e211d47c5424781ca047c1b890090552093c1288d170df21ffc13980fb0efe0edc1d9866d1766321c469876f001e1a140158ecf1d422ff43e387df08f641ea0a0d05b15d9039e0c689cc80b34ba47cc866f09361be45c79231287a271c072811f06e21ffc07d835904aa3fec131829d1a8a0b4c157904300b207ec30680e707660b041d8814107c200b41c2824682832e842cf88ab0ab2142c54140e780b2039408f8371138e1be491892e906b235147fd829d05a6410c0fd860d0bba2e3c3ff827301f60b14009802301ce0f94a2d815d09de0ee45c888ab0e321dfc3c7824b0cda143449780c9001e21b476140598df2047c072923125d20d6414e82d320863fec4e38d4504ca0dc47cc8b8f287a1ffc07d81410026016416283b3076207ec1f189c9048f23b454181c98f22272c5768a0b15ca00bc575405981ca047c1b889c7287a48c437c92e906b209946a28ffb053a0b4c0a090431f322e3c3ff83c30fde0b0c93e83b900b20f8c4e487a71156312202cc05902b62bd20a0d04307ce07ea08fc11f294205020c5d3dd1601050608f80e501aa03441528917078619bc15592312022098c1aa813b1245047e072813d023e50f45ae80e50ffe09cc1e1833b0cde1be408d811303920b4c153904303f649942ee860d0006050410d834f031622ac54292492476) (ReplayFast.packedGroup 6 0x28241ab8219208e23d40e381a7111626a492a8483018a07ea1cac36b004a3a0c7978c111e62389478485f9084a1bd416c805886d748c43ca866f0936009421c84b107da0dac4988ca914120d5c10c8179208e1a6447a81c70cda08a43ba85bb10fa21441ca49318cde12c420980251e5e42647418c111e6238944c685f90592473437a45b58d4e1abc2fa43698a4e14cc1b4436b8f2a0dac498410b8b6a408c085921f01be28b2517c0d901a6062a515cf0b08ba3c124edc9f901b5016602c8a3a91c7197c47149d1890e03e24d4ca471356021451580df266926367848f310946376441e898d213103ae0758ecc931b11642378f1b1e5a41cc3ac8547217925c6836859a86c7197c3ef435d86ba0d8a4b4c71f13b51c9693190068a931524787898d1e0d15c62b889ce884f13542988a0486c70d8c51744099a8a1022211c0250985108674187251a6d1026504840924aa18941ab4283850625a45f042f982520be2142d45f050a31542108c2a850b109c2118f8885070a141418c5492d30a6c1418e4692cb2f4420f8df291eb25044b2896886d3149c294853109390d8e1b489aa86bb0d744dc836314e9228e306851907c5189e82f8eb30a6a14dc3138dca82f742bc13489d704d605ec57b48778dee0f82430cd4b1ba91c5e09b830a8cf71e0c48f4141828229f21d4cac9075228022c2c12902563bba2b5cd631bd20c6477444dba48e0d62235cac9158a158456143a5956a0e94576438b914623d42358f9108da33621a8cad314ce2b9c9d38ab683cb0d241c5821a83b3084443041a983ca076410d40218042039204dc1a90ab50086012802080931c3c2ab40218092011404d835109b6496458080490ad6011406d835109b6496404d806700ca2c5c56c85850dee21dc92786f700422874518911d1df637841928d5889b715ac024804501b6136c9288af489b701242b5804501b6026c1a8806700ca21dc56c8b5d0cf632941648add23d60dcc368835909b6445a33dc373009215ac02280db06a219bc21987650cf6026c0358067011a019443b8ad90dbe104c36883590e2e13a44d489d1173e459409d8d11117625c4870948d251d27462f4835093532b641a886d10092011404d806706b201ac046856b10ee19bc21980db0eca19ec38b806516ba26a45cf81a319d61c5439349a98cde10cc4e847178a4614a45588da311a61c5c4d44b5d8eca2c5e0f081d504352b66024804500d22aa6012809a93d327a4879435186a22616219866e886b1dac83b43798bb643d21a8c3510092045c21a837886a301242b5804501b60d441bb83e10eca2b621bcc3e106f20d460248351071a26141bd8aa886a300942098049008a026c034801f0ad6245c43b83c306f60f848878351031639fc1858767162e135c0248045013601a457a867b23d634b474282c909fe008441e8db8962f0ec426b4b078082422a477c02d026f04dc4774b0189ae2bd602281cf03b6306a56cc67b1e5a3c242378f3095530124022809b00d215ac4504a9f8cb618aa3aac85302c5140611e834b19a506c67ba87550a0206c2544c37b06e61e14535c6d10de50da61b491b6944f31dc6bc846108e6357a511cded05a5286e146883c9427162c2244a058c861122501c1630eca214a4fed2c90bda45724e6cd33139a3ac24d4d2511352121438949e993d236e469683311d1527de321844e8f6f27dc65787b71d4527de4fb846f08e232d24fbced308e632ca4ded0430e950d761b4835d137927462098174929b1ad476748c3a6262534461464793a22a240a58a128c87190c323494f929e151c76349e99b9234241938d3e939b0cc46de407d8bfe01f24bcc9791b89271e09a86728aef04cc2bb464987120c2a322c6490c8a33224dfc91f06e526a69288cc892f334ec1988ed8921316542904209921208224b0ca0322f627c2486c043121925369898d9309fe3fc249dc48324fe4b52497c7850de524a61078498924f497c47d4713a84e113422587131991248e862802a8a97509c2a58772922316340fb490d807600fc639490583463e0247dc1b51ffe4a12478c4f11fb523b67f18f87082e3e8a471d1e31255230e7cb85011f1d1b5636a818a90ef0054864480793ae18a4403486589de27a2024c0250cde028c25880490723410c21981fa86cb380c46a8f88809301243c1923107220b4a024c86505a621dc012866f0ad6028c219804911420d9484c48a1a462062a43bc377004a0b4c024809b00ce2194918910a90cb009486882d290c308340f74497894a125a413c65b104d21660208c688fff143c66f47f78b16341a3efd24517e9096e2f6825a8fb31fdc461438580a60e123d2c04324211d362a3850d0bba113c01185df09d5026604b80930132007c01645d7804a007c2fa43ff87fe0232264c5d709911be61e18a9e8deb0a1c97246bb848224ea33dc1e303ae12522d7c8f10af2289a2c9ca1f11e2286a196c32b065a35522bec0f9043515262a484651e31152678f84511e4d142e7c38f8d0a02358a15ccf431cc63e347c582b91dd1047608e8928897f208445c44b99a6236ec18c8e7484cf009400f89a8835f011426b809a82eb3a8469b8dc115463b3a09dd1e9147d046e29385290b1613b2072c025014502867668ea108e632c202cc97d05de296a012d135004900be10f802e804b)) (q (ReplayFast.packedGroup 6 0x3012586cbf50af92b8e64c810117b9273e4e78aec8abf15cc2af49cf95de2b8c6fa89ce920308a466242e785ce2402584cea11a2a3702409c813161a159c584472f8e5e0dea697c1d102b905e63b591b506b205e48e04b058bf61bd2580c0b101f125c64b883b8813f027c5804ae995d2418a4b1c5a10b4a169c58240fd9eda03f24afc95f0ae6258a5d2c04d02c52ba69dd83ea95cb21bc138462b8ebe18aa55cc62908712a667b582a893533b247f18e451f0e314ca3489a894d32f6c7644a2999e22f6a50fc56715c9157e2af8ae8813f027c2af8a98832f2ae45348ad5032e2ba2478c8f1150518d631a8dc093331ca410193fa932f2e9476445af9332265c2b3899a8b27164c50f85ae944b2894514857516312e96629810119f10c3637f830d1509198e06981591536198a0dcc1b901b52a6e0ac87468d23384451843438b360d0c34849998ae6157c4cc4a95851a0a645d24a93952a2a4c2bc8a9a952b15b42b98a9499ff0b8c7a54b1585fe33fa585cf2d197e11c478448138abe15cc58545658ada15942bc8b14842b0854409400985020022654c4d7195124c68218930927710c449d44058b1610122f5c5eb22d134b61208e209a47009400f4c81847a39e236ec75f0db9138e2ef84e293930f24640470f8e1e2722688c2cd1f3d204e10588128b1308842c444c187921302687c77d2245343675582aa83eb2d940fa49ef82b60564016486193de0d52331c09905510bae33182ea8e8f1d943a3432d9b1209ba18fc32d063e21846f18d0e90c30c8c1908d22865b21841968ddf065e3432478c22912dd0ca64788592861b0ca4186431f864a0c7c1938d5c861f0c3c76e491380a6244a57bcaf720e90ca61948d3f06423a62194c323065234ba186ce7d1d160cbc69641a19a220c349e28d1a818706840614d119ab236b46f04bc786622f1a683c2bb01e90c5e18b8f5e99ff400c0164ceb885a471a559cab318b1097e12f892a99bf24ac1384415882a3d0a66cca6922f62b5266bc1dd03a2236a669c0152671182e30590ca87a303341e84be79b7a20f474d46a1a68e3d9a167c09701260a8c80c86a102662f9c04c86bb01a60b3a183cea5107a3712173c3c1060d0af615e82e6996701ac2188488995f43dc75d4ca9803e4abc3184c8d85420082645c06b26651e063c0910c8fb349c4079d0d301e50c163ec830505cd2ed607a9462872f2ed476840f3872e35142ed80f2990f24cc2a044dd83b6137221bc437150931ee1808bf898ef463c294466ba4024a12104c66b041131a60808c78914b0c5c7af8d91062a3bca173c8a505cd16ce2f384108a8b31a469c431d8a8a16ca18bc317065e0c7477143179a8e0c5c6ac411b9c82046a639c01320611b9e3bd86e6817b33fc62c8101017918d67568ecb0c6a2ff25e6c299051a2f32634cbbd020231ea633cd61078d30b62948521026a4282365c7850d9530ae11681f521723e0246acde111aa3d0a610cd1b107a358a60ec5e7117235aa60dc2a906e249c2609c0d301b200b2606cea1107a3702600d3e1025e04c48084bb78fc2417c938457d9b120d2c2be4397a1a635143ec8bb705cd06c60a080f5072e06c25fcd2bf13d92fd612e82a897a3165431c4bc3934642840978358973f09c41b8826c973349f485383749723084c10781ee924b0aa41b88924962f10f4245843893ff0aa41bd490995b6058c48b813306b10e9e4698c251212321a07fc6cb06e903d607a80ff13fd03d61d389fe81e303c407a44bf897e234a315c7610c552bde18d905e95b7004c930481b8c3a206a346d1c920321a348f549ed922e0d62305c60b0c1217fc7cb48f998423d142128f6091e315ec2bc89ec8d171a2c47c483190622b6a345c68b09fa2bda345c8f11f190e961d28a828b5b1d7c2d6439790421f4c1cc83970d164d12580c09f153515560d285548b5b1d9c3b585ac86371f4c41088d286270c6c18983171ba10c4e77983131c0d0c6e7af8ee30636378257bc4f31efd299e5298a6706da26d257ac1e303ae2fca575d087186211d45cb4953804a130e261866e89ef254c6f38d8709ee359a2adc70f0ab5130e8c084c28507017c30e82828f672794066896686232a0c54389f314f61ecc529430f861e0ca41888d42861f35741878ee4952f1c1c3a048098ec6086c40480f1005902e63b1821b017200b2343c3c10d0e298a2f8c133152d17868388cbe8b8f17c42e385e0895b12b44b7435f86be29e229ec025003e196432d8c0089271de4249853c95cf3a6474b871d1d252b66058909c956f2f9416d8bee956b30ac0808cd6924f03044934ab18bf22a9e16d86f48f9f1f3c4ad4a2d875229e2366c1010d99071e15581c68be33c342f88c0c9457162c0da49ef84322a9a4d4c5fd0de9263654189cb06da2baa4b4c4b1208524c68f58821173123de18b832f1a8123d6197896888af115c515846f13dd235e3b3862a89bb05640e787630059115e7878f3708ae3c7a202c4dd24e50e56202802c838f48c43ca81c707c2235c7978c111e12109451d41c7838e3dac47b83e1038e10f421c84b113ae3acc32f90eb1ed641fc4958413004a2634027909886d73cbc60884251e110a0e8618632838f48c43ca83e124622e3c0e385a90fae00947978e8318223c242128058838f48c43ca866f004a0dac1ca82831952) (q (ReplayFast.packedGroup 6 0x1dc41db849502c646848e8826509ca4a4c1d744e5853e0b5a24ac2fb203a0f0c3b883b70fb62a5c31c43af875e3ed472f43af919e07ea0dbc3e1076e06dc3b883e124ae125412883af10221394273802310e920462c68b5920161ada1d7c3b715ee41d416489110fa5009e3b88f8905f6009c92b8d631afe3e3434186b70c1e125217dc3b707c206de06c81b6804f1dc41db89c507c206cc24a8f4306761c6412882fb25262b6c8d0886904561adc01342fb9efe358c01583210d6e0bec3428ee885f70bec408882f075d2a5e82a847308ca116454c84f91afa35d454b86ec95333f2467a8fb9152f034c0eb81e3232e39da548d09305a92a3e29c87db19c20762546c61701311dc63b889df076e499c8c1477195160edc5e88770951740b44ef49e9a1e20b124efc3b7138f15348c249a993da0dd2013c75f004d1dc664182d68df3017c13c86fa8c4715f48144495876e46143b8865f0f7e196c31182d7004a078c0eb9149092a071a311c3b70cb21efc32e865f004a0b4416b8617058a078c0eb8993055a0a9c2bb86f90c451c963028724912b348444a8d6508ba357a4d1c2a70041262e13980210945243e37b89e8918b12d48b54753879a1d4a05cc02501710b8642b842282af05c41b78779044e16ec440886b245e22dc3e18df50d86231496b86eb098e3bb42db82e100fe17ec844812b02ad0dbe041836f272923ee25a9048918b05c4637448181c240d424087ae8123024401048b9802e00a40b1418b83164052238c4711fe917c630f85f08f7f1d843df447188e24eac7c548b3804a007c55d4859804a259a238c47108de33f241fc02501b51e4e2c184d50f2617143b393748d2b1a549ed93788b3b0ee42ce8a63208641b237dc0350df515de03280f881d315dc0748fa48b1328045618abd0b122b22334d1870cd23e6a400c9bb151e2a445468bad15151d0674a8ea6869b1dcc1a68e28886b10d41ac472f911a370469b8ecf06622c22395c45d1ee11a7e85b83e68d3314341f5411b8a5239cc487811a8d231c846fc8eda8cc73b4c38f8ed48c432f6c665438d871a34c2301c39b0ece2b744ef45cf879201842e745f185b6018c45945778c36187c72345518d3e15363b087690e811446310840e886f409c3954217890a02fc21b821689db08f403a802c87d318341f444c9817e113221bc551089d0f56632832f17810e3669d842517550d96244888a862f11bc84042e7995e0e341ea42cf8a9a454215ccc91256509d613a8cdb1a0a11bc680427584ea3e542388fee84eb11d42398f8e823f20048a1811e83fb11d422f8fbe83a7132465c40bd979a08944c340b981721dfc0fe8b8f0e821cfc28881eb0b1e235c397837504621b2467483c320be43c4336902b012e1a6205cc72f0cde07f405c92ad0aee074c46b923106ea0d2405e81d103d6077410d852104ea026465d80bb1b4509d60e981fd017215dc05e81dd11ae0dd41a492ad03a2086c00f883f08721d8c4f780bb03f502f641f83b921420e2205cc66f03fa074c25d84b104ea31dc29088d7003e0dd41bd8527017a0ae40ad81d103ba02e421891c709da17b422483a2817348c41e18439152e14cc8da80b9053a0b4a15cc3c30a42271c1188c89077230b46ff8b0c817b235c1bd9231171e0dd41e181fd03a6149c25d84b104ea14840a184ef003e1354167815b03a2077430191250572410c00d80bb0a020b4c151835b08261edc4d48365086e0c5c05e42cf8a42271c6168a9884eb14440f58971208609d20efcf6f0be1074e33781df03a61484347813f0e5e07f417382cf05510b9e5c781d30a42077c46984b1185a24c48f582c903f5077e46b83750e5e074c25881fd003e2e3c91881df05ce198c9f042e78e5e007c0fe84b103a60dd45c7923105ae077e29082a3185a0a7402991b506b22a5c8098def122d074e0fe88590aee1cbc0e9878325c229ac17341d386ea0d24348801f255a0b5c16a824f0546268c21c81d303be02e242cc1fd11ae0dd439792310d223fec16a90ab11f607ea348c1e927c1180e5bd88c48a4f079c9f043658f6e2bac080836519b633745718ab119410d96301846f1a0a319c64f41fd83fa19ba18bc98b0d2e2622152c69112dd07f60fe88d70efe045425892310eca19b4502837b238603aa0fec8d709622e3c9188765054a07f406980d9062e0dec2938c1d06e90c5e29481e303ae162c293801f06ea245c15c8af511721d8c8e342b9803e245c2be835883fb0a9446b85270a5212ec277859b23c213540fe84d70cbe4a5c495810f009e3dac4ff41fd897607f48f3859b0eca235c258872f04e6135c209837504622fcc1a5834905720aa4455843110b20d9215cc2c9059a41b407a8f5d062e0ae2152c529054a162c3b288d709620dd41bd8c0503f5307626f825d11a642aa602d0430892465c22582d505a617940d4801b054605f446742a58a5212ec1524b0d961a0aa25e6c9011395118e2318ea6952f10e445c8f6b183a4f0246bd2310bd1153e2a7844a8d3f1d0446b8a96821708a408545efa2761a7a15cc5ef05712e5e5e69362912b11bc22c8d768e5730c46138461172d182e3958dbb0bfe3a9226cc02309b224e2081d1c702050d96305836518423d9c7c68de924f222ba42cc83d0c160d946108df31c0e225442c4bdd84ba461a5e3cbab178e) (ReplayFast.packedGroup 6 0x12ce9ee886088ff1f6c63d440b8fb62fe2203c8b912110d8660d82ac86bf1db436e433f8be6138a0fac7db03e90cb62f3832c83971c042b0854282df102c53c405d8d56023a017c025005d0166062887a805f007c01781cb15762b22017c059238600bc8c28ac8805f1c640e59051158e25f40178ac5045229e44e08e5f186a280402e8a9d0d8a0d840b78107267d072e0178ac514f2016400f878308ee04f43ca86f3153a0d6c4e0816f1752101c55f402f94b625f453c871900b2072c017813d13822a741af816f067e197425a8ad0867f089456183bf157a1624250917d244a215455f87c325d900be0e58ac30ace29e43c3833f14b61c6456389c1005e280411690ef0f72449c8228abf0d6a126c55e8c63274e11047e092f312622ab219fc6930d2e2b1c23b86f2860311dc23f41cb94f21e1c00f897d14b6037c1808477067e072c23fc6f3080f1ab41d4c6a51765072e500857f12fa033438c83a90816072c3ea88c90f9a21443e888670f0e2afc052869b1b221cb48718fe1248219bc47d865509362af423f843f08b2289c2848d57255e13141dc8db70d0d0cfe3c381c486031e1c0e2897d140203342bf871914f20ea45638e5f0816072c3e887d5116e2324472418d87660cfa02ec719207a0c041d0818d14f201745fd430186021c0c55683b1031a017453c4301958a25f411485732389017680082ff0602016400f805d105e2c520c6c4b300b1017602c875f0f0e44e41ad8ac50f062b1c4e0877f0eba2b240c68a01076247ac157866f0936017402c83b12002400c3af86df034646a400f8e5f12022704402930711021f0c54e830105fe20bc078802d122e098c20382a900f201ac895853b1581101e128948f0bea101c499482f81b2093c324405d804a01641398e5f13822014983887d100621444be8abd1592296c0ab8a0700ba298240cc77f12a5205632e84228e133d5c3bf913f0e1227a2408cb8f004a007c3bf873f0ee71a9c5d9474980aa145487c421f843e08844a4474386ea2fd41bd46d389de248a1c0c38105551a4638f8fe689d749a42a385ed232e13ac93a88e8885f012c217468d804a0272331c0430bfe0a34636917725e9181e3088ba68b930a1c01a8c6d0fca40cc2ff8425211916e6030927b24b513767d08c4b083e3f5a263c4611ae912363c384b2870b48344dc4337a66649bc03280671ce50cce3b284d700da01c4739432d8da63d3a0efd0e906a504ce93890ec825f2b9c3488662823b4f8406981db039e077c0998765009a48c4115811d0042423c79e81c70bb60cb208ec133009a077c9f080d3246208ac19981db039e07a41648765202a04bc3a38a9b026a214c641811c825f19bc00f876516ae0aac10a88df20b204bc2588bf286673c040efd2310266007c02693e101a6077c54d89ed06ea209c92041df83b6073c9188b8f0cde007c3b2804d174a1d54949812f03be1e0c45f8773091a2fca0efc37506f60a74484413386662e3c337813305920b3400f8765009a42848d081e9039e076c069868d0e8e27bc26e91eb122e237c471807703be41948cb8ec91d9a117475a433382660b24166804d2142034c34687471141077e337849b24622e3c1ad813305ea0b241668243003e1d940268143214246840f481cf03b6034c346874713de13748f59153122e237c03b8103184a0c2c4699065070a03c42f385df0c0e0dc420985c9001e077c3ba8333013e3f8c7228fe718a651a45824333898e0ccc1d2920d260e220440b83370d2e065a199c3331032205c40a8885118e22d42dc8aed143e2392263c4c70666206444285b91632287c53945b99202157c2dc44c7874a100490684c71621047622b811d090e34aa38bc0b712750fa628f83e881ab27b41ac80d525d10a9601282a487830f0410582130346244a38ad3330e0f01a44d146fb820613a2367cd3709fe3b22343ca630d0e4a9c9704241a13e28da098c1311a5d03061209287018223ba18fc31f15091ade09988ff23911abe11e8137069e386c01646398c724e8c4f14639829628d2303c5210f4e14922d6c5ad0a69140e5fd8e9089cf140c30344e582fa1f62147c28f064a2b3a217c06b085d130603e8d0a885f10bc04e44958bfe0a4c944889e876b17fc93c9328875f17fc149841f00c21bea1d3c2a3004108563648065002208540ed88da83f327dc0118be8804f009c3b89099004e277c0fc8f2f0ee23c247988765076e0364069827708de11647968f1b0b1a1cdc0eb81e303d22f148499197136e112c2278483126a1c5438b8d4f1e521d2472c863b1e263b7c33e8237098107e600181f90ee242620fcc6cf0ee20edc3ed80d901a607e42ca9189241613641d341f9a33a1adc0fc868312710e9e01684ed00d6071a1abc7ef08990bee47b8ee11aa906de56d90d682b710e4241843c804f009c80a801906b9009e3b883b70fb6009c2ca8b930d5e462435583e1227206dc13287070e86056c06c80d3153608ac992802c82b70edc2ca91890ee21f6c5e8901302b60d5458a83a6836f28bc8098356833f035c57a4027a53a271488c898d07c20f0c3b883b70fb6009c0db905f05f60ebc06280d701a64dbc48b856d07b2397c1da807901320cf40cf80dd1ce6086c7ea81db127d0ed6155843d087243a46cb8b171ce60ed21d7c1b720be0bec01389c507c2)))) (q (q (ReplayFast.packedGroup 6 0x98c11a4305804a0472004d03b204a002215ac4fd1b210ace99e853a84b3345c445423b85760c1211ac2c305821b5210fd2491bb107063b2805113b506ee30b810f05ad06e630285ff1dad068e6e384531b7d0506988865f0cba183c35486ad028216fc3eb860f0d5a177c3c586df0c6a222c01741418eca197c32e80250846167c25b843903c60d843b18fd115ea47041a4847c815f190405741318c3a1d4a081c21f0a0e267a07fc7310e6e21ba06ac67315b607ac29040d1820612fa03bc0ff00ee1a9c641407781fe19fc3428611179235b411d807719061a9409880d101aa0dd2098cc830d4a18445e48d6d04764ba4284407781fe01dc3528c8280ef05048a5807702620ad43088d6d0476491c284414199060b2408e82cd01fe1a0c8a58077211e09cc3088bc91ada1a94766814101ea3dcc6118e2d1eca3d546ad8e6104b23d420a0c2cd0c2235b411d8bb90a1103fe308823b01fe1acc3788bb2826303d41dc8f5c820b1d9466440ff9906452c308881080ef015c098911f020a015c03b82c71ada48c40a04077820a18441618bc91ada06e41638077004a19bc11d86110bea015c1f3842d0c56154415940778262041416182c7037218445e48d6d00ae08ec0d18c830a32146c0ec8b9107ce180c0dd85f50cde10b403b862b0d7603fa0ddc0570262320c08282c7034635b428c81b90a3607643018689028311fc2f48374826306e408282c7026218dc91581bb004a0aec16186111792423c11d8235190630ac28f81410d9612340da81c0846b04141638131037606e431b922b046a18445e4802517b6050662e8f631da6050468142b39d9a33f462b81411eb908d60dc8105058e04c41608611179235b402b81a3201a404c3378b8f073634b45cd8076838332d422f8eb88377015c54587450a3e36041e08d1c8263041416381310e1a454a0a4c513246504c60dc8105058e06ec0128149026106ee0dd8d5b18fe07046ca414983ee33f4207895a828304043e741318372041416381f70c222f246118bc118ba3f740988c510d7231941ea8444826318445e481b9174600e408282c71846318409584f5026235c463241318c222f2408282c718460df411d81310de20ea40a04131a8621acc6038677062a0c22082c025037235b402b8611060a0df48478273179205248ed813118ba2fbc6018be5156e2e8c4b690b108be04143fd8c41188e1fc44708cc0826306e416a814923b60ecc1d88d6d00ae184418282351dae32d47298e1d006208dc05482b30fea317c19d81310d6e02941ba839f0a3e2b7215ac51f0d690ace3a48ec5079a35b470e805f0f32049485042358e9248ac11a8e4d193e040430887a70b8216ba11ac74924560df411a8d05194e31d416d87f30ffa425415982b519da029c31d844e846b0404a36896c829306e416a83b11ada015c308830506fa2f240a481b91ada015c308830506fa423c1398bc9046a2fbc6018be5156e2e8c85887fb0fe21b8461c896d020a2e6c62342359cd606e46b6837d1d9a392416d8c750fe61ff48588cfc829336646308ed71c9e39c4682803300be040411a82db0152255c4b588dd216205248d641b98a3a0b241668057004a06e212cc03300be187412c41b9971e06e228ec2c9059a2e3c8f544cf9e7a0b52222c72113f5103e0808ecc87f3189c40343cb816e120c06d8423209a112a057c3cb015e41821f9c4831ef90fae030861f04fe26921e7c0b90845046e0f180b70a8e49a427591970bda046a0ddc3cf037e06ec68143cf99a206f47b143ab9e823d22184c82d075507e628586d909fe3f9a0e6c547039a07e20c2c88f1161060667d846d02aa3f2c4708fa482cb1d3428683eb002600544fe41559f7a11840568cfa825307a4600851c815b3ef422c8f89001b3ef4229800d1f9502ae6008ff680b7185c06d400d8b1201443b2800d1b1a146c0b2400d89a216249338feb0eca014412182331f7a0f2c01f83df0fc61fac81f87bb0f56016c7eb850d0d3245548f887a10bb6104c2168c551f4a018400680ab0f1202bc2218e69175e0fdc723852b218a13a408f801d24ea23a477892bb05c60cec13840ab98aa3e9401f8243028e047c94c400d89a23e940308fd7207e0cc401f8b87171208cc7de83cb001a1e240928129218a3bc48e38308801b018400680ab088602b40aa83f707f206140c086c7217e1f2a02dc4d11f7a153c27d84450cf204ac198803f04660f2c1ef83cf0fc6185442d8789099e016c29583f31f4a10b420744d189a216267de845d1fc5134626885888ba716542c687d28b133ef422c8f8889a33ef42298fcb1f7a118467d84d10b12181c62a458997aa2d142bec11708660cda268cfbd08c233ec02884d10a361d940b2c1e918020592268cfbd1b1a13443088e0289a3118467d8e03209e10b47d2926700a21a6482784131fae018401983cb02563fac2be903f10b6134422284410f12174c1fc457d91522a841668f5a8acf045c2198561842a474a2a7d2c709a1150e28d8ff686bf1dac1af433f8bda0cfa10ac765042914ee2fe92f489b3005426c432d8be60cb2175c2e51f5106ae0d588ea817b240405e40bf817e153a137c06d19fd09a6012801f0eca1dfc8b6423d84de179c11e85db05d609a2284cdcd1731140649282ac83630e840d843c387861402271c3c30af9) (ReplayFast.packedGroup 6 0xa44277851307a62c6c5918b251c4e059a1e9cb3916e20bf627388430e1a2df2148cb2b037a2cac1488c83168210b417e88470aad0bf65c487ed113d0a46641842d001618345d38b29163a2c8c1fa88470fda001c58f41ff895e2c0a0dec00b0c1a228c1f183e719e6005c0ff8b39037a2e120ffc00b114618342d385a30b4a16845088a19142a285c36b840311c2384a031c00b03fe2cac03182fd00160a445b483d316550bf6595800b05220fa417e8b6287d349ac00591cf05a90f4e23a8b6c852310b41f440638016018c8168b6083ff40b4468406383fe2dac30d83f5207e224c5b68063169a2c82031cb6b07ea40fc44988470fda186c2fc83d3167600ec0319243168e0a446468b5487a72dac0058d7b0e010bf62308b6c83ff40b4005416787ea139c594412d8cfa04b41e9411b882e1cb46f8400b80162cac08d88cd171a01440ff82fd09de059a17ec1ff119a046c0288b8d05fa059e8f883e5190610b42d38b3917122c9c5a0816716e10bf60ff88cd02362e342d185a107ee14345c48b3917162e1422e871d16ee0bf45938607022e32a42798b4085fb233408d88e116e2186c5c585a705fa107c81f88930e362d42279c1b30b020f7a1fbc3f7171207fc08d88cd171a168c2d28b3916fa19e474e85d910c62dc43f6842d14ba36145a043f783fe1494466811b0afa2c9a0ffc0251712046c466856703fe2c9c5c68679023a169c2d185a50bf60fdc5c58b4116e208cc030861b083e17644e484f30c7a2e143ac8b7687ef046c466842d11c245c45bb8b8508ba2e2a0ffc8cd0236159c0ff903f07ee021c209842d0d563c5c59446ab823623340ff903f07ee021c21684130aaf139c75f8b7289cf169c2d28ddc87ef233408d85670b4a2c945c18b8124b62dbc21688e122e22dd422e8b7e83ff233408d87e3023a159c5938b89113e2d0208dc11b16ce2e2c2378b8482372d9c0ff88cd171a046c59380370aae2ce427e86ab1072139c5be88350a8e40fc83983f709062dc22abcb27006e155c355c4251711155e5c6883910e62df228ac03700822c6a08dc1ff119a045c08d8413066d13f65c5845916ed0d9e08b833682372e2c46681ff022e007c0228b8d06ce2ce4020883908b22df408d8b7686cf01140f486ab02b9046e08d8ca883ff002c59541679b4a2972005c8cd171611cc5c5800b0eda2e1423a8b8a810f14545d0400b96ce1d5427e8b8b0e922e340058b751d3a218c3f6847516f245c468b8b3507be2cf2005cb670eaa13f45c58749171a23840b3808700160d9c0ff8475170a16942d0858b0f0107fe68b8b7d0a6e14d40ff82110ece155c8b88b38801716948c5800b17021d8c59246d7a3e61d7c3c943678e92345c06284b5040f410c16940878b4e168c2d285a1010e2c3c25a8b02810f23842d385a3010e081c4ea88e1096a021a103cb7d1a2e19e474e88630fda14dc29a820d0ebe1b5c2e2917103fe2cb4599803b10be29643b28b3104e64bec59741ff9d3a218c3f683df1681059e68b884710861fb481b8e9d08ea1d345bf83df22e22cda043d2031a2e168c2d08afd1556412c58989d9010e2dc40b3884710861fb481b8a591d3a2cfa0b3c36703fe081c3a785a50eca059c903925b23ad1e0651080cd004a26523aac461171513f63a48b8d09de13f43aa8eb71f9a2e845b4475597161d243aa84730edb2d9c0b2846116ed1d563aa84ef00162df23b2c5a70b4a4d223b1d25b16dd13f65c6874909fa13bc77f8ba116cd1d265c58755085a10cc5b8874917111d562398b668e9b2cf45a18165167d1d265938acb16a11d162398b8a8e5b1e6c1fa45818fd621e42c0472b882e0fd2389c42322fe16f4206470da06e383a380c5f904fe18ca1fbc5a70b4a018420c83f685170a2c80340638c36169c2d2827b00c6401c6cf83fc8de3007c02286e10b32135c04d46e183c6075c2c4819e862f0c5c3958f8a8dbb45bc918849c89a3134499746d982aa3f4a36ac83114f91b2e94582d28d8f1e1c33645c18aba1702362cff908711aee2ae87808497092c10d46b78b0e108a357c289013907363b281cc82531d9409444eb8eca13aa2bec7650af9046e3b2811a8d571d9460046a78eca1aba19bc765066d1a6e3b28cd6833f1d940cf46238eca188a2d6c7650b590d5e3b283568a231d9428841e58eca0792334c7650cd10d363b2834c8a031d9428046898eca39ca343c7651011109e3b284268ceb1d944fb41378eca04da0d4c765035119163b286448c871d94321454b8eca152a31bc765140918d63b28712881b1d94206462b8eca406a313c7651b11187e3b28c808c071d943b145f58eca2fca2f9c76513f116be3b288e88b131d9446d45518eca1fba2a7c765123914ee3b2867484371d9410d4189831213544ac42b589fe0ad2193c3271b2114866848d331a7612545d5451d844a456a07cc765252603e43aa40ab8eca02aa283c0130046097a15ec013057912fe2ff881a84770a74128824f04750af601182bc84bf097c3ef447d86f6071a227c5eb0cda2e3c32c8d0e888b30245f886ca881f197492043fb8cbe51821eac7dd108a0fea1e0cd1f177d0eb620983a9a33e222a140c2d5250a1d2a13fc273004220a4140829904fe391a140cc5510520a045f0423f847e0b040164315865600fc1d64309a4e2417c87442358d76)) (q (ReplayFast.packedGroup 6 0xf4e16b82d3076207ac94283a2878f146c28f873e87130e241dc419981c206621e2ce491bee3e9a1decd631f0e37a47c58f8d007e1c7439243b78e3a1754392435fa0860b42193c95f0aea15fc4cd432580ca2d7218cc4870aed0c5e192832684c7097406c80d3003e098c48b8b650be90bfe01284d704e2197c9578cde85fb2e749be8c3c85ef40244ff42e590de09b215ec025003e2482002c00522210ac639c87332145094e15490a90be6138a082c10521ca36ea082c043007e34c207fc02713be009400f82fd0e6e03fc3078105176506f64458439005d041607f8105049e0a7415882fd13be1cdc012801f0cfe1a8c129800f057a0bda082c0ff13be183c17e8731076e009479e82d5037a04141bd41bd8e6e007c0de40ff93be0bf439b8025003e303c07f41bd8bce2eca07fc2fd076e0b444ef8731020a0dec1db82d113be0bf439882b122de03fc082800f230904163228d0e81ff45bc1db8617004a007c16b80d905fa075c0f180ff0552162401682d113be1cc42ca85db0bca179c162899305fe4b748f286e114e2041207fc2fd076e0b5c0f181d701b20b4430b89df0e621cdc2ca82b1004a007c07f8333062e0afc17182e50cce06f42a790a304ba0d7a18bc26d1cba0d34280800e85fb0edc8c142f78d0a1a8c4d442b59bca2254195849e85630edc15882b505a2424c8c142b58562009c1db89df056a0bdc06982fd2305091e1238ec108c63b4a123c2471d3e11a4751424788ca091a17ec58d0b2a1cdc7bd86750dde467217bc2b1076e2a440fb42b593be0ac41db802500a6047428b82d5203a06d2158c771004a0ac415a811d0e950ad61db82b10ee20b5c0f4872685630ad401382fd191a0edc17b82d105621dc44ef837b201209cc9ab8993251a4674277898f18190bf617b82b101a6036401383b7004a007c88c877f21e248c42619185171e0dec1ba89ed19d21efc15489170ba6165437842f78562034c06c80270ee2277c012801f0c1e0b246d790bb056a0dd448b843511a612f48f242b5876e1df422742b18ee21d2a148cd311a6a116469e428f88660ab213cc06b055508568f882a883ff25ec3a541f983f2189c15441f9a6ae42a410d80bb13a107c682b9184837b0b8c30f4173971e247a0b3c48b043504fe28581f9056a362a096c01b00261a32094c61b1c2d035e0028173077a220443e886b0f3a0ac42964037862e0f1200ac7830d52009400f8ce480170d1c8944005919a04fc00280d7002a002c096816717122d6c5a08b7d051e2ce40948b7d084a13c401b4167801604b40b38b850a1e07fa0b3c12d08de2e2a09fc12d119a001406b801500162e245a0813f16fa07c459c816709e204a20b3c425006d04fe00a800b027e085459c413f84f20f1c6c18835063240945a9879f027e0cec62f8b48800b2c9c0968015119a00140de8b70825b002c5b3860d02cd035e005860f02ce0a440968015059a23345af8b5b01ae2ce40c3832113710a4e82e87d8852300540028b71119a2c9c0dec71709f904b60058ca5164e005400582c9009e36bc0de8b8916922d440968b4a83e313e470a83c6837b002c3078167800a00545b888cd02322d9a096c5fd084a2a9a08dc11702210466216904e822310c464540d7802a013408e81190222035c29d40378bfa00dc1ed8837206620d442d85a30b4a0a4c50d8b4f099617443194005800a2df446681f105220bdc08d855d03fd046e08d81f10a2a04b41f6888b02ce40fc41a8b890bfa0f6c0de8b3885ef046c0f88515025a0fb44458167207e20d427783db0bfa2e22148c00b042a005208dc11b002a0114002800b16fa145c59c411b83e200145be88cd1712046c13cc4ef09fe07fe0ff845917150856026851683ff00545c284eb16ed07c60968b66826b04d43a3913683b300d413c9006825b002c3068005002a3fe42898b7c800b005400584c5000a499c30688cd170a40b48278b39174e104c27a82fd164d00165b380150016001427c84f1119a2ce4094c129170900160028835207e0762002c5a30b4a07c4707812d099a132c00285cd07b6104c20c8015119a2ce45938b53009a1e8c10a8d2c83e3217442081d98e562e220dec4ff170906963c9875f0349005600a8745165500565b3801516562334005860d08260f8c28c9265164e2e145c4845f083e2ddc4708b70834b1d740c44063890601ac389401596ce2334031800b0b4e168c2d285a10c1a06f400a855d03fe0a440ec8afd15e22bec49e900b034a111c33281f1080624a20ecc55d248e002c21681d8852306f492385a70b46169411681f1034a0a4421684af221248d45814291801618342d185a515f20f8c679920f0f7107fe0de855d248e002c2d185a511c207fc11681f120de06942578af919e614da0ffc8e1037a1574923800b0c1a168c2d285a103fe0f8c57e82f715f507fe470855d248e002c0ecc60d03fe14dc0468148802b018c46681bd001618345c285191146447c2168013002e00540ec8771052207fc257858708950a462d6904b256907fe258896283b3002c2d185a50b4207fc39e8a552232076429b8b0e83ff002c2d385a30b4a0a4435892b50d0216b41c3834503fd0a462d385a30b4a412c14881ff0b2d0a4600581a521c6156a00ac00b223e005428c88c10b1a1ae20dec00b0c1a2cac5d381bd085a) (q (ReplayFast.packedGroup 6 0x304282867709de134415c8323052d03560bd835b004a062433780c3096248c40d7915f047e093c07f83b104b20aac50488a106a610cc011943111a60c2c06a825b10ca271212cc35b004a05ec0c4866f01861f5c2589231035e457c00f823f058e0ec416683a12272093c5b28251131a126c07f825504ca09e46418259087e12cc387943105bf31242af81970192098e34b835084b3299c4c68025017a096416f8a7b19623b3423a826284f306bc1ad802502f6030c91883b10cde12c4817852f22be08fc8688d0c84c72b4c4e1940915a909668e1866d0eea16ec43e887f10a2224449b917b19b22b4c55785730e0642d211fc2a7051e08fc1d8825905a64a140fd425983c2098a11fd139003e0b5c1318c1306be49d401b40c384b206241ad8b8f202a09e4061852f07620b048f540c384f2034c011835b246205ec0c482ff055a405489c8e5f004a4dbc12782ab04b219bc00f80ff091210248cf80c3058e08fc68b82b9086e02141c2427986b605ec17f82ad0312096480a92312272093c012801f20fe00b20c5c35b049e0a7c0c5425986b605ec13c818904b20bfc18043098f8e397a180c82b1cbd0bfe1ad817b246206bc89c915f05fd09660c4817b06b6470c336916124620d6c0bd82790312096417f913920290bfe012906706b605ec1c0933321a20274169941f0096192c0fd4259805e0d6c12c82ac84f31f8413c426f9a2e0eb20efd075082218940ef425386da2b4a0d7d01503130d6c780417b86b6009400f80ff00420f843c1866f24622e3c2f586f721e219b4037835d0cb24f5c5f88685190a248430681c705ca006ca0f40958ef202520b8c013283d05060b88225010a05020a6d185286e20420a0c4a5090103de07b88ca826b05340a989ba826705340a889f481f3242c00740bf890a108a037c0f900de009409e813502824904166817b0cba02fc1548133084505ee45f9241059a420a0a0c135004a007c2f59241157619649708bf102ea4ccc0a084bb03da167a0bac4d700ce0c920a0c025003e490497085eb0cb22fc48f8865d283a00da09acf0101f222fc0378025003e103c09a84bb02820a8c2199241171e2aec1af8827006e0e1c25b86fb11ce0b420a0c13500de490405fc025003e4b8441380be826b103c037802508460504920813525c248e44454141866e488c937413581f222fc017840f084604f4012801f24821da432c865b25c2343c5f88135055234442814135826641f207cc7830cda4c443c1866d0cba507432c92310bd622fc0378025003e03e426b81af27c22e7c13f86f317e202fc8aa888b13ce292c5198153005e0a4207cc7830cda196491885eb00de009400f86f317e203e406c878324621bcc2f5866d0cb2009400f8bf1222a4934069865d117e130c051822d22123f4436581d703da0504a30862308fe2482099c3332446135a07cc021017f10e430686c4805701bc218842d096212ec07c80ef00560094099813505961d0c5c784d7082602fc8c2865b283a47040ba873d0172184c2cc826705ee0cb20bad18513fe275c139800f181a1b3c75040bf805604d4165813301de12ec258842d086201bc05f82f712e102fe01282310e860dec1548ab90612418c12980bf006d04d6216802501de04cc01584bb096210c403782d124d604d4154826f219e0aa487482d10c2e48c41848e310a6605d438491850f7e1ffc6774175893a00da09ac0ef00de0dea099c02500564abc26b842d01de03e4258806f0592013c16680db171e02c405990d5073a04d40998374826b0a744eb4133a46204cc8da8179082246142f38379017222943698a7c8267234c18583490a7216ca015c42d004a03bc07c806f003e034c06c813305920b341ba837b246203fc5c7829d13da50c48f58b570172234c0158a5f0daa22f47484133886210b401280ef096201bc1bd837505520d2c131825d21d6067c0f0835f006d03be258842d0862071c55c90e901de004c05880b5016e034c5c782ff21aa41d482f817b0d1e04d415640ef896210b421881c721d22ae407c84bb082601bc01280ef01b6013c9188b8f13160ab498189d702fa197c8b786dd0266112c66a81890c764ad41948175027e0ef47f18a1b1c0104ce1f0845681df12c42168431038e43ac55c90e9004a007c6098ce101b241fc9188b8f0a7204cc759833f09c203bc15685ab026b094413340f9896210b42188025003e013407c81c721d643a4180913713de04d49188d52860343a4012811d016202d486a82ad02f503e6258842d086201bc15b81e903b6073c301830101f202dc01b40f983b60134012801f13de03e48b786b48603076c0268025023a02e456d874301f10ade01293e080df01bc0bbc783004a007c18040f18f06254a037c06f0236009400e8783003e03c445f847724820d84379865923821224307817707fd03c62f5801d0f0603c425890f10cda10444eb92771fa103c600e878307d101be0378025003e304c037878307d21e0c33684b100de0adc2f4801521c6104425d859f0f0603c421890f100e60fcc2cf83b901ea127a1f9cd1122420d84460905f1fa10fa6244866c80df01bc039c42d22a901be012878300e601bc035807509ae1a240e388d70dde03c401b4395a41219b2078c64307e5030e078849901860e521f1c065093109e601282790701) (ReplayFast.packedGroup 6 0x15416885271ef20a8413981110bfe523407490070fc61f9481290330e020f1202ac025021e05cc0108273048603bc8334043804a043c0b980210936077415c849b016a09cc12182a105a2149c02a804308ca130430e88ac80ab09942298e3700aa35a2132cd5f00aa38ba0eec49b0f8205ce01284d70cde011481c40558c3a00fc2604053a8da3b3200bc053002e0154023817303ba02920b9c05302e50776277898f023e30320b9c04d02e60b5a0e8c365101905ce0f58055002e1eda07ccaf305a5005e16f82ff00a6015402682d705a6005c1e983b103a207ac0ee83a30cd60d2c171821a802f05cc026805305a60b5c17f80f9002e004c51180a504fa09920b9c2ff01f21b4407f8c3b014903e617f8053008e03e45fa832482cf08647d940f981f20b7c0298055009a004c16b82d304fa059c0b9837f09623b9a0b9d0a323860dea0b3c013009a014c16f80f9004a0b5c02a83d305fe011c3bf8787077237fc4ff866f046212c427140f9804a0c2c16f82ff00a6011c02a804d00220b5c0b9834b068e0ca419683d3064603e4246918504620ee419081bd1bfe059c7024323808e0154191432d80220b7c0b9832922820bfa194c5eb117e2e7a0b9c053009a0b7c0238055055205cc0db83d282e705cc02380530552013416b82df05fe0e2451191b506f6014c02682d705a6004c13e804700aa00443c18511037905ce026805305a60b5c17f80130efe0ecc19483fb02e50ca6029804705520c961bd82de8647275c0de43218fc206f218bc6490bda0e4a185c047009a0b7c17f805300aa004c16b838b03d60b4c16b830b05760a14017430b86160e2c1dc82c51dea1cd439d866885bf0b7c18b831f87c2000a18bcc2905fd0c2e325845485ff014c02382ff055a0dd417f8053008e015415488bf060349c40de42ff86e60d7400142df80a6011c1564287804a1e0c3de84c284ef197c32d865d08f6509a132c8270cf506be86e86e68317405400141178ac244dc0ac80988077261401d41078316000a01dc03b24ca183468b866f004209cc08385671ab206847ac8f5d1bc23d7c132803f076d041e01d8f591eba11d4666403b9eb6499430685f71a2e19bc08b84ef0a3606bc6ac81070232008413982a11eba33346f08e2b03423d7c7a9803b07be08cc30e83cd0cf2095643692910fc504661b3866e822f26148c541078dca1bdc18f40db80d60f8a061c0c30c8d018e19183211b21000e06d8c110006018c5d3866e80c73a0c0838dd901b630447848117197e2c2c22d84671e363c8c0318f130cc63cba08bcf311e12041c06d8c1108de116413b8f2d1e36045c654836712d21b2a083cf310cde036c6088003174e47e478d8e831e12009406d8c1121321c5c1648f13004243441398e25239a0acc79740ef9e123cc4209894709de410422c846f004a0c5c78d40db9e5e19bc79880791d060a6407788590bc20b7c077866f01b63cc40838e2500f23c2421c845908de275c78d8f2d016e49ac8cc854707f103be741866f01b601e41568119085a03bc84c40db9e62000c06d8f2308da32fc232904f1e11036e06d8425050e3c2206dc2551e620a1c784909908b211bc164804f1e363cb474180b7136e00bc88d90d323321adc06d42559e62041c71280791bb2128c44f82871e1248b422c8254850f3cc4001904f197e118417f8f1a84ab3c4c8cf8f1a82333cc403c8f1308722b2c08c8cbe83b300ac21c4107820e0c04798410783b20a1c12a80791d060aac083885883b33c6c30e805f050e095403c8f2306163a0c79885f90e361bd444d889d239a1eac3f681d91bb20b2465f85e11bad0c5e79684eb0eb242f2185c41f084a3c4c4708f088603118465f807908a611647918f0905bf0b7c08ccf2f0006413c08c84131e260b2472c863f0bf20b3477d8e8328ea225c84d8dd30ca63ccc39192671e590b7e79782df1822376444f87e520660c042168f1328ea3a0a180c003209e32fc60b8c111e5e32fc17fc8e112e63c4a16fcf311e5e24541b58c11083e3c4c4708f1b20d6304416f8f09084a3cba16fc4130006413a15cc0b70a910a7e27287e0852f07440ee821a8083010401f92f685033a3c74684591d2d09e607a8704834b160c0d24227844e1dec2dd888110d648bc3e186c32256107c6fd426b86620c5c7994265a50622ba131cabd094225f212dc2e504fd096600f809b068a135a11fc55324e63dca11ac3471b3508ae0aa8fee841b293c5288579149902be11b80ae83eb014402d41b7917e0dea0d7c50d23e1065e68b818980961c1c04e417b8b362e3c09040638862018a09ac6410be104ce135827e81ab2a541e040c3826604d44d040c1804a007c1ad817b0cde030c2589231171e06bc8af9139047e09441278b6501aa03048f582350735030606a8025003e0d6c0bd80c3246206bc89c866f0962457c11f824f16ca0304641818906aa08ac10680d303de146c0fa4189835e05ec1ad80c3004a062433787d7096248c48af801f047e030430382ab04ca320c06a9139049e2d94128898d093603fca18834f11a6065c82182d5023a067c29241978e1e0b7c624855f032e067c1318fe681830d6c0d7802502f6030c9188ae101aa062433784b122be08fc12782432272104c07f8d0d053e062ca478353145e008c106821928620a0416a830b036e))))) (q (q (q (ReplayFast.packedGroup 6 0x60c14b408f811e00541bd408f811e02440228aa8811f009407f84d7011e071c0c1c05103e21dfc012801f222a18343b9408f8efe07c439990f105c9005603780150ce2023a083c06f002a18ba061c2f705590206012897d010208944e040818cde030c0c4818d0d6a2afc0c187bd157a414453c8ac9004a25f4017857901022b0c0c98a01145a0334083839a8327161c76a40818312060c24d878721e2296c3de8abd01022b24012897d005e3524220826314022b5c06282af293506360c481830f0e43c452d83bf0f7a2af432b8a7901862b1c564866f093606345618d4910ae28020c6c02512fa246c48c81a5138206745604183831202040619051005e19bc5c7894d1cbe2b14012897d04524144563849b043a2b0453c8ac90eee00bc0c1818d074228b48f584df25020b0c1608a5b01be0c7406281b50726507a0c6d3b3158d060e2ae819308d50206061818920a229e45648ac7004a25f472f8aad17f61c0c0c68ac5010208a455f866f171e126c0cd821d14022b04940846b0306459a0c6c1890f0e43c452d87bd157a195c061866f0d8e270424d8abd15922ab40e183bb14f22b1c012897d123624640ce8ac1238e3814469876e831345bc6918025005e296c4be80ff230a29e4500838b0cba2af440c895d157e0e6c066857b0f62098c7db8ac3210a063455640c3804a1e0c06184c2820f1ec40a993708187348c92085eb0cb21114920827d08ee1ef43c1802f0de63f8408380a5018631ac69e84731a61041e01781c503fd03f68c3824881e300940518107004a1c540c48471004a028c19b80fd01e20e8408382d681fb009419b866f032e4d348528055159a00ba078c0e5004a130c3ba80f100f20304187898d01fa4dba083c02520ce48c407881068493108c33740f181e2039633780e50976345c012818881cb12ec3c3824901ca48c433687951966470c1844249897612d43c3866d19661964566802f1cfe3a242398cab1efa116474040e5897603920c2c249049a1fa42ea81848757004c00d8aa88737033419143939a2e1d2a131cabd005e098c8be910706450e2e1108a008713033418743818c160c1c319889b113a20ec3f683db18da36ea1bfcdc317fe3b4424a8eae86cf00949b7436586ca000a192c0c1000509ae05b8324834f09ac6a7402f834e0d9c0db802e834f00bc45f8367034d0db615d91fb09bd0d9e01788bf0cde12341b38bdd08450d9e01788bf06ea0d9a0e1ca79153a070c563436b87563562126c71f04990d9e87e800286cb0d6c43b435d94a626d40a589f086ab112422585dd18e503be07784c886a7104c02a888a86a31b8c523424ba0be38140be824a809349f41bc8449099201221a7ca290d650d1628c859e823b047490a4343a8622bfa19fc155265d0cce0aa8fe8865b17e400488931ae64232194c72306290c960269136864712848cd425384a629ea190c7c718190c661dc80f508290c4e26782d0861f27cc4cf836d14190c2e35980f50d020e6a17fcd3d1a7211bc698424d8c0a093217dc54722c6008c22542ed804a0cca0ccc02509ad03ee07d80ad133a26c40cc89ae85630ac41dc42e78ed2123c961840c85c722fc9ab4111917e0dd202fc05f02210b7e8028710852f1c9c7be87b6834f069c00141d983b210f2122d069176209146b3426599a6474c34d8672842b02a42f8420d85da1aba102c2650dee291a0f4c2970d91079e5df810118f9018e031830e83b7470c8c241af80ba03fc02e855d035e43bc10641af949215cc522805d03b648940d741dba44a0f820e7c2050182456202ec9e500ba15fc524405d80ba291435d89e50af615a42e08a43147e259c51d87b3034a26ac52084970f7a28f20d7c37b000501762ae857513d6213c385899d00ba291c47980250f1e454c1f889550d260ac44f184ab0d7a0db40d7930680b3037402c8b90823b24b414c828d17ad045e6ed81b4809b01340ed81cf03d2079c3ed866f0516009408e81170542189c10a922305be42a412e83c303f217cc27189ef095e122c1f281bd0e4d0b7e0f4821524460dd210ac1db039e045c31381e70fb6085402689ef24ae280c696828b01fe0a84012811d0cde07a40a1835b00de0dd49ab86b503f2417c27183130aaa12c42458a932896200210ac28b022e076c1508025023a19bc2f990a900de0dd208bc66f00de009408e828b0cde045c10a8117004a04740f381e9009a468407f92570d6a0c4c3458a7c822f034c012811d0516045c15442b9950a1004577428b8cde01bc1bd42838d4a1ab415e427d80de19ba13dcd130ade16dc3a8849284cb48ec001408b81164304844423980660a0a09ac4ab0269044e089831882eb107ca3a406380c60bea048c09102e9085e01a828a829318340a44029805213620eec5e7068505ce1e485b8826b03344cc411184f612fa077c643042d03ae1738284815b2504066899c814f1de411c40558906108c167917f0b7e16f4301840c801b0034021c025195100360108043004a003408780b5014e09cc07582a1015a015476b8fc51ce2393c36c86410be204447d240eb815a3ce2006c10f085e02d40538273001a0a84075400d801a3ce2075c0eb015a3ebc7e28e71026a393a075c00d1dad01560568fc508a23e52021c0250086104c937404382e603ac0218025021e02d40b980210486) (ReplayFast.packedGroup 6 0x22541da8f691f3a11647d540418082011401f82cd059606641d080c506b60ee402f82a90cde09f45c791c30186126c9ab834d20da0e7c3ba8bdb032a01545418e3d13e5015602a8a0f103a2bb202ac10300aa282c9d88a0c80ab088c0e44041807e0b3416581ff033220fc05983b900aa017403982a101d62e3c02040eb8a0e2fd43a18769048231c2039c2a903321f5c82c405d907e06d42f9817d00b9015641f80b700aa00fc16682cb06b601cc0da85f302fe0d241a589711bca00341544073807e017e13e848c80bb09f41ba4055878602c401f82cb002a435413e8b8f2462003c24680550c1a0ac46e681aa80ab00541e180b304522e3c090859b0cde014415b819900aa10b4039869f0a4a14cc0da81c080ab00541e180b3007e2e3c33782cb0162435416681ff03322b641248433055201061dc81ab05be4b3a01fc11f02620474209805d00420adc16682cb03320104445841d04520f0c028911f22aa413c0588ab309de14342ed85f7066625941198c4309ba0f3433c806f21aa291c136862d00aa00fc994833104a9010616582cd056e008408f8131082603cc4eb804100ab2eec68d8d291a4e363401a82db00bd010609884130596047c08e805d00420b340cc804100a2455434f850d20be19bc03783768083104c07989d7117601044a280eb1e42401c02a87e3204a03b4199842518ea38ca098c11f005e04c4015866e82630174010813124ce10e209fc43b0976052c21c4131802a04c402e8a89029504c60108438823f008415b82cd03fe047408f813102ea20ac0dc8105200e1fac41d872f027e10e46e789e70a4228cc0a987a5097105d608e811f056e04c401082cb02ea04fc4eb81d901e505d6010898e827f06e4750813f175634942e48d3a827f20f4277863917fa1be470c4131823e06e408e805d056e0b2c0ff819904520f0c028911f016204fc0ba817b082645542868d3726521f8c7678e191d9a394476581311d8505ee0bd842d147505ee75d8eb508a63b320bac23d11c6275a0a5c3c3016608a40bd413f80420174028911f023e047415b82cd0296005409f414b9056279c5198d37178e25e44e6814b075d04fe1e180b304520174010843b097605ea08fc2cd1b8104761668021023d017601082cd023e01747648021056e0b34165811d02ea04fc11483c3016208ac86a8fbb1cce314c6c58e011fce20cc24a8e4513ae3e8a09fc175056e14a409f81b7027505d608e8021059a0b2c0ba8c531fc6076401784251f0d05d615b8021228e066411483c3247208ac058841304d605d45de83b50cde00ac61b41758bfe085c3f290331fca104c38d8175211a185433790d5005609b471d426b9c1636d45e985f9154e19bc6d5806f002a43541bc826c823b0084166805d023a11bc22e8b970452055414c828d179d01966918064804b009413540499a46012202dc02500b50f0e0129052815b009405643c1804a37f2132c02504c90efe012881e83eb00940fa423f804a08fa12cc02504b10ef60128b008777348c60941f9804a07e20ddc0250375040e0128102838300940e043b7804a0f2a1d9c0250e290eb669189ec873700944114393804a15da05ec0250179077669181dc864f0094193438b804a23c219bcd23199d0c660128cd28627348c643410f804a043a184cd230a110b9601284e2858b009425642c39a4616d2160cd230d0d04ee012813a857b348c5e542a79a461502148cd23104d0a0e012898084c7348c670425b804a47a2126cd2317e108c66918630845300947b9421f9a462eca10ecd2312b9082e691920a83ff009495741f1804a48fa0e2cd230a9d070e6918916836b009411841a9804a25ba0d3c02512e900b6691802c833b00944a04197804a25420c9c025129106260128982830700944c34161804a2622051cf5b0536307a04eccbd08ea2a92046c565102501ae902855880cb1e0c5d94047804a49ba00fc01f0d5a1a9415e86c6803f007c0258045008e009483381070d8e32cc3b4876b010216a432c936b283e42b200fd2410506009466980f101460dc450e809d02c216fc2c4806700ca041c035808d254e007c0d481d705ad007e0128107003e1ef455d859d037505863c280252212419c0878a39004a0274033806b011a01a40518cd320ce041c15386ef0f6e1e142e2820b2212007c01783a30cea058434192a70d5a2eca0b0c16124560c62083c0251dd603c204dccad0e7a32da00cc01903b500ee01d8414811f181c337403d8d1e3aa200ac03d011e041c3379185136e196c918855101fe009426b92af171e1f5c3bf90f1002a007c39e85b50b32060c128824f17661a0c04d4183804a06ec30b82d105520ab41628dcf1ffd00f60c1808f020e19bc8c289b704fa470c07f9373004a4abc01e8291121e02e4856418381fe0094047810709ae46145c787d70cde1dfc878801524ce10cc9b982a9055a2b941a582310381041e3bf90f101fe009426b818d030600540838a4701fe009493392af0312150c1bd83e11462069c10f41838042060a0c6cb8f04b5062616682c9230a1534307831283070764047c66f1032005403780ff004a135c04793c70b1e45543bf90f1171e0b9423e408f802a20642c7915501fe009426b87bd0efe007c0408abb091a0e543e34015a306023c00a877f029a46145ef865d2386)) (q (ReplayFast.packedGroup 6 0x6a44dc822501c201ec3c1866d0caa4bac1f6808301821de497f92d7276e29d2052c1a91372089406f81f11506025454380a711061ed403d80e11462002c086409581fe020a03dc08302c606a44dc80df150607c4542930710fa21c404181b300f603045c7815714fe4a0454080030882072c254837480f706a44dc809500f6037c54181f1150a03dc04181b31206241c53e80c10ae6038411281570b6e09ec3ab86c10d7e193c32883d525d5025606f8a83137207c4542930711061ed444087c30ef611e412481a901c219bc04181b3044a240c4838fc3021229d406380cb01fe0304543915702ae063c0b4816d02d629fc7e38ceb0db613bc13d8d1319761ad42398c328107037c54189b90352043c542877b010629e404281328107037c541810f150a1dec4f989b903521d6c0ae8a7b0cde4c1c440887d110615d409980cd10d621c43da80790106487c51891c3230a025454384910bde29dc052813b14c610fc821831116ae0b4c11d825d104904ee26284d5243229fa052c59f014a42b42a2410f916627cc06f8a8303522a1c920865f0cba29ec25388a703360c4443e8a77087e21c40bb859f2242124207bc15301bf037c3eb8a7881bf06a43de8a7b01c226e41128085094a19bc07b8a7d07b2037c0078a87021e03040c88a7f027601bc24686b51a2600841bd8c188277104c008848d18e2007c87788a31569043e3de8a7b0352129407b8a7d01be003c54385791372021420980e113e6029485693e507a223648aa897e81bf1ef453d81a9094a19bc07b89b901c21e1c28e87af10a22e3c8788a53126e45f421f8a810f8a27cc05290ad019a037c63540f78f7a29ec0d484a501c226e407b851d02821ebc53f887110ae06944f98491043a461207bc7870022123491886c70bd61bcc32c824c81bf06cc0cc81a90442126c0628015150e037c25a8a7b06461ebc3d8880310a221c47db8491068229dc8b98a53126e0ef453082dd087e0abc8908a6320da16fc3cf84bb14f20fbc0d2824a81bf005454381a91506203c06f810f14a5025607b81b309362a0c0d4810f14a6037c00a806f0eb600ac543809514f60c440cd87291a9210fc53b8079150204fc890410f8cbe06cc0ff81991256013c94b810f150615d424d80c5035200540378a87150a066c4538a7710fe0aec7db82d1074200347e782ad040226e41b78a3081ef06a4541849b002a2a1c0cd8a770846205407b8015150606cc0d48a5301be04ea0b7c2cd049e400c41f416381fe2a1a0aec1a9094e1d6c53d415b858a2a0c0a8838b1206241c0d489b9010a487444088830f861ed409981b3026a042406380cb018231bc0b6816b1f8e463209ac151035226e404281cf026706a44f98729026604d2007d1851166197c0074153882611e412441518ef61de454288b3150d00e601c85b1018e108c7e3878d08f243ec34a8429108218641fe413b94f226e454381a9010a1de439489f2826716c40d489f30406038406f8a7b06ba19743ad816f058a033440e91851a0e434a098c5510585028e0518c0a81df190c077411f8ec20b9a061c4fb0185047630681ac8227013415b410b8176044a081d1af21e1003e007801081e7004408540ed8bbe077206ac41303a1030e3048cc6813f180447a4073820e0eca038c6d517ed01b63748f2c802f005c0b1405d8dfe128c52340118022002c18f401186f6002e3c1866d25c21e0c3368659117e19bc03785eb049a002c00890ff15b6507c052400b801628c2008c011001626aa008c0210bd61e0c3368659049a002c42c88bf0cde01bc09d815118d22eea005c66f00de17ac3c188bf171e19b413f818d225a1964008807100da0a9402e800b00e6027c061824d249a096c0a880d4818719bc03788bf171e1e0c0c6866d0cb209fc038806d00ba002c04f82a513ae17ac8968209211e06f204fc01d003600440f4815d05aa2414a1d407383260bbc4da405d8f0619b432c827f0bd622fc896805d24621bdc29e93d7259a093412b405d8bd622fc0994041801a0b42017c1bb001b00340f6805d005e170c037848d06f500be13e837b00ba003413e866f00e60b34124802f171e03fc0ea81ed009a07841ba8041018642a45fa81f916ba1564245944b037a027c91c88aa80e70a2c00681d503c20b34023827d0cde017414591c3096248c4006804501220a841ba81e101a60eec03983bf054d01ce1658c3f05d10176076841304fa017400680ff009a07641d3802104e601cc35a872e80e701cc076c05d010201044c740eb83860dd2039c00d009a01740f685290a4603fc0f08727048e02dc075807302b618d493e829681d71fdc8cb85ae80e70244118405d859a00fc4c2800d03c2075401f828b008f034c154866f04fa12c43a182e506e900fe040800d03da013402881d503c2104c94a904f247214942ed803f105601060489058807f180c34f85310a6600a4160400d85960b3401f8041001a011c02e83c3055202044158d45053e17cc3de81b480bb00340408041001a011c4c7400d808200fc13982b7059a0054337827d171e1f5c015805d04520f0c006814b016615645ed837e80bb104c082805d0d6a13bc18383810c362f9a02ec7d7082602e42c9859f05fe3b4402e8dc2801b08a41ad800d0866068c75d4041802a010202ec3b51ed22a8c7d640559bca) (q (ReplayFast.packedGroup 6 0x12c01c808386ea062a033c55d013a32f422f8f1e80c300640fe82fd19c612546494039827a00e2025c0070ff2012c68b800705520d8493887e11c62417c043814911560012025cd170102001c68c801f000e0b5c169804b219a02043378019188611846d08423250a121c1c7821b019606d2025c2a9171e1e0c920837105d601841d881b4800f007c033807f05a619bc003804b0eb610cc4de404b800e007c033807f248248c407882a101420c6409683170095001e00f806700fe490491880890542020c0968319062e001c025c04b0109001e00f8067014e06d4044807f01060c6416b812d062e099404082a105a64904337801903f64a14085837d071e0dd410d833b236a468c6a6897726d641e400387e3024611cc774856b05f1029e044801f00ce01fc041831905ae04b418b82a105a6490491883b1250a0dd41d6804b03f5020e00f806700fe0b4c041866e8113007c033807f05a619bc07880838eb60e4203fc66d0eea490403c810705461d6c03ec325000601ee1b38025131a3ec4187406780ce041c337843324620a8c3ca91c30141019e16982d70cde197400f801904e609246f584130866019c8e180f9191e1b7c14892f30b96243403e406785a619bc6f5874a803f48c436387870f7a1f5c32d86590102007c68b807f006a123403d83c1025a0c640338317291501ee1548d4510550186175838f0c5500d615e86f2803f1f5c04086c70cb219bc9188035091a007c445811f03f5007e00f892e806b1f5c04086c70cb61ef403d402584a6270a00cc273003200d43ad866f246200941b88783117e01bc0bb803900c2020c1518ecb04ea0cfc2a59043039a2b6c06180891f2a39c47278d991fbe0b6c05340c399b631f464e8cf7014f13e452f408988e638d461786cd1cc9020e00c8035004a0dc401c866f00de1d6c1699043067d01861b880390bd622fc83140398bd605dc45f92410cde10cc64192e10552183457440258cde00d43ad8413003209cc7658025085a10cc01c8cfb0666410c169829d010606040308be317da18fc10a40618062040403080890f52202c179408384e63ebc6308e711c9e04041c140398cde00d4012842d24621d6c00c800d01060d7c19940259fd23b2c0ed8b8f006a1f5c3ad801902aa410c01282d305aa09d414e8b5700720b3c35a834324fa284a01cc15504ea00e43ad90430172167c0f584f714be32742398e3505b6399201cc75b0a8e0bec05c8596804b00d43ad90431d96076c00c800d20e63df40128f5b104249f405c86d51186151c27b4035814e345c337849b246200e47f4808100320d6c139815511c200d48b888a302ca20ac067822919f60b4c6f592410d8e1e44559853501ae040406681e717aa030c62740d7830605843758188819f00e40538fe902aa00d468b82a90032032c7fd82d114564552065c00d0cde0b4c1d88deb250a49049ab40358cde029c7f4815511c2345c01c8081003209cc06581b3006a3d6c0068cfb08ea316c20d8e09192a040430290070fd61f9c3d6880b019e0bc405482d91cde0ec494240358cde029c4708d1700723fa40408019074200d401282d6806b0e8468b81f722aa48e42778ab30342315470180350309032e0538fe902aa08a467d84751fc5029e33780391fd2020400c8155014e031c1a98274818f19bc0068025009e0edc44540a79fd20554337803901020ea415440399fd2020400c866f246200e412489530eea126c1ad81550906029c02583d700f204b405e820b0856213442587c9110616ec4e5912b15bd029e7c4932b08de04647f140399d9619bc24686c7003e4b82013c8a3247200e200cc0190102029c1558fe902aa009c052919f0509009e05387f90033029c13984130eb60ab4128824f003205548218027018a11d40658e87018e035a065cf010196009c06fc38906cd032e06580c11d0d032e06580a7004e1d6c00c815520860ab4128841304e6030406bc475018a305472d94971e6a3cac0188101046e02a488181810b9e04ac6a740cb8032009c23a80c5014e0ab412782510182031ea4b86991e69009e3ad801902aa029c156866f018e009c0658cc300de0c141668f7d1a9e3d6c93e8f3b0e3e0cbc54340cb8182031e00c8155014e0ab41278cfb016f02dc41f4019814e0ab43378f391dae00640638d0500de0b348e18f5b018219b40b780f4818f3b5c00c80a718c23ce43eb810101820c9c7f7859f02ee0d9a053c32501e2261499580430665029621c809591160202041cb8f001a014413982c9053a320c041822920e602dc8378931080a162c8328085875a0dd2041c1551dae3ebc7388fc5110e393a03fc0e5055901ee3e392d5131d00f601e81d908e100f62418d9720be43ac0ef868f20fe1b6c8bf91b1007a458c2a38427089216f42ee8269064a0da201cc15519f608ac22f8fc4801f198432640059206241c0d489b9044a037c5418083036607c4337800514f61d6c53c815102b6021490e81350ada0cf44408883109222dc3da851d001e0a1c0608a87150a48a48ac8227028e05b401c400581be07c40418a83035226e4112890308f2038403d8783012a2a1c2b980a710fa222442880c1171e19b4878865514a624dc97593ef087e110c54080a5018e01fc09e8a75000a035c9d0812702e60cca063c0df150607c404a8a870ae6) (ReplayFast.packedGroup 6 0x712030c00100a6078c2ae80610002014c023c1e303ae011a030c66f000200ac3ad800d00a201bc00a80c524622e3c24d82c9053a034c8f5837516ae0c4c06e8e9105720e94536831d0735014e3378001001a00540fa8d85005604fa007c00f00ae0764000404b83b2020201cc001002a00643a0838d072e2fdc0df8723141d00c600082ad059a013c1648015171e20fc05b80b3073a03d4140400f80020764052866f000201bc0078039001a0054241848b00960364069803101d61a22018c1b309de2ee4029829d0061014e44a827311760aa46f282b51b6613b2025c0390cde120c000806f001e003404091c30cda0054025804f00a60ad4002405380022e3c00a866f00de12348e1866d010200e400784830096013c15487e12462166c89e84d51e21012e006883f20062ed2007c66f00720204000806f2386123400a8b8f05560ab4164804f04a2434c025848324e218a4149800f0bae50c45ec88750a520964069859a80970004156804f0b8e2b64060883e807319bc000806f091a0922018c251061214a2000c00100a600e445f8061047645bc918829d049e197c12f8b57058e411c109820f00ca03d410c8251009600c41ba830902ce2f0c469836b00ce35bc141406780a6000401c88bf047648c414e904716ae093c32f825f058e084c107806522de094410c8309009603d460f85070062006405c808124be2e547a3842508c23cfa032c1ef06ea0564203406180a600c400080610eb601948218b57053a429400080610eb601948218b5704ba22fc80a406580621d2a030c04b0062015e4c7808080a70004171804b80960c9400082a1230e2d5c0188ee68097000432f917300fe012c04b875b006200048b7865f22e62e3c169825f208647741d1404b800245cc07882a101f900c601880398002040c45f8082806300c401c800117ea044201ec0e319f100e601c8b9b0cdd00e600088bf246200e414e861100ae2d5c1b19047153e0afc2eb83750606059a01cc001117e4d2c018c0010cbe19bc144800788660f02000c0011d9a000465880070002118475a40078072000401e8007128632c476684751d91007e30e8128800f000401c866f11c236c400f803d053a001c41580810eb6410c00c827319622ff47568ecd1ca203a476180310bf202a431981d3112500f601c866f000e0004470882b01021d6c103403980020282012c593224a023200fc0390eb6104c0128007055a000400f9231171e00641398795007a02943088c8309de012c37f85cb1132223c03080c100a61c643bf82690f1e271c1e386770742108434e89a7013603340cb40619d1232ac2308e8080a7289466591030842065c4ee89a713c229bc407404b800e0ab401e80a51906015c0128001003e2e3c8168513223e10846658553029a1e5c0608066807b19bc01c8025000210b43a54039800e0ab400080811a2e263a012c007055a0aac337802504de0202012c007055a0aac00f9231171e1d6c01280ff0efe0d5c43786370026006c05d8ae5036a1a9c0ef80390efe04c408a403999060292012c01f00721e0c3ba875b087e00940014039800e007c15582ad171e19bc3ad866d284e006c5728039007a029201cc66f0eb619b4a1380bb0036004c91880ef0c6e1844641821f14ae33c488f80ed036a1a9a000c03924824c44029804b000211c2025c03906e2490432c865d0f0617ac36f8001000e007c918866f003209cc05f854b2086112420982910036008c56d82d30a7e151c2e582511126019442d86770dda233c970852b143a16142698f7f19ea11cc7ec40398cde126c00f80070096014c0028061087e0d6c8e1866d0eea46140009231010a090c14e808705aa0e8404583b9017a0dd42dd888110fa205c428803919b2252c9d986970aba0cd419c82f50286136a045c08705aa012c337801f000e470c8c28053010a0a74121849b000a0184336877524622e3c1d887910b76220443e881710a20e8421f835b09360dd40da93e303ca0bd4243833519b2258434b80e6810f001c00080530cde49ac052408585ae0b4c94283b1071e0dd40da81f880c3007c532818300a6012c00380612086436416940618002001c01c4053800207ea012ca6706ce263470f80248097001c15580010cde029418080391a8a00f40fd4039814a19bc24181fa80030184337804b1906021419d842d0eb6104c0038039053a00040024039800619bc0258061190600e48e1866d0eea10b43ad8413000e007c00c8273018201ec06f898d061e338c67e85750bf2021c045851b18f1000600c8001010e014c82181fd19362e7467e85f91ff9014e074801904e6029c23a8e4918ae014c62281012579000600c82731286146c28c80012086029c0618e4918ae3fb42fd8ffc818702bc71c8acb17c102be2fc832d1ffa2faa053cc9b19fa0cb46514001a4622a7c0748611171e006413980c90bf618cc4499025013a0cbc04482c704ce19dc0618001014e05140a78c9b173a339c0578ca28187392462b8fa707d639aa053c4611b41027663c84c71b1d022660f8ffd1c550186337804b085a021401c875b000e006415682a9068e0b5c169904300c2021c002914d0dfa22aa000c5f90e02224c44d87ab0002326c63c82391739000623080011b42316462590430ea62faa043cfa319f2314c5658fe4810b)))) (q (q (ReplayFast.packedGroup 6 0x10846a290f1111606344d64007800a00041f08e7f1d1211bc7424005802200060008007064900060008005059a00242098007000201cc1564005800e000400282ad008a016a002c0090826041c000804f0592001c337800522aa01bc00a8b8f107e00c4059848d073a164c2cf80f511f10026002866f000201bc00a80810976167c00482cd0592013c6418305016e1ad40d8849e801300043378081000a005425d859f0b2607fc0158007003209cc156828f008a010c0af8054800f001400080070546320c0258001000e0b240068b8f009e002441f80b3073a005407a8001000e001464182a3001a518a004c007053a00040028c83009e0b24151800d0cde01bc00a9231171e034c004800f003e104c1ba80c7075a0c6c1c3401f8002001c0028c830546012a007c001000e001464182a30096002400382a30826003a004cb8f0002003400382c923d619bc0378005002a1ad464182a302261f5c02f888d00e20202003c005000219bc00382a9001202048aa801f118a003e3378001000a4554124800f0149007e004801f0cde00040029155000e0aa405287e11a8a122c1318688803f0004002800922aa020400380150332007c2cf86c700be035200fc0010cde001400491550102001c089800d00de005401c848d0492164ca37800f890600da004c0070002044c0068005002a19bc00c827308261d6c25d802b0012164c0fa813f05a2410c02a40098cde000401584bb0eb6001c0068005002a2e3c00c800906be009401940098002011c003c001001a00143378015171e001c3ad84bb06be00241c3800f02722a32007c66f000e12ec0028001002a00343ad835f171e00241c380930056104c8f888bb005e0a840899231003209cc65d819f09d20b6407489d30c66224c44e90250fda1a841228da9056637ca004c001001a19bc003875b06be00148f88036800f000401782a1008a044c006812d02320c6402081f317720d8c0038001008a0a8418c836320b219bc08c800d000a48c4124881501b6002408b84e9124d00160008005060a003c08982ac801f00040028305001e0134017400f8002001419282b6800f1b1c11688fd28c100160008005005213bc003801f025a003c022802d00d20d8c000866f0232046c078812d010201143e383e724720f0c01f80410bee177469b812f03663a44946837d062a370200fc00f000219bc015843304e60c82007c66f000201bc00a8107059a0a8c12880991d220c941868dcd01660c2a003c001000a01140118007001e0a8c192883e800f0074003866e801f008c014800509de04140078001008a19bc00c8273082600ac41f832507020a8400f400f80520014040800f0f8d00a600280290cde000403791c30cda1dd42468079002a041c16682a3011e1d6c192816f008601ec13c402980761d6c337849b00020014024800d06be024c017843301721a4c015923105420d6c209806f238619b43ba848d00f213bc00a83bb01a600a4029904706da01641398c21045e0cac6268de880b307cc2ae80bd11aa2a141c283a50ac601640d34053824a06cc45d8001003209cc1c980e9184200dc31981e3113a04dc3f689d3048a2c1c6f44049800a19bc01d80010eb601bc8e1866d0eea123403c807c807700140008073000a003c040866f000201bc8e1848d008a005491882a1153e416408c820d0122092402d80410076036c0d9864b0cd6045c493837d17b217dc024923903422a1c02986911fc9014e39187211fd901269b5897711da0ca483c400f8002046c3374009808a04b408d820a800b0004918800f00a2001468b87f90552003430b8009041600a42764009800219bc0078005247248c43fc806f009212341248d1705520144006805b001214942628081002a126c00c87e1188600cc559871d139d0026006805107ce176c28682ed03ae162c54783bb04c208d4138400580120012019cfa318a61254700400580020ab4006866f00de0bdc4e980048013002400082c900c20a74166866f0056104c0378049091a003c0288015246200641398375067600cc292806301a217ec1ac840b01122ee407a403386ea0cec1ee841300ee0c24057821117720d3c722400980020b24030829d059a19bc015841300de0124007801904e6499c286805303660dd4074833b00c617ec319803311262f845f5800918ad00ce2fd80331ffa349a031ce4b1fda0cb47364033806617ec7fe80891c92027c72140618cde00040378049091a003c00a8061064a052a030c0010cde003c16482cd07ba00ac0378049002a2e3c03080630a4a37341cc80031eb2030407a40638d72034403680631509018600082cd0cde01bc164802b091a005403086b901a2018c543857315050186337800100de123400a8b8f047e0c945ed4049800219bc007806f002a2e3c03087f9051e10843ad83dd059a0b241869267023a37340248399070a3a5c747845d1d250186000800f00a219bc00a8b8f001a018403281f5033208a46c28337097629a2032c0610cde0004007800d00a201bc00a92311772019401583dd00ce0b2414e837501a60c241d680d10a49019e00c8bfd1b8212547564065800248c40408d1710560aa43f0807500520eea030c001001e0144337850d00a616440eb81e30b1601840408d1705c2205441582a90916180c34f8bb7252e) (ReplayFast.packedGroup 4 0x12ec4d981af0eb6126c4cb80c1015a0d148b780f28043004c00680070002055467d8ed7052a040442c401180221d2a00bc00d002e007e00381fa802f004c0068017053600040d780070032228c01e4019800e000406486f706a1005e68b800f001a001c000802702aa38342f1820480270034007800705f90036009875b001a003c04a8013090619ba006c0130eb6003c0008d17003206bc3378483001a004c3ad8001002e228c1b2401980261d6c68b898b002f004c32e92410011004e8218013000e0b4a00ac00106f61e0c4df837a802700040098277002a325c33640138002005400b801306f60dcc3c1863514d5005e00a800120621774226802300364934008801906aa423c337827f003e0f3c00b894f147d007e36387d701aa020200ccbc90bba0eac2264015802a000c0078001038e09dc000866d0f060f8200ac001211d001e003800f80020082003c66f000e01bc004400d80663f8a004c00106f5001e780800703b2001402b4007800200441928015000206641e180b50162435400384a3031a0c141669003084215c40514007800e19bc24d8b8f078602cc114805107ae000452388590dfe01ac816910108421d6c07d4007800200140038051222a320c02e4007864a19bc0e38005002a00040cc80ab000e167c3c387bd0976)) (q (ReplayFast.packedGroup 2 0x7ea002c00d000e00040089231002a1e1c363865b0cb200d404080150d8e1ef43c38017000a000c00083771056001c0008991072a05e400d801d062d00563378b8f0006205400a4017800600040db4013800e00340fd40038006003400f866f002e003c006802100260a6c00c902d0002001c04e8187033a) (q (ReplayFast.packedGroup 1 0x2e3c3eb8013211e0b4c16b80090f06002c45f81770de622cc88a864502e2003400383b9071e04842cd8620801300240014005801a001c0008005211e) (ReplayFast.packedGroup 0 0xf000a000c00380012462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33355 : (runProg 6 (evenMask 217) (s33355,get4 s33355 0) p33355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h86 h88 h90 h96 h102 h108 h116 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z731 15),(R (R Z5138 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1800,(R (R Z6803 u88 88) u116 116),Z1800,Z1800⟩,⟨(R u49 Z2546 49),(R (R Z7283 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z156,Z3760,Z156,Z156⟩,⟨Z977,(R (R (R Z5537 u32 32) u90 90) u96 96),Z977,Z977⟩,⟨Z2002,Z6900,Z2002,Z2002⟩,⟨(R u113 Z2943 113),(R Z7504 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z365,(R (R Z4328 u32 32) u96 96),Z365,Z365⟩,⟨Z1274,Z5788,Z1274,Z1274⟩,⟨Z2155,(R Z7031 u116 116),Z2155,Z2155⟩,⟨(R u63 Z3127 63),Z7642,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z567,(R (R Z4852 u32 32) u96 96),Z567,Z567⟩,⟨Z1464,(R Z6663 u116 116),Z1464,Z1464⟩,⟨Z2371,Z7157,Z2371,Z2371⟩,⟨(R u127 Z3293 127),Z7755,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z5179,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1830,Z6835,Z1830,Z1830⟩,⟨(R u113 Z2632 113),Z7320,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3811,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1004,(R (R Z5603 u32 32) u96 96),Z1004,Z1004⟩,⟨(R u38 Z2034 38),Z6936,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2990,(R (R (R Z7526 u44 44) u88 88) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4524 u32 32) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1300,Z5991,Z1300,Z1300⟩,⟨(R Z2183 u108 108),(R Z7051 u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3196,Z7666,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),(R Z4911 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R Z6728 u116 116),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7174 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3331,(R (R Z7782 u44 44) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5262 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),(R Z6861 u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2719 49),(R Z7381 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1057 86),(R (R Z5711 u32 32) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u120 Z2076 120),Z6978,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 Z3023 63),(R (R Z7550 u88 88) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z455,(R Z4734 u76 76),Z455,Z455⟩,⟨Z1362,(R (R Z6215 u44 44) u108 108),Z1362,Z1362⟩,⟨Z2300,Z7095,Z2300,Z2300⟩,⟨(R Z3225 u118 118),Z7691,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z691,(R (R (R Z5002 u32 32) u76 76) u96 96),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6746 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2501 u108 108),(R (R (R Z7210 u44 44) u88 88) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3433,(R (R Z7811 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z950,(R (R Z5458 u32 32) u96 96),Z950,Z950⟩,⟨(R u38 Z1934 38),(R (R Z6881 u116 116) u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2846 127),(R Z7442 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4008 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1155,(R (R Z5741 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2122,Z7001,Z2122,Z2122⟩,⟨Z3073,Z7577,Z3073,Z3073⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4766,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1398,Z6535,Z1398,Z1398⟩,⟨Z2351,Z7131,Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R Z7727 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z711,(R Z5056 u76 76),Z711,Z711⟩,⟨Z1758,(R (R Z6774 u44 44) u108 108),Z1758,Z1758⟩,⟨(R u113 Z2528 113),(R (R Z7243 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,(R Z7841 u116 116),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z741 15),(R (R Z5143 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1812,Z6817,Z1812,Z1812⟩,⟨(R u49 Z2550 49),(R Z7287 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z164,Z3764,Z164,Z164⟩,⟨Z981,(R Z5544 u90 90),Z981,Z981⟩,⟨Z2009,Z6904,Z2009,Z2009⟩,⟨(R u113 Z2953 113),(R (R Z7510 u88 88) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,(R (R (R Z4380 u32 32) u90 90) u96 96),Z375,Z375⟩,⟨(R Z1285 u90 90),Z5843,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2161,(R Z7039 u88 88),Z2161,Z2161⟩,⟨(R u127 Z3152 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z586,(R (R Z4857 u32 32) u96 96),Z586,Z586⟩,⟨Z1478,(R (R (R Z6679 u44 44) u108 108) u116 116),Z1478,Z1478⟩,⟨Z2380,Z7162,Z2380,Z2380⟩,⟨Z3317,(R (R (R Z7760 u44 44) u108 108) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z767 15),Z5192,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1840 u44 44),Z6842,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2636 113),Z7342,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3842,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5613,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u38 Z2043 38),(R Z6946 u88 88),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3002,(R Z7530 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4534 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,(R Z6019 u116 116),Z1304,Z1304⟩,⟨(R Z2188 u108 108),(R (R Z7077 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3200,(R (R Z7673 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R Z4920 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,Z6733,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7183 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3353,(R (R Z7790 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z887 u22 22),(R (R Z5267 u32 32) u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1918 u102 102),Z6868,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),(R (R (R Z7390 u44 44) u108 108) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3878,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u86 Z1108 86),(R (R Z5716 u32 32) u96 96),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2099,Z6982,Z2099,Z2099⟩,⟨(R u63 Z3037 63),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z465,(R (R (R Z4740 u32 32) u76 76) u96 96),Z465,Z465⟩,⟨Z1370,(R (R Z6275 u44 44) u108 108),Z1370,Z1370⟩,⟨Z2328,(R Z7104 u116 116),Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z7696,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,(R (R (R Z5007 u32 32) u76 76) u96 96),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6751,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2505 u108 108),(R Z7214 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3439,(R (R Z7818 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z964,(R (R Z5463 u32 32) u96 96),Z964,Z964⟩,⟨(R u38 Z1938 38),Z6886,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2852 127),(R (R (R Z7480 u44 44) u108 108) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4054 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R (R Z5746 u32 32) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2133,Z7012,Z2133,Z2133⟩,⟨(R Z3095 u44 44),(R (R Z7592 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z512,Z4782,Z512,Z512⟩,⟨Z1408,Z6555,Z1408,Z1408⟩,⟨(R u38 Z2357 38),(R Z7135 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3254 127),Z7737,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,Z5066,Z715,Z715⟩,⟨Z1762,Z6785,Z1762,Z1762⟩,⟨(R u113 Z2532 113),(R (R Z7252 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,(R (R (R (R Z7846 u44 44) u108 108) u116 116) u118 118),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z5149,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,(R (R Z6824 u44 44) u108 108),Z1817,Z1817⟩,⟨(R u113 Z2577 113),(R Z7293 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z173,Z3774,Z173,Z173⟩,⟨Z985,(R Z5550 u90 90),Z985,Z985⟩,⟨Z2024,Z6909,Z2024,Z2024⟩,⟨Z2961,(R (R (R Z7517 u44 44) u88 88) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z383,(R (R Z4469 u32 32) u96 96),Z383,Z383⟩,⟨Z1292,Z5862,Z1292,Z1292⟩,⟨Z2169,Z7043,Z2169,Z2169⟩,⟨(R u127 Z3163 127),Z7651,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4887,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1482,Z6714,Z1482,Z1482⟩,⟨Z2387,(R (R Z7166 u44 44) u108 108),Z2387,Z2387⟩,⟨Z3321,(R Z7764 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5224 u32 32) u90 90) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1851,(R Z6846 u118 118),Z1851,Z1851⟩,⟨Z2667,Z7355,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1037,(R (R Z5656 u32 32) u96 96),Z1037,Z1037⟩,⟨(R u120 Z2062 120),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3012,(R Z7538 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4539 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1308,Z6123,Z1308,Z1308⟩,⟨Z2229,(R Z7085 u88 88),Z2229,Z2229⟩,⟨Z3209,(R (R (R Z7680 u44 44) u108 108) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z669,(R Z4932 u76 76),Z669,Z669⟩,⟨(R u86 Z1534 86),Z6737,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2454,Z7190,Z2454,Z2454⟩,⟨Z3393,Z7797,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z903 86),Z5309,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u38 Z1925 38),(R Z6872 u118 118),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2770 38),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u86 Z276 86),Z3882,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R Z5728 u32 32) u96 96),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2108,(R Z6990 u118 118),Z2108,Z2108⟩,⟨(R u127 Z3051 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z475,(R Z4749 u76 76),Z475,Z475⟩,⟨Z1388,(R (R (R Z6383 u44 44) u88 88) u108 108),Z1388,Z1388⟩,⟨Z2341,(R Z7115 u116 116),Z2341,Z2341⟩,⟨(R u63 Z3237 63),(R Z7710 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z703,(R Z5014 u76 76),Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6759 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2515 49),(R (R Z7222 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3454,(R Z7828 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,Z5492,Z969,Z969⟩,⟨(R u38 Z1942 38),Z6890,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u120 (R (R Z2909 u88 88) u118 118) 120),(R (R Z7486 u116 116) u118 118),(R u120 (R (R Z2909 u88 88) u118 118) 120),(R u120 (R (R Z2909 u88 88) u118 118) 120)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5764,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2141,Z7018,Z2141,Z2141⟩,⟨Z3110,(R (R (R Z7624 u44 44) u108 108) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z519 15),(R Z4816 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1429,(R (R Z6583 u44 44) u108 108),Z1429,Z1429⟩,⟨Z2361,(R Z7143 u118 118),Z2361,Z2361⟩,⟨(R u127 Z3261 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z719,(R (R Z5091 u32 32) u96 96),Z719,Z719⟩,⟨Z1783,Z6792,Z1783,Z1783⟩,⟨(R u113 Z2537 113),Z7257,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7850 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),Z5153,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,Z6828,Z1822,Z1822⟩,⟨(R u49 Z2596 49),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z186,Z3797,Z186,Z186⟩,⟨Z989,(R Z5580 u90 90),Z989,Z989⟩,⟨Z2029,Z6922,Z2029,Z2029⟩,⟨Z2981,(R Z7521 u88 88),Z2981,Z2981⟩⟩,⟨⟨Z394,(R (R Z4513 u32 32) u96 96),Z394,Z394⟩,⟨Z1296,Z5871,Z1296,Z1296⟩,⟨Z2179,Z7047,Z2179,Z2179⟩,⟨Z3177,Z7660,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),Z4897,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,Z6722,Z1495,Z1495⟩,⟨(R Z2396 u102 102),(R (R Z7170 u116 116) u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3325,(R Z7768 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5247 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6854 u118 118),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2673 u56 56),(R (R Z7365 u44 44) u108 108),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1048 u22 22),(R (R Z5662 u32 32) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u120 Z2066 120),(R (R Z6966 u44 44) u108 108),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R Z3016 u90 90),(R (R Z7544 u88 88) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4550 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1314,(R (R Z6151 u44 44) u108 108),Z1314,Z1314⟩,⟨(R Z2238 u108 108),(R Z7091 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3216,(R (R Z7685 u116 116) u118 118),Z3216,Z3216⟩⟩,⟨⟨Z682,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),Z682,Z682⟩,⟨(R (R Z1549 u90 90) u96 96),Z6742,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2478,(R Z7203 u88 88),Z2478,Z2478⟩,⟨Z3417,(R (R Z7803 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3686,Z87,Z87⟩,⟨Z940,(R (R Z5443 u32 32) u96 96),Z940,Z940⟩,⟨(R u38 Z1930 38),(R (R Z6877 u44 44) u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R Z7429 u44 44) u108 108),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3980,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1129,(R (R Z5736 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2113,Z6997,Z2113,Z2113⟩,⟨(R u127 Z3062 127),(R (R Z7565 u88 88) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z492,(R Z4754 u90 90),Z492,Z492⟩,⟨Z1393,(R (R Z6474 u44 44) u108 108),Z1393,Z1393⟩,⟨Z2345,(R (R Z7123 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u63 Z3242 63),(R (R Z7723 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z707,(R Z5047 u76 76),Z707,Z707⟩,⟨(R u38 Z1723 38),Z6763,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2524 49),(R (R Z7233 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R (R Z7835 u44 44) u108 108) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3747,Z141,Z141⟩,⟨Z973,(R (R (R Z5532 u32 32) u90 90) u96 96),Z973,Z973⟩,⟨Z1977,(R (R Z6896 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z7494 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z4176,Z349,Z349⟩,⟨Z1256,Z5774,Z1256,Z1256⟩,⟨Z2145,(R (R Z7027 u44 44) u108 108),Z2145,Z2145⟩,⟨(R (R Z3122 u108 108) u116 116),Z7635,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4827 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6615,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u38 Z2365 38),(R Z7150 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3267 63),(R (R Z7749 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z723,(R Z5111 u90 90),Z723,Z723⟩,⟨Z1788,(R Z6796 u88 88),Z1788,Z1788⟩,⟨(R u49 Z2542 49),(R (R Z7267 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),(R (R Z5140 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R (R Z6804 u88 88) u118 118),Z1808,Z1808⟩,⟨(R u49 Z2547 49),(R (R (R Z7284 u44 44) u108 108) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z158,Z3761,Z158,Z158⟩,⟨Z978,(R (R (R Z5538 u32 32) u90 90) u96 96),Z978,Z978⟩,⟨Z2004,Z6901,Z2004,Z2004⟩,⟨(R u113 Z2946 113),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z366,(R (R (R Z4377 u32 32) u90 90) u96 96),Z366,Z366⟩,⟨Z1277,Z5823,Z1277,Z1277⟩,⟨Z2156,(R Z7032 u118 118),Z2156,Z2156⟩,⟨(R u63 Z3128 63),Z7643,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z573,(R (R Z4853 u32 32) u96 96),Z573,Z573⟩,⟨Z1469,(R Z6667 u118 118),Z1469,Z1469⟩,⟨Z2375,(R (R Z7158 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7756 u116 116),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z5186,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1831,(R Z6837 u118 118),Z1831,Z1831⟩,⟨(R u113 Z2633 113),Z7333,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3813,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1010,(R (R Z5604 u32 32) u96 96),Z1010,Z1010⟩,⟨Z2035,(R (R Z6941 u44 44) u108 108),Z2035,Z2035⟩,⟨Z2992,(R Z7527 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4528 u32 32) u96 96),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1301,Z5995,Z1301,Z1301⟩,⟨(R Z2184 u108 108),Z7052,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3197,(R (R Z7668 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),(R Z4916 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,(R Z6729 u118 118),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7176,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3341,(R (R Z7787 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R (R Z5263 u32 32) u96 96),Z864,Z864⟩,⟨(R u38 Z1875 38),Z6862,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2738 113),(R (R Z7383 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨(R u86 Z1058 86),(R (R Z5712 u32 32) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2078 u102 102),(R Z6979 u116 116),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u63 Z3024 63),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z4736 u76 76),Z459,Z459⟩,⟨Z1364,Z6219,Z1364,Z1364⟩,⟨Z2316,Z7096,Z2316,Z2316⟩,⟨(R Z3227 u118 118),(R (R Z7692 u44 44) u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z692,(R (R (R Z5004 u32 32) u76 76) u96 96),Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6747,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2502 u108 108),(R Z7211 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3434,(R Z7813 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z951,(R (R Z5459 u32 32) u96 96),Z951,Z951⟩,⟨(R u38 Z1935 38),(R Z6882 u116 116),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2847 127),(R (R Z7448 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4026,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1167,(R (R Z5742 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2125,(R (R Z7004 u44 44) u108 108),Z2125,Z2125⟩,⟨Z3086,(R (R Z7583 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4767,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1402,Z6539,Z1402,Z1402⟩,⟨Z2352,(R (R Z7132 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R Z7728 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,(R Z5059 u90 90),Z712,Z712⟩,⟨(R Z1759 u102 102),(R Z6776 u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2529 113),Z7247,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R (R (R Z7843 u44 44) u108 108) u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),(R (R Z5144 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,Z6818,Z1813,Z1813⟩,⟨(R u49 Z2551 49),(R Z7288 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z165,Z3765,Z165,Z165⟩,⟨Z982,(R Z5545 u90 90),Z982,Z982⟩,⟨Z2010,Z6905,Z2010,Z2010⟩,⟨(R u113 Z2955 113),(R Z7511 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z377,(R Z4393 u90 90),Z377,Z377⟩,⟨(R Z1286 u90 90),Z5846,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2162 u44 44),Z7040,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3153 127),Z7648,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4858 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1479,(R (R (R Z6683 u44 44) u108 108) u118 118),Z1479,Z1479⟩,⟨Z2381,(R (R Z7163 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3318,(R (R (R Z7761 u44 44) u108 108) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R (R Z5211 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1844 u44 44),(R (R Z6843 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2645 u116 116),(R (R Z7348 u44 44) u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u1 Z207 1),Z3843,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5643,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z2045 38),(R Z6947 u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3003,(R Z7533 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4536 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1305,(R (R Z6083 u44 44) u108 108),Z1305,Z1305⟩,⟨Z2189,(R Z7082 u88 88),Z2189,Z2189⟩,⟨Z3201,(R Z7675 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z6734 u88 88),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7184,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,(R Z7792 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z888,Z5270,Z888,Z888⟩,⟨(R Z1919 u102 102),(R (R Z6869 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z7391 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3879,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u86 Z1110 86),(R (R Z5725 u32 32) u96 96),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2104,Z6984,Z2104,Z2104⟩,⟨(R u127 Z3045 127),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z471,(R Z4741 u76 76),Z471,Z471⟩,⟨Z1375,(R (R Z6331 u44 44) u108 108),Z1375,Z1375⟩,⟨Z2329,Z7107,Z2329,Z2329⟩,⟨(R u63 Z3233 63),(R (R Z7700 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z696,(R (R (R Z5008 u32 32) u76 76) u96 96),Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6752,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),Z7218,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3445,(R (R (R Z7824 u44 44) u108 108) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z965,Z5469,Z965,Z965⟩,⟨(R u38 Z1939 38),(R Z6887 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u120 (R (R Z2906 u116 116) u118 118) 120),(R (R (R Z7481 u44 44) u108 108) u118 118),(R u120 (R (R Z2906 u116 116) u118 118) 120),(R u120 (R (R Z2906 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R (R Z5748 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2134,(R Z7013 u116 116),Z2134,Z2134⟩,⟨(R Z3096 u44 44),Z7604,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4799 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1409,(R Z6559 u116 116),Z1409,Z1409⟩,⟨Z2358,Z7136,Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z7740,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z716,Z5068,Z716,Z716⟩,⟨(R Z1763 u102 102),(R (R Z6788 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2533 113),Z7253,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,(R (R (R Z7847 u44 44) u108 108) u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),Z5150,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1818,Z6825,Z1818,Z1818⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z7307 u88 88),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨Z177,Z3793,Z177,Z177⟩,⟨Z986,(R Z5568 u90 90),Z986,Z986⟩,⟨Z2025,(R (R Z6912 u44 44) u108 108),Z2025,Z2025⟩,⟨Z2965,(R Z7518 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z386,(R (R Z4470 u32 32) u96 96),Z386,Z386⟩,⟨Z1293,Z5864,Z1293,Z1293⟩,⟨Z2170,Z7044,Z2170,Z2170⟩,⟨(R u127 Z3164 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4888,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1490,Z6719,Z1490,Z1490⟩,⟨Z2390,(R Z7167 u116 116),Z2390,Z2390⟩,⟨Z3322,Z7765,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5225 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1857,Z6847,Z1857,Z1857⟩,⟨(R Z2670 u56 56),(R (R Z7357 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1044 u22 22),(R (R Z5658 u32 32) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2063,(R Z6955 u88 88),Z2063,Z2063⟩,⟨(R Z3013 u90 90),(R Z7539 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4540 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,Z6135,Z1309,Z1309⟩,⟨Z2230,(R Z7086 u88 88),Z2230,Z2230⟩,⟨Z3210,(R (R Z7681 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z671,(R Z4933 u76 76),Z671,Z671⟩,⟨(R u86 Z1535 86),Z6738,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2475 u44 44),(R (R Z7197 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3394,(R (R Z7798 u44 44) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z914 u90 90),(R (R (R Z5420 u32 32) u90 90) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1927 38),(R (R Z6874 u44 44) u108 108),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2775 u22 22) u56 56),(R (R Z7409 u88 88) u118 118),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨(R u86 Z281 86),Z3884,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R Z5730 u32 32) u96 96),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2109,Z6993,Z2109,Z2109⟩,⟨(R u127 Z3056 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z478,(R Z4750 u76 76),Z478,Z478⟩,⟨Z1389,(R (R Z6431 u44 44) u108 108),Z1389,Z1389⟩,⟨Z2342,(R Z7116 u118 118),Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R (R Z7718 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,(R Z5017 u76 76),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6760,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2517 49),(R Z7224 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3455,(R (R Z7830 u116 116) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z970,Z5504,Z970,Z970⟩,⟨(R u38 Z1943 38),Z6891,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R Z7489 u88 88),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4122,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),Z5770,(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2142,(R Z7020 u118 118),Z2142,Z2142⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7626 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4819 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6591 u116 116),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2362 38),Z7144,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3263 127),Z7744,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z720,(R (R (R Z5104 u32 32) u90 90) u96 96),Z720,Z720⟩,⟨Z1785,(R Z6793 u88 88),Z1785,Z1785⟩,⟨(R u113 Z2538 113),(R (R Z7260 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3501,(R (R Z7852 u116 116) u118 118),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),Z5174,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1824,Z6830,Z1824,Z1824⟩,⟨(R u49 Z2597 49),(R (R Z7317 u88 88) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3799,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z990,(R Z5583 u90 90),Z990,Z990⟩,⟨Z2030,(R (R Z6927 u44 44) u108 108),Z2030,Z2030⟩,⟨Z2984,(R Z7522 u88 88),Z2984,Z2984⟩⟩,⟨⟨Z397,(R (R Z4515 u32 32) u96 96),Z397,Z397⟩,⟨Z1297,Z5959,Z1297,Z1297⟩,⟨Z2180,(R (R Z7048 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3182,(R (R Z7662 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),Z4900,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,Z6723,Z1496,Z1496⟩,⟨(R Z2398 u102 102),(R Z7171 u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3326,(R (R Z7771 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5258 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6855,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2700,Z7366,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1051 86),Z5703,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u120 Z2073 120),Z6972,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3017 u90 90),(R (R (R Z7547 u44 44) u88 88) u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4552 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z6195,Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R (R Z7092 u88 88) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3219,(R Z7686 u116 116),Z3219,Z3219⟩⟩,⟨⟨Z688,(R (R Z4969 u76 76) u90 90),Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6743 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2479 u44 44),(R Z7205 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3418,(R (R Z7808 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3697,Z88,Z88⟩,⟨Z941,(R (R Z5454 u32 32) u96 96),Z941,Z941⟩,⟨(R u38 Z1931 38),(R Z6878 u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z7431 u116 116),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3982,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1130,(R (R Z5737 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2115,(R Z6998 u116 116),Z2115,Z2115⟩,⟨(R u127 Z3063 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z503,(R (R Z4757 u32 32) u96 96),Z503,Z503⟩,⟨Z1394,(R (R Z6475 u44 44) u108 108),Z1394,Z1394⟩,⟨Z2347,(R Z7126 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,(R Z5050 u76 76),Z708,Z708⟩,⟨Z1736,Z6767,Z1736,Z1736⟩,⟨(R u113 Z2525 113),(R Z7235 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,(R (R Z7836 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z146,Z3756,Z146,Z146⟩,⟨Z974,(R (R (R Z5534 u32 32) u90 90) u96 96),Z974,Z974⟩,⟨Z1989,Z6897,Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R Z7500 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,(R (R Z4210 u32 32) u96 96),Z353,Z353⟩,⟨Z1259,Z5775,Z1259,Z1259⟩,⟨Z2146,(R (R (R Z7028 u44 44) u108 108) u116 116),Z2146,Z2146⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7638 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4838 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z6635 u44 44) u108 108),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2366 38),Z7151,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3270 63),Z7750,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5114 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1789,(R Z6799 u88 88),Z1789,Z1789⟩,⟨(R u49 Z2543 49),Z7268,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),(R (R Z5141 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,(R Z6805 u88 88),Z1809,Z1809⟩,⟨(R u49 Z2548 49),(R (R (R Z7285 u44 44) u108 108) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z159,Z3762,Z159,Z159⟩,⟨Z979,(R (R (R Z5540 u32 32) u90 90) u96 96),Z979,Z979⟩,⟨Z2006,Z6902,Z2006,Z2006⟩,⟨(R u113 Z2947 113),(R Z7508 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z369,(R (R (R Z4378 u32 32) u90 90) u96 96),Z369,Z369⟩,⟨Z1280,Z5824,Z1280,Z1280⟩,⟨(R Z2158 u44 44),(R (R Z7034 u116 116) u118 118),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3140 63),Z7644,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z576,(R (R Z4854 u32 32) u96 96),Z576,Z576⟩,⟨Z1470,(R (R Z6675 u44 44) u108 108),Z1470,Z1470⟩,⟨Z2377,Z7159,Z2377,Z2377⟩,⟨(R u127 Z3296 127),Z7758,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z5188,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1834,Z6838,Z1834,Z1834⟩,⟨(R u113 Z2634 113),(R (R Z7338 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3823,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1017 u88 88),(R (R Z5606 u32 32) u96 96),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2037,(R Z6943 u116 116),Z2037,Z2037⟩,⟨Z2994,(R (R Z7528 u88 88) u116 116),Z2994,Z2994⟩⟩,⟨⟨Z406,(R (R Z4530 u32 32) u96 96),Z406,Z406⟩,⟨Z1302,Z6007,Z1302,Z1302⟩,⟨(R Z2185 u108 108),(R Z7054 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3198,Z7669,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),(R Z4917 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,Z6731,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7177,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,(R (R (R Z7788 u44 44) u108 108) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z885 u22 22),(R (R Z5264 u32 32) u96 96),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u38 Z1880 38),(R (R Z6864 u44 44) u108 108),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2739 113),(R (R Z7388 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1075,(R (R Z5713 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2083,(R Z6980 u118 118),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R (R Z7555 u88 88) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z462,(R (R Z4737 u76 76) u90 90),Z462,Z462⟩,⟨Z1366,(R Z6222 u116 116),Z1366,Z1366⟩,⟨Z2319,Z7098,Z2319,Z2319⟩,⟨(R Z3228 u118 118),Z7693,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z693,(R (R (R Z5005 u32 32) u76 76) u96 96),Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6748,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2503 u108 108),(R (R Z7212 u88 88) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3436,(R (R Z7815 u116 116) u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z952,(R (R Z5460 u32 32) u96 96),Z952,Z952⟩,⟨(R u38 Z1936 38),(R Z6883 u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z2849 127),(R Z7450 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,(R (R Z5743 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2130,Z7009,Z2130,Z2130⟩,⟨(R Z3092 u44 44),Z7587,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4770 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1403,Z6543,Z1403,Z1403⟩,⟨(R u38 Z2353 38),Z7133,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3252 127),(R (R Z7730 u116 116) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z713,(R (R Z5062 u32 32) u96 96),Z713,Z713⟩,⟨(R Z1760 u102 102),(R Z6777 u118 118),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2530 113),Z7249,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R (R (R Z7844 u44 44) u108 108) u118 118),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R (R Z5146 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1814,Z6819,Z1814,Z1814⟩,⟨(R u113 Z2575 113),(R (R Z7290 u116 116) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z166,Z3771,Z166,Z166⟩,⟨Z983,(R Z5546 u90 90),Z983,Z983⟩,⟨Z2013,Z6906,Z2013,Z2013⟩,⟨(R u113 Z2956 113),(R Z7512 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z378,(R (R Z4426 u32 32) u96 96),Z378,Z378⟩,⟨Z1287,Z5849,Z1287,Z1287⟩,⟨Z2167,Z7041,Z2167,Z2167⟩,⟨(R u127 Z3154 127),(R Z7649 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4861,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1480,(R (R Z6687 u44 44) u108 108),Z1480,Z1480⟩,⟨Z2384,(R (R (R Z7164 u44 44) u108 108) u116 116),Z2384,Z2384⟩,⟨Z3319,(R (R Z7762 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3598,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z788 79),Z5214,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1845,Z6844,Z1845,Z1845⟩,⟨Z2655,(R Z7351 u118 118),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z212 1),Z3847,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z5653 u32 32) u96 96),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2048,(R Z6948 u88 88),Z2048,Z2048⟩,⟨Z3005,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4537 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1306,Z6103,Z1306,Z1306⟩,⟨(R Z2212 u44 44),(R Z7083 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3202,(R (R Z7678 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z659 79),(R Z4927 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1525 u22 22),Z6735,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7185 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3378,Z7793,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3660,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z889 u22 22),Z5294,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1920 u102 102),Z6870,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2750 u118 118),(R Z7393 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u38 Z262 38),Z3880,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u86 Z1119 86),(R (R Z5726 u32 32) u96 96),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2105,(R (R Z6987 u44 44) u108 108),Z2105,Z2105⟩,⟨(R u127 Z3049 127),(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z472,(R Z4743 u76 76),Z472,Z472⟩,⟨Z1376,(R Z6363 u88 88),Z1376,Z1376⟩,⟨Z2330,Z7110,Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R (R Z7707 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z697,(R (R (R Z5010 u32 32) u76 76) u96 96),Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6754,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),Z7219,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,(R (R (R Z7825 u44 44) u108 108) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z966,Z5484,Z966,Z966⟩,⟨(R u38 Z1940 38),Z6888,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 (R (R (R Z2907 u88 88) u116 116) u118 118) 120),(R (R Z7482 u44 44) u108 108),(R u120 (R (R (R Z2907 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2907 u88 88) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R (R Z5749 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2135,(R Z7014 u118 118),Z2135,Z2135⟩,⟨(R Z3097 u44 44),Z7611,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4802 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1410,(R Z6563 u118 118),Z1410,Z1410⟩,⟨(R u38 Z2359 38),Z7137,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3259 127),Z7741,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z717,Z5072,Z717,Z717⟩,⟨Z1765,(R Z6790 u116 116),Z1765,Z1765⟩,⟨(R u113 Z2534 113),(R Z7254 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R (R (R Z7848 u44 44) u108 108) u118 118),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z749 79),Z5151,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1819,(R Z6826 u116 116),Z1819,Z1819⟩,⟨Z2594,(R Z7308 u88 88),Z2594,Z2594⟩⟩,⟨⟨Z179,Z3794,Z179,Z179⟩,⟨Z987,(R Z5571 u90 90),Z987,Z987⟩,⟨Z2027,(R Z6914 u116 116),Z2027,Z2027⟩,⟨Z2977,(R (R Z7519 u88 88) u116 116),Z2977,Z2977⟩⟩,⟨⟨Z390,(R (R Z4471 u32 32) u96 96),Z390,Z390⟩,⟨Z1294,Z5865,Z1294,Z1294⟩,⟨Z2171,Z7045,Z2171,Z2171⟩,⟨(R u127 Z3165 127),(R Z7657 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,Z4890,Z618,Z618⟩,⟨Z1491,Z6720,Z1491,Z1491⟩,⟨Z2393,(R Z7168 u118 118),Z2393,Z2393⟩,⟨Z3323,(R (R Z7766 u116 116) u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5228 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6851 u44 44) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2671,(R Z7359 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1045 u22 22),(R (R Z5659 u32 32) u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u120 Z2064 120),(R (R Z6957 u88 88) u118 118),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3014 u90 90),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4546 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1310,Z6139,Z1310,Z1310⟩,⟨(R Z2236 u108 108),(R Z7087 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3213,(R Z7682 u116 116),Z3213,Z3213⟩⟩,⟨⟨Z676,(R (R (R Z4955 u32 32) u76 76) u96 96),Z676,Z676⟩,⟨Z1536,Z6739,Z1536,Z1536⟩,⟨(R Z2476 u44 44),Z7198,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3395,Z7799,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z5424 u90 90),Z917,Z917⟩,⟨(R u38 Z1928 38),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2806,Z7411,Z2806,Z2806⟩⟩,⟨⟨(R u86 Z285 86),(R Z3974 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5731 u32 32) u96 96),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2110,Z6994,Z2110,Z2110⟩,⟨(R u127 Z3057 127),(R Z7563 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z483,Z4751,Z483,Z483⟩,⟨Z1390,Z6455,Z1390,Z1390⟩,⟨Z2343,Z7117,Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R Z7721 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z705,(R Z5031 u76 76),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6761 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z7227,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R (R Z7833 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z971,(R (R (R Z5510 u32 32) u90 90) u96 96),Z971,Z971⟩,⟨(R u38 Z1944 38),Z6892,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u120 (R (R (R Z2911 u88 88) u116 116) u118 118) 120),(R Z7491 u88 88),(R u120 (R (R (R Z2911 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2911 u88 88) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4148 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,Z5772,Z1235,Z1235⟩,⟨Z2143,(R (R Z7022 u44 44) u108 108),Z2143,Z2143⟩,⟨(R Z3119 u116 116),(R Z7631 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4820 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6607,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2363 38),(R (R Z7147 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3264,(R Z7746 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z721,(R Z5105 u90 90),Z721,Z721⟩,⟨Z1786,(R Z6794 u88 88),Z1786,Z1786⟩,⟨(R u113 Z2540 113),(R Z7263 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,Z5176,Z758,Z758⟩,⟨Z1825,Z6831,Z1825,Z1825⟩,⟨(R u49 Z2598 49),(R (R Z7318 u88 88) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3800,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z998,(R (R Z5598 u32 32) u96 96),Z998,Z998⟩,⟨(R u38 Z2031 38),(R Z6929 u116 116),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2986,(R Z7523 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4516 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1298,Z5963,Z1298,Z1298⟩,⟨Z2181,Z7049,Z2181,Z2181⟩,⟨Z3194,Z7663,Z3194,Z3194⟩⟩,⟨⟨Z643,(R Z4904 u76 76),Z643,Z643⟩,⟨Z1497,(R (R Z6726 u44 44) u108 108),Z1497,Z1497⟩,⟨(R Z2399 u102 102),(R Z7172 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3327,Z7772,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5260 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z6858 u44 44) u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u49 Z2706 49),(R Z7375 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1052 86),(R (R Z5709 u32 32) u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2074,Z6974,Z2074,Z2074⟩,⟨Z3018,(R Z7548 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),Z4574,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,Z6203,Z1355,Z1355⟩,⟨Z2241,(R (R Z7093 u88 88) u118 118),Z2241,Z2241⟩,⟨Z3222,(R Z7687 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z689,(R (R (R Z4980 u32 32) u76 76) u96 96),Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6744,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2494,(R Z7206 u88 88),Z2494,Z2494⟩,⟨Z3420,(R (R (R Z7809 u44 44) u108 108) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3699,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z948,(R (R Z5456 u32 32) u96 96),Z948,Z948⟩,⟨(R u38 Z1932 38),(R Z6879 u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z7433,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z300,Z3991,Z300,Z300⟩,⟨Z1153,(R (R Z5738 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2116,(R Z6999 u118 118),Z2116,Z2116⟩,⟨Z3068,Z7567,Z3068,Z3068⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4758,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1396,(R (R Z6476 u44 44) u108 108),Z1396,Z1396⟩,⟨Z2348,Z7127,Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R (R (R Z7725 u44 44) u108 108) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z709,(R Z5052 u76 76),Z709,Z709⟩,⟨Z1752,Z6769,Z1752,Z1752⟩,⟨(R u113 Z2526 113),(R Z7236 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,Z7839,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z150,Z3758,Z150,Z150⟩,⟨Z975,(R (R (R Z5535 u32 32) u90 90) u96 96),Z975,Z975⟩,⟨Z1999,(R Z6898 u116 116),Z1999,Z1999⟩,⟨(R u49 Z2932 49),(R Z7501 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z356,Z4246,Z356,Z356⟩,⟨Z1260,Z5779,Z1260,Z1260⟩,⟨Z2153,(R (R (R Z7029 u44 44) u108 108) u118 118),Z2153,Z2153⟩,⟨Z3124,(R Z7640 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4849 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R (R Z6655 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2367,(R (R Z7153 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u127 Z3291 127),(R Z7752 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5116 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1791,(R (R (R Z6801 u44 44) u88 88) u108 108),Z1791,Z1791⟩,⟨(R u49 Z2544 49),(R Z7270 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3542,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z737 15),(R (R Z5142 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1810,(R Z6816 u118 118),Z1810,Z1810⟩,⟨(R u49 Z2549 49),(R (R Z7286 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z161,Z3763,Z161,Z161⟩,⟨Z980,(R (R (R Z5541 u32 32) u90 90) u96 96),Z980,Z980⟩,⟨Z2007,(R Z6903 u88 88),Z2007,Z2007⟩,⟨(R u113 Z2952 113),(R (R Z7509 u88 88) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z372,(R (R (R Z4379 u32 32) u90 90) u96 96),Z372,Z372⟩,⟨(R Z1282 u90 90),Z5833,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2159 u44 44),(R Z7036 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3151 127),Z7645,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z579,(R (R Z4855 u32 32) u96 96),Z579,Z579⟩,⟨Z1471,(R (R (R Z6677 u44 44) u108 108) u116 116),Z1471,Z1471⟩,⟨Z2378,(R Z7160 u116 116),Z2378,Z2378⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7759 u44 44) u108 108),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z5189,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1837,Z6840,Z1837,Z1837⟩,⟨(R u113 Z2635 113),(R Z7340 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5607 u32 32) u96 96),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2039,(R Z6944 u118 118),Z2039,Z2039⟩,⟨Z2997,(R (R Z7529 u88 88) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4532 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1303,(R (R Z6011 u44 44) u108 108),Z1303,Z1303⟩,⟨(R Z2186 u108 108),(R (R Z7063 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3199,(R Z7671 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),(R Z4919 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,Z6732,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7180,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R (R (R Z7789 u44 44) u108 108) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z886 u22 22),(R (R Z5266 u32 32) u96 96),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1911,(R Z6867 u118 118),Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3876,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u86 Z1107 86),(R (R Z5715 u32 32) u96 96),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2084,Z6981,Z2084,Z2084⟩,⟨(R u63 Z3035 63),(R Z7556 u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z463,(R Z4739 u76 76),Z463,Z463⟩,⟨Z1369,Z6255,Z1369,Z1369⟩,⟨Z2326,(R (R Z7102 u44 44) u108 108),Z2326,Z2326⟩,⟨(R Z3229 u118 118),(R Z7695 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z694,(R (R (R Z5006 u32 32) u76 76) u96 96),Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6750 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2504,(R (R Z7213 u88 88) u118 118),Z2504,Z2504⟩,⟨Z3437,(R Z7817 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,(R (R Z5462 u32 32) u96 96),Z960,Z960⟩,⟨(R u38 Z1937 38),Z6884,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2850 127),(R (R Z7479 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4052 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R (R Z5745 u32 32) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2131,(R (R Z7011 u44 44) u108 108),Z2131,Z2131⟩,⟨(R Z3094 u44 44),Z7590,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4773 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1404,(R (R Z6551 u44 44) u108 108),Z1404,Z1404⟩,⟨(R u38 Z2356 38),(R Z7134 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3253 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,Z5063,Z714,Z714⟩,⟨(R Z1761 u102 102),Z6778,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2531 113),Z7251,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R (R Z7845 u44 44) u108 108),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),(R (R Z5147 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,Z6820,Z1815,Z1815⟩,⟨(R u113 Z2576 113),(R Z7291 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z167,Z3773,Z167,Z167⟩,⟨Z984,(R Z5547 u90 90),Z984,Z984⟩,⟨Z2015,Z6907,Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R Z7514 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z380,(R (R Z4428 u32 32) u96 96),Z380,Z380⟩,⟨Z1291,Z5853,Z1291,Z1291⟩,⟨Z2168,Z7042,Z2168,Z2168⟩,⟨(R u127 Z3162 127),(R Z7650 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4866,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1481,Z6713,Z1481,Z1481⟩,⟨Z2386,(R (R (R Z7165 u44 44) u108 108) u118 118),Z2386,Z2386⟩,⟨Z3320,(R Z7763 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3601,Z35,Z35⟩,⟨(R u79 Z793 79),(R Z5222 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1848,(R Z6845 u116 116),Z1848,Z1848⟩,⟨Z2656,Z7354,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z213 1),Z3848,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1023,(R (R Z5655 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2061,(R Z6949 u88 88),Z2061,Z2061⟩,⟨Z3008,(R Z7535 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4538 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z6107,Z1307,Z1307⟩,⟨(R Z2214 u44 44),(R Z7084 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3203,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z660 79),(R Z4929 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1526 u22 22) u32 32),Z6736,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7186 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,(R (R Z7794 u116 116) u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z902 86),Z5297,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R Z1922 u102 102),(R Z6871 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2761 38),(R (R Z7395 u116 116) u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R Z268 u22 22),Z3881,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u86 Z1123 86) u88 88),(R (R Z5727 u32 32) u96 96),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2107,(R Z6989 u116 116),Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z473,(R Z4746 u76 76),Z473,Z473⟩,⟨Z1381,(R Z6379 u88 88),Z1381,Z1381⟩,⟨Z2339,(R (R Z7113 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z7708,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,(R (R (R Z5011 u32 32) u76 76) u96 96),Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6756,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),Z7220,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,(R (R Z7826 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z967,Z5486,Z967,Z967⟩,⟨(R u38 Z1941 38),Z6889,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u120 (R (R (R Z2908 u88 88) u116 116) u118 118) 120),(R Z7483 u116 116),(R u120 (R (R (R Z2908 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2908 u88 88) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4079 u32 32) u76 76) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1188,(R (R Z5752 u32 32) u96 96),Z1188,Z1188⟩,⟨Z2136,Z7015,Z2136,Z2136⟩,⟨Z3101,(R (R Z7618 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1414,Z6579,Z1414,Z1414⟩,⟨Z2360,(R (R Z7140 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u127 Z3260 127),Z7742,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z718,(R Z5088 u90 90),Z718,Z718⟩,⟨Z1770,(R Z6791 u118 118),Z1770,Z1770⟩,⟨(R u113 Z2535 113),(R Z7255 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R (R Z7849 u116 116) u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z750 79),Z5152,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,(R Z6827 u118 118),Z1821,Z1821⟩,⟨(R u49 Z2595 49),(R Z7311 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z183,Z3795,Z183,Z183⟩,⟨Z988,(R Z5577 u90 90),Z988,Z988⟩,⟨Z2028,(R Z6915 u118 118),Z2028,Z2028⟩,⟨Z2978,(R (R Z7520 u88 88) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z392,(R (R Z4472 u32 32) u96 96),Z392,Z392⟩,⟨Z1295,Z5868,Z1295,Z1295⟩,⟨Z2172,Z7046,Z2172,Z2172⟩,⟨(R u127 Z3166 127),Z7659,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4894,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,Z6721,Z1494,Z1494⟩,⟨(R Z2395 u102 102),Z7169,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3324,(R Z7767 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5236 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1867 u116 116),Z6852,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2672 u56 56),(R Z7360 u118 118),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),(R (R Z5661 u32 32) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2065,(R Z6958 u88 88),Z2065,Z2065⟩,⟨(R Z3015 u90 90),(R Z7542 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4548 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1312,Z6147,Z1312,Z1312⟩,⟨(R Z2237 u108 108),(R (R (R Z7090 u44 44) u88 88) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3215,(R Z7683 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z677,(R Z4958 u76 76),Z677,Z677⟩,⟨(R u86 Z1546 86),Z6740,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2477 u44 44),(R Z7202 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3412,(R Z7801 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3684,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,(R (R Z5432 u32 32) u96 96),Z922,Z922⟩,⟨(R u38 Z1929 38),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2826 63),Z7424,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z3976 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R Z5734 u32 32) u96 96),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2112,(R (R Z6996 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u127 Z3061 127),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z484,Z4753,Z484,Z484⟩,⟨Z1392,(R (R Z6473 u44 44) u108 108),Z1392,Z1392⟩,⟨Z2344,Z7118,Z2344,Z2344⟩,⟨(R u63 Z3241 63),Z7722,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z706,(R Z5040 u76 76),Z706,Z706⟩,⟨Z1712,(R Z6762 u118 118),Z1712,Z1712⟩,⟨(R u49 Z2522 49),Z7230,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3458,(R (R (R Z7834 u44 44) u108 108) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3741,Z139,Z139⟩,⟨Z972,(R (R (R Z5521 u32 32) u90 90) u96 96),Z972,Z972⟩,⟨(R u38 Z1946 38),Z6893,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2912,(R Z7492 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z4152,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1236,Z5773,Z1236,Z1236⟩,⟨Z2144,(R Z7024 u116 116),Z2144,Z2144⟩,⟨(R (R Z3121 u108 108) u116 116),Z7633,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4822 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6611 u44 44) u108 108),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2364,Z7148,Z2364,Z2364⟩,⟨(R u63 Z3265 63),Z7747,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z722,(R Z5107 u90 90),Z722,Z722⟩,⟨Z1787,(R Z6795 u88 88),Z1787,Z1787⟩,⟨Z2541,Z7264,Z2541,Z2541⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),Z5177,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1828,(R (R Z6834 u44 44) u108 108),Z1828,Z1828⟩,⟨(R u49 Z2610 49),(R Z7319 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z190,Z3810,Z190,Z190⟩,⟨Z999,(R (R Z5600 u32 32) u96 96),Z999,Z999⟩,⟨(R u38 Z2032 38),(R Z6930 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2989,(R Z7524 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4522 u32 32) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1299,(R Z5975 u88 88),Z1299,Z1299⟩,⟨Z2182,(R Z7050 u116 116),Z2182,Z2182⟩,⟨Z3195,(R Z7665 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,Z6727,Z1499,Z1499⟩,⟨(R Z2400 u102 102),Z7173,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3328,(R (R Z7777 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5261 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z6860 u116 116),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z7376,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3868,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1053 86),(R (R Z5710 u32 32) u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u120 Z2075 120),(R (R Z6977 u44 44) u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 Z3019 63),(R (R Z7549 u88 88) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4696,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,Z6211,Z1357,Z1357⟩,⟨Z2295,(R Z7094 u88 88),Z2295,Z2295⟩,⟨(R Z3224 u118 118),Z7689,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z690,(R (R (R Z4991 u32 32) u76 76) u96 96),Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6745 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2495,(R Z7207 u88 88),Z2495,Z2495⟩,⟨Z3432,(R (R (R Z7810 u44 44) u108 108) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z949,(R (R Z5457 u32 32) u96 96),Z949,Z949⟩,⟨(R u38 Z1933 38),Z6880,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R Z7439 u44 44) u108 108),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4006 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1154,(R (R Z5739 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2121,Z7000,Z2121,Z2121⟩,⟨Z3071,(R (R Z7573 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z507 u76 76),Z4764,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1397,(R (R Z6515 u44 44) u108 108),Z1397,Z1397⟩,⟨(R u38 Z2350 38),Z7129,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3249 127),(R (R Z7726 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,(R Z5053 u76 76),Z710,Z710⟩,⟨Z1754,Z6771,Z1754,Z1754⟩,⟨(R u113 Z2527 113),Z7237,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R (R Z7840 u116 116) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3759,Z152,Z152⟩,⟨Z976,(R (R (R Z5536 u32 32) u90 90) u96 96),Z976,Z976⟩,⟨Z2001,(R Z6899 u118 118),Z2001,Z2001⟩,⟨(R u113 Z2940 113),(R Z7502 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z359,(R (R Z4326 u32 32) u96 96),Z359,Z359⟩,⟨Z1273,Z5785,Z1273,Z1273⟩,⟨Z2154,(R (R Z7030 u44 44) u108 108),Z2154,Z2154⟩,⟨(R u63 Z3125 63),(R Z7641 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4851 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,Z6659,Z1452,Z1452⟩,⟨(R u38 Z2368 38),(R Z7156 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R Z7754 u44 44) u108 108),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5127 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1799,(R Z6802 u88 88),Z1799,Z1799⟩,⟨(R u49 Z2545 49),Z7279,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33355 ok33355)
