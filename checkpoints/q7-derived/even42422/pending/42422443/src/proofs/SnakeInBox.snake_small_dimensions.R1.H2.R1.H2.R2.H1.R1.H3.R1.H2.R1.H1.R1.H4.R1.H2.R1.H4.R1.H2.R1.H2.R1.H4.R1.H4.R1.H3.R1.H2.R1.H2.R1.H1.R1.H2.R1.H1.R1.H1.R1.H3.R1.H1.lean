import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s25427 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260771) (lf 90117) (lf 90117)) (node (lf 32438613270539) (lf 954855486422417448) (lf 32438613270539) (lf 32438613270539)) (node (lf 7583965201) (lf 15839256684) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 846767996390572070) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 819747502097350696) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 119860592590926) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 945864779774967878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 134154378182736) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 11543085072) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557187757) (lf 1135039055815114848) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925351) (lf 990866690986508296) (lf 1925351) (lf 1925351)) (lf 8658034753)) (node (node (lf 2214830105) (lf 1135026961187029016) (lf 2214830105) (lf 2214830105)) (node (lf 5436399625) (lf 103360468844580) (lf 5436399625) (lf 5436399625)) (node (lf 13429734148749317144620) (lf 9932963860) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522871))) (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 33538124898341) (lf 119858310889516) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361377491) (lf 122610043469874) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205973) (lf 8707709972986590625834) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222795) (lf 12483584058) (lf 11745222795) (lf 11745222795)) (node (lf 31339772715033) (lf 131956025983066) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 111057654505546) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 8117414167024857743410) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627475) (lf 105559559241744) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 1004410478170505224) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 101164197019656) (lf 7852564549) (lf 7852564549)) (lf 3318163)) (node (node (lf 1368227) (lf 116558702215196) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 14966128676) (lf 15772278987) (lf 15772278987)) (node (lf 7584211051) (lf 9003001981259928535060) (lf 7584211051) (lf 7584211051)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 7822239238048180518958) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 101162049855544) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 12348883000) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 927843788759089210) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780456) (lf 1080966172667281466) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103053766869) (lf 1099000918584492112) (lf 139103053766869) (lf 139103053766869)) (node (lf 9335178535360133824700) (lf 8117459212916736180292) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805813397) (lf 864776894657298456) (lf 10805813397) (lf 10805813397)) (node (lf 869299194305118368) (lf 122605478903828) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781927) (lf 7231970428395444469768) (lf 16577781927) (lf 16577781927)) (lf 3522841)) (node (node (lf 96218610196615) (lf 9298140883638609985564) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611397) (lf 860288695306485802) (lf 15906611397) (lf 15906611397)) (node (lf 62129856946281) (lf 13959299108) (lf 62129856946281) (lf 62129856946281)) (lf 3359055))) (node (node (node (lf 1677860873) (lf 1335320) (lf 1677860873) (lf 1677860873)) (node (lf 837769598262853778) (lf 116560715481146) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834406084) (lf 945863680263340100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641107641) (lf 13154189380) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117108525670533) (lf 119857706958938) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029098) (lf 9298239990318203011150) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 134155385634932) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 990900776652734534) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 12482723864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369543813) (lf 118757188689940) (lf 15369543813) (lf 15369543813)) (node (lf 7315742763) (lf 972892977360420872) (lf 7315742763) (lf 7315742763)) (lf 3260711)) (node (node (lf 57728185999399) (lf 116559507521576) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717199) (lf 12819333180) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 14496366628) (lf 1990771) (lf 1990771)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3178861) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 9298122875837170237480) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 16375513183) (lf 1728595) (lf 1728595)) (node (lf 66528306045013) (lf 118758396723238) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1417355) (lf 1080956280485314600) (lf 1417355) (lf 1417355)) (node (lf 135802102669479) (lf 138552290541646) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564376788) (lf 108858631249990) (lf 14564376788) (lf 14564376788)) (node (lf 16846119099) (lf 129756465823826) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598996) (lf 12482723856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139100906021037) (lf 14966128703) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925283) (lf 91268592222216) (lf 1925283) (lf 1925283)) (lf 17249050873)) (node (node (lf 2214797329) (lf 92369446043676) (lf 2214797329) (lf 2214797329)) (node (lf 7046995977) (lf 108864469516324) (lf 7046995977) (lf 7046995977)) (node (lf 132507057873069) (lf 7748515297854340235284) (lf 132507057873069) (lf 132507057873069)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 1351139265865949220) (lf 138550008840236) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 8929206032956583854226) (lf 122607492726834) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 114361155321906) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13892968591) (lf 1335392) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023593) (lf 16643981408) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057755) (lf 1062972121162809418) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 118759604682808) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698373275) (lf 1135020364117164048) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 909801897895477256) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 111059801817096) (lf 15906676933) (lf 15906676933)) (lf 3440913)) (node (node (lf 88255274378863047984037892) (lf 131951865233436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832771275) (lf 1004400584578973734) (lf 14832771275) (lf 14832771275)) (node (lf 7449731119) (lf 828753594659684388) (lf 7449731119) (lf 7449731119)) (lf 3293509))) (node (node (node (lf 10134560903) (lf 94568939094032) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 9298023799943902789678) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 1004418178241675324) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577650871) (lf 108864268189756) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 102265520914490) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232307) (lf 8855365002464456196160) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053766813) (lf 115455701016658) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 972892981386952772) (lf 1056863) (lf 1056863))) (node (node (lf 12684861589) (lf 774711497837576216) (lf 12684861589) (lf 12684861589)) (node (lf 1153027620231119008) (lf 12819005460) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584161895) (lf 846751503716155400) (lf 7584161895) (lf 7584161895)) (lf 3522845)) (node (node (lf 100617059360903) (lf 9298275991627431346204) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472298791108) (lf 945860936517435434) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13577312605488510992464) (lf 852004) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3162451))) (node (node (node (lf 9195012228) (lf 774708756574732316) (lf 9195012228) (lf 9195012228)) (node (lf 8929061901273685835922) (lf 131953878499386) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834291348) (lf 990899676537126980) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445854497302812229816) (lf 14497136710) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116558232961156) (lf 1135039058432458864) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 9298140914424935563348) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 129749620686943) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 1098997070293794896) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 14362001432) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 81370840555540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 990866691792273416) (lf 15906726059) (lf 15906726059)) (lf 3309867)) (node (node (lf 57727112224777) (lf 131952670539816) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 14966882372) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255332435) (lf 765703203097755686) (lf 8255332435) (lf 8255332435)) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 1116985074618466344) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 882803389875388466) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724918087124272316500) (lf 101166478721066) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1417373) (lf 11543273516) (lf 1417373) (lf 1417373)) (node (lf 9076653869361651925158) (lf 131955623329876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644776148) (lf 1099000917913403462) (lf 16644776148) (lf 16644776148)) (node (lf 68727732019293) (lf 15839461484) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3959660571) (lf 14362001424) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 74773166325768) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 8117315064743311228936) (lf 1876069) (lf 1876069)) (lf 17249018049)) (node (node (lf 6509830161) (lf 756690505747988508) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 122609505796132) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 9002902902068126203924) (lf 132507057823917) (lf 132507057823917)) (lf 3277117))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 129754989961386) (lf 100067235512366) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045651) (lf 882806688410271800) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 103366441533496) (lf 2023543) (lf 2023543))) (node (node (lf 1225023080250851336) (lf 16644595832) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 106115288719529) (lf 138555109113976) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718605853) (lf 1004418179583852624) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 882808888037507132) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569877) (lf 117654187327504) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 118756383383560) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 9127657480) (lf 7449944167) (lf 7449944167)) (lf 3178773)) (node (node (lf 30239724216359) (lf 864776896805077020) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611403) (lf 1004411579695415334) (lf 15906611403) (lf 15906611403)) (node (lf 16175194287) (lf 91266444738596) (lf 16175194287) (lf 16175194287)) (lf 3227975))) (node (node (node (lf 13355835527) (lf 102265520603152) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 105565330604086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510599237829) (lf 891820484734795844) (lf 121510599237829) (lf 121510599237829)) (node (lf 13872528070710259515496) (lf 12617318460) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161436819) (lf 105564055797824) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 8043735292514105196622) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 1062972121699680338) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 118760409989188) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939732) (lf 927833887449874456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 680003) (lf 882786897200971796) (lf 680003) (lf 680003)) (node (lf 8121098345) (lf 8117450172732132589576) (lf 8121098345) (lf 8121098345)) (lf 3522847)) (node (node (lf 8486285992611741450374) (lf 7895981175048344272936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929432590) (lf 990885382885965866) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107217) (lf 891813885987192868) (lf 132507192107217) (lf 132507192107217)) (lf 3293523))) (node (node (node (lf 11275411588) (lf 864780749122306076) (lf 11275411588) (lf 11275411588)) (node (lf 31339772698647) (lf 116561118134336) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248573974) (lf 1062957271447494724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 114362765934666) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 6442647568) (lf 3691192343) (lf 3691192343)) (node (lf 33539064438813) (lf 1080981565830070358) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 81372987424776) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 120960775422044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 16643981336) (lf 1564827) (lf 1564827)) (node (lf 963883583311200390) (lf 1062972117538930708) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250155) (lf 101165002326036) (lf 16846250155) (lf 16846250155)) (lf 3457327)) (node (node (lf 101166412513416) (lf 7896026211044618059816) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510223439) (lf 13960208464) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 114360350015526) (lf 16846332147) (lf 16846332147)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 102266124582956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605092925651) (lf 945860937054306354) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320661) (lf 14496907306) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301739535) (lf 981879287706239020) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 118760813355082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 134155183489116) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 16643981328) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730652) (lf 860285394489851912) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 6936741458422261956616) (lf 7047258149) (lf 7047258149)) (lf 3187075)) (node (node (lf 303139) (lf 100066027552796) (lf 303139) (lf 303139)) (node (lf 12175328513094792527882) (lf 14967046180) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 9002956945263654748180) (lf 16980484325) (lf 16980484325)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 11142112669538808283150) (lf 11677728814) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158293) (lf 909832140437930040) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 114361557975096) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 981884785264377910) (lf 1204243) (lf 1204243)) (node (lf 105565532897448) (lf 963870382258569270) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718556701) (lf 114356189388880) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 936852083566051388) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164998020239958042) (lf 136347495694352) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11806492703664705601568) (lf 122604674154504) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 7231952413996934955016) (lf 6912794663) (lf 6912794663)) (lf 3375385)) (node (node (lf 56628540203047) (lf 954848889352650780) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906513093) (lf 1062940778773078054) (lf 15906513093) (lf 15906513093)) (node (lf 16040911023) (lf 11945787428) (lf 16040911023) (lf 16040911023)) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 131952334995472) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920813158002606098) (lf 136351656640566) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311307415701) (lf 1004413780731969604) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775554745) (lf 114362363281476) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981044251920580612) (lf 1135020366734786638) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001394393259) (lf 981897974907617358) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 14496366687) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1062957271447568452) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 1134999473395925016) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 1004413777510744084) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 8117459179931387346952) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260709)) (node (node (lf 31338833174565) (lf 100066832859176) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858267791) (lf 1098983323848310826) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507124990160) (lf 1098979471933243428) (lf 132507124990160) (lf 132507124990160)) (lf 3424599))) (node (node (node (lf 1171595) (lf 774711505823563816) (lf 1171595) (lf 1171595)) (node (lf 65424633258007) (lf 131954281152576) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 909835982755938374) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 14497218640) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 774711497837576208) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 1135026961187078234) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 9127100424) (lf 1892581) (lf 1892581)) (lf 8658067553)) (node (node (lf 1826967) (lf 105559559241752) (lf 1826967) (lf 1826967)) (node (lf 5436399685) (lf 122606686879780) (lf 5436399685) (lf 5436399685)) (node (lf 68727060930667) (lf 114359142055956) (lf 68727060930667) (lf 68727060930667)) (lf 3277107)) (node (node (lf 101166412513416) (lf 9150449844055423057960) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750412305) (lf 1769663) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 828753597881057318) (lf 16577880243) (lf 16577880243)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 8855392010868080934952) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192721) (lf 15838576735) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 8707709970787567370278) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 837761900606865448) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 13825212494) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1004418178912763974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 14497235026) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 94564442800144) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187741) (lf 1135043453861691488) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 74773770305544) (lf 1990887) (lf 1990887)) (lf 8657969249)) (node (node (lf 2214830097) (lf 131948912312344) (lf 2214830097) (lf 2214830097)) (node (lf 7047012361) (lf 107764957872164) (lf 7047012361) (lf 7047012361)) (node (lf 13429788191944845590572) (lf 129752305074196) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3309941) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 11543511084) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206034056162730178) (lf 990896933328093234) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461525) (lf 101167015591986) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706443) (lf 12886237248) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136297) (lf 136354072559706) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 122609103339594) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 7674728341350577111096) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111123) (lf 1080969471201902608) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 891817738707189768) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 103363220307976) (lf 7852564517) (lf 7852564517)) (lf 3326211)) (node (node (lf 1400995) (lf 117658213859356) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 129749620613156) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 1098959680724336660) (lf 7584211047) (lf 7584211047)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 7822257252446690033710) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 122607895380024) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880247) (lf 129754720993336) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 954865386523361338) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261800) (lf 1135009369001033786) (lf 136352328261800) (lf 136352328261800)) (node (lf 121510733455517) (lf 118761349439570) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872510601273245884) (lf 891820485338775620) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914654638229) (lf 981870486713761816) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231151800) (lf 1004393986301149204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 7305757404690416893960) (lf 15503777959) (lf 15503777959)) (lf 3391773)) (node (node (lf 127005338443943) (lf 1080949679992864796) (lf 127005338443943) (lf 127005338443943)) (node (lf 1810629) (lf 882810541734133802) (lf 1810629) (lf 1810629)) (node (lf 70926084186217) (lf 14093533220) (lf 70926084186217) (lf 70926084186217)) (lf 3440975))) (node (node (node (lf 2751602697) (lf 548888) (lf 2751602697) (lf 2751602697)) (node (lf 1089973376620322978) (lf 117660227125306) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8117540287063797563540) (lf 1004418178778546244) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303956054201) (lf 129755526299716) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85771907383428) (lf 119859854442586) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 963886874932985940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 120953259155548) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 972892982192259152) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 12885426200) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 122610043224084) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 990910674404868104) (lf 7181262891) (lf 7181262891)) (lf 3309863)) (node (node (lf 57727112241161) (lf 117659019165736) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 12617244732) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 120953259130916) (lf 7852679251) (lf 7852679251)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218878664843) (lf 981877084186689576) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618231379) (lf 16376389748) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389332) (lf 990883184466690086) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11611119749) (lf 1134999476013858856) (lf 11611119749) (lf 11611119749)) (node (lf 100617327796375) (lf 117661971955796) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006221012) (lf 122608834904134) (lf 136354006221012) (lf 136354006221012)) (node (lf 9298289549712696230074) (lf 134154512400466) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598984) (lf 12885426192) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139100906021021) (lf 860268901815189512) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 6789149491433807593480) (lf 1990851) (lf 1990851)) (lf 17249050865)) (node (node (lf 4362346521) (lf 7822176177757792567324) (lf 4362346521) (lf 4362346521)) (node (lf 7047094281) (lf 108858027065380) (lf 7047094281) (lf 7047094281)) (node (lf 16980484331) (lf 972885281584218132) (lf 16980484331) (lf 16980484331)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 12684992683) (lf 7822239236948668891180) (lf 12684992683) (lf 12684992683)) (node (lf 8929206034056095482002) (lf 1062954527366152242) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498644) (lf 120958225186866) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 927837190347636870) (lf 786499) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524816023577) (lf 16912449632) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555816989) (lf 1098989372571549770) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 7305793462074738245692) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618171440365453450) (lf 981901273039798288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 936823495659749384) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 114358336749576) (lf 16443547845) (lf 16443547845)) (lf 3457297)) (node (node (lf 10773348921001831055364) (lf 136349911810076) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1712331) (lf 1004403883113906214) (lf 1712331) (lf 1712331)) (node (lf 16175194347) (lf 846767993437601828) (lf 16175194347) (lf 16175194347)) (lf 3342661))) (node (node (node (lf 11208302727) (lf 1335312) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 927837187193028654) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 990895278490615868) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 114361826410556) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1135009371618508858) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 1080969471202164800) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353237) (lf 122609640210514) (lf 16980353237) (lf 16980353237)) (node (lf 1007735) (lf 8117513256112264724548) (lf 1007735) (lf 1007735))) (node (node (lf 14832345237) (lf 11274616856) (lf 14832345237) (lf 14832345237)) (node (lf 565315) (lf 860285395295158292) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 7305793433487435923464) (lf 8121032807) (lf 8121032807)) (lf 3359007)) (node (node (lf 127005875364007) (lf 94569274638376) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 118760074985514) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 15838576676) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3195219))) (node (node (node (lf 92368171745412) (lf 10940022812) (lf 92368171745412) (lf 92368171745412)) (node (lf 1499191) (lf 136351925076026) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 107759119622212) (lf 1761367) (lf 1761367)) (node (lf 1121531563521802424) (lf 120959567364166) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954848892909928580) (lf 92361661284368) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738222026797) (lf 1080980466318442580) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095471648) (lf 129757338239080) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023615) (lf 990910679370924114) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 14630469656) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 122605479460884) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 1062924286098735112) (lf 16040943819) (lf 16040943819)) (lf 3457325)) (node (node (lf 57728185999369) (lf 136350717116456) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125265038) (lf 13289119814) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255332403) (lf 8707628905994274553894) (lf 8255332403) (lf 8255332403)) (lf 3293533)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 1134999473396383784) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 891817741525762098) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781798484) (lf 103365502009386) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 94568470102148) (lf 819749701120606252) (lf 94568470102148) (lf 94568470102148)) (node (lf 9076653869361651925142) (lf 136353669906516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 936859785985917002) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 16376332404) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 14630469648) (lf 6107144219) (lf 6107144219)) (node (lf 139100905906333) (lf 122604673597448) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315726437) (lf 747672311913824264) (lf 7315726437) (lf 7315726437)) (lf 17248952513)) (node (node (lf 6510092321) (lf 9297915703657241051164) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 115455096930340) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980517101) (lf 9002947938064399990804) (lf 16980517101) (lf 16980517101)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 1004410481391730744) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 107764488110136) (lf 8121147479) (lf 8121147479))) (node (node (lf 1225023081257508878) (lf 16912769148) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 136902151184567) (lf 7084387493895012302902) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057749) (lf 118761215221840) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 972886383780216892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478020867438799962132) (lf 119853210615824) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11806208975238779568160) (lf 122610043125768) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986815079) (lf 129751499767816) (lf 7986815079) (lf 7986815079)) (lf 3277077)) (node (node (lf 30239321546759) (lf 8043708243428550230044) (lf 30239321546759) (lf 30239321546759)) (node (lf 1810635) (lf 1004418176765280294) (lf 1810635) (lf 1810635)) (node (lf 16040943823) (lf 1062940778772611108) (lf 16040943823) (lf 16040943823)) (lf 3424585))) (node (node (node (lf 11208417415) (lf 105564055535632) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 134705007239381) (lf 1004411581708681284) (lf 134705007239381) (lf 134705007239381)) (node (lf 13872528070710259515448) (lf 129754989428796) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7748434236364146507923) (lf 1135012670153392192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 9298113889528636407886) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 1098993770618060882) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138689183988937637950) (lf 1098997069488488516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 981877083783626776) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 1004410478975811604) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 882780300735184904) (lf 66528037642281) (lf 66528037642281)) (lf 3178789)) (node (node (lf 8486322021408760414342) (lf 774711501327269928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858300615) (lf 93465468461098) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347153) (lf 118759604289572) (lf 141303419347153) (lf 141303419347153)) (lf 3342675))) (node (node (node (lf 1138699) (lf 981874339434151964) (lf 1138699) (lf 1138699)) (node (lf 65424767508519) (lf 117660629778496) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 1098986074036666436) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 14497169482) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 10469212176) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860077) (lf 1135024762163822678) (lf 68723570860077) (lf 68723570860077)) (node (lf 942183) (lf 9002677715489687502856) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 1098999269853921372) (lf 2105473) (lf 2105473))) (node (node (lf 1826971) (lf 16912449560) (lf 1826971) (lf 1826971)) (node (lf 1035941177349128326) (lf 1098983322371915796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772246187) (lf 103364025614356) (lf 15772246187) (lf 15772246187)) (lf 3506479)) (node (node (lf 12349415590) (lf 9150404808059149271080) (lf 12349415590) (lf 12349415590)) (node (lf 7583965263) (lf 13959422032) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 14496874534) (lf 16443662547) (lf 16443662547)) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (node (lf 8633913990596238000266) (lf 105564659515436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 118211795902611) (lf 1004418177570586674) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 11409358890) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301723147) (lf 1080958479508570156) (lf 5301723147) (lf 5301723147)) (node (lf 35737953558569) (lf 136353804124246) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 118760812568650) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 15838576744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 16912449552) (lf 10537361547) (lf 10537361547)) (node (lf 9298023808194401632412) (lf 828737104602660872) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7852630117) (lf 7674611221371986198536) (lf 7852630117) (lf 7852630117)) (lf 3219847)) (node (node (lf 319523) (lf 102265050841116) (lf 319523) (lf 319523)) (node (lf 12175328519691862294538) (lf 120952655151140) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484269) (lf 118757188763668) (lf 16980484269) (lf 16980484269)) (lf 3473729))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 11142328850567594852390) (lf 131953073193006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 1004417078461595704) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 115461069619256) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 100066497658934) (lf 3422724115) (lf 3422724115)) (node (lf 1116998273120780456) (lf 864793389479493690) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12839492374438441861204) (lf 122609505992784) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 118759873118268) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537361557) (lf 138546787385360) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705568800) (lf 1062924286098661384) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 7674674271766769500168) (lf 16040911047) (lf 16040911047)) (lf 3424537)) (node (node (lf 88859811084653856798556166) (lf 9298113862040845713436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712325) (lf 1099000915765919782) (lf 1712325) (lf 1712325)) (node (lf 16040714415) (lf 12348489764) (lf 16040714415) (lf 16040714415)) (lf 3260747))) (node (node (node (lf 1122313) (lf 138549404860432) (lf 1122313) (lf 1122313)) (node (lf 11289920815357025861650) (lf 138550679928886) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704738771093) (lf 936856481008582724) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775325369) (lf 115461874925636) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182981046450943836164) (lf 116559172075604) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 9298140911126400680014) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 14967046248) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 936857581124190278) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 11543085080) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 936830092729516052) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 891787499989942280) (lf 1925227) (lf 1925227)) (lf 3309861)) (node (node (lf 22542605918217) (lf 102265856147496) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967695) (lf 12819251250) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731837136) (lf 103361072824356) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3359067))) (node (node (node (lf 1269899) (lf 11274616867) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123407855638) (lf 136352327729216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 936857586962661446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599027) (lf 120960238452816) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 11274616848) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 9298239996915272777818) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 828737101985251336) (lf 1925349) (lf 1925349)) (lf 8658067521)) (node (node (lf 1564815) (lf 1116998268757737496) (lf 1564815) (lf 1564815)) (node (lf 7047012421) (lf 1564708) (lf 7047012421) (lf 7047012421)) (node (lf 68727060930661) (lf 115458653700116) (lf 68727060930661) (lf 68727060930661)) (lf 3326259)) (node (node (lf 12349415560) (lf 7822347321140702724136) (lf 12349415560) (lf 12349415560)) (node (lf 62127843434513) (lf 14765514844) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 7231970444888118886438) (lf 16846315731) (lf 16846315731)) (lf 3539297))))) (node (node (node (node (node (lf 286725) (lf 3342691) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 9298113868637915480104) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174948559) (lf 15839518828) (lf 16174948559) (lf 16174948559)) (node (lf 66528306159701) (lf 8707745999584586399782) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624500363) (lf 864783498371137576) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 131955220676686) (lf 135802102669491) (lf 135802102669491)) (node (lf 136903762043093) (lf 122610043633734) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846250203) (lf 120960372670546) (lf 16846250203) (lf 16846250203))) (node (node (lf 84626873552489231146975240) (lf 11677319184) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139101174472891) (lf 122606687084582) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892515) (lf 1062924286098178056) (lf 1892515) (lf 1892515)) (lf 8657969217)) (node (node (lf 4362346525) (lf 136347495694360) (lf 4362346525) (lf 4362346525)) (node (lf 7047094341) (lf 107758515421220) (lf 7047094341) (lf 7047094341)) (node (lf 139104396091627) (lf 134150351650836) (lf 139104396091627) (lf 139104396091627)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3342709) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723179) (lf 131952938975276) (lf 59927477723179) (lf 59927477723179)) (node (lf 8043744303020015894674) (lf 105015306682418) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 103366038880306) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745222791) (lf 14631067738) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136281) (lf 138553095848026) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1062960575552520266) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 882806689014251576) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550627467) (lf 113256140750864) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 891787499385962504) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 107761266884616) (lf 6778560549) (lf 6778560549)) (lf 3375377)) (node (node (lf 1466531) (lf 119857237147676) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 134155384815652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 765703198936973348) (lf 7584211023) (lf 7584211023)) (lf 3227973))) (node (node (node (lf 4765048839) (lf 10938941456) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 7822284274044454305838) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510599237843) (lf 1062954527768805432) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577781975) (lf 134152767569976) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 963872585778118714) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 8043708263219759530048) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 122610043732050) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 972891881875308612) (lf 1056891) (lf 1056891))) (node (node (lf 12684894365) (lf 85768349646872) (lf 12684894365) (lf 12684894365)) (node (lf 9445602264933595545760) (lf 860280997248581652) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720617126) (lf 7674692286165279014920) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473693)) (node (node (lf 100616656707719) (lf 1116978477548699676) (lf 100616656707719) (lf 100616656707719)) (node (lf 1941701) (lf 882798991828877354) (lf 1941701) (lf 1941701)) (node (lf 62129722695761) (lf 1769508) (lf 62129722695761) (lf 62129722695761)) (lf 3457359))) (node (node (node (lf 2751668233) (lf 10939531288) (lf 2751668233) (lf 2751668233)) (node (lf 1089971177395601554) (lf 119859250413626) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002018649834406036) (lf 118760409915460) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410315284696) (lf 134153572876356) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 954848892909928580) (lf 131952334995552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 981901273442500692) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695248) (lf 122610311299164) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056383) (lf 990910679236706384) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 13825064984) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 990873288258060308) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 118756383457288) (lf 16040960235) (lf 16040960235)) (lf 3424553)) (node (node (lf 31338833158153) (lf 119858042454056) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297862) (lf 13154902084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 129749620686884) (lf 7852679219) (lf 7852679219)) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 1106053) (lf 1106053)) (node (lf 129204361732267) (lf 9298140890235679752232) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222141603906) (lf 860288695843356722) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681444) (lf 8707854085975643488294) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1286277) (lf 11543085091) (lf 1286277) (lf 1286277)) (node (lf 135801968418983) (lf 119860995244116) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354006221012) (lf 1062958376529264710) (lf 136354006221012) (lf 136354006221012)) (node (lf 2072701) (lf 14765719644) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345582600) (lf 13825064976) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106115557073053) (lf 666607518017028104) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990819) (lf 6936723444023752441864) (lf 1990819) (lf 1990819)) (lf 17249050817)) (node (node (lf 6509830169) (lf 7895963154052764991516) (lf 6509830169) (lf 6509830169)) (node (lf 1477237857751449608) (lf 122608834625572) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 139104396091621) (lf 8117450179329202356244) (lf 139104396091621) (lf 139104396091621)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 15906218155) (lf 963864884700430380) (lf 15906218155) (lf 15906218155)) (node (lf 1744981) (lf 1062972119552196658) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 11946229810) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1224996691971784712) (lf 16107462768) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279021593) (lf 136355548954736) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605909) (lf 945870283775557712) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719037) (lf 7674728343549600366652) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 116554675683344) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 1004417075240370184) (lf 1564855) (lf 1564855)) (node (lf 134156258156740) (lf 14496628744) (lf 134156258156740) (lf 134156258156740)) (lf 3490065)) (node (node (lf 10773348923200854310916) (lf 138548935098396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906463941) (lf 882796792805621798) (lf 15906463941) (lf 15906463941)) (node (lf 16175194343) (lf 118758396182564) (lf 16175194343) (lf 16175194343)) (lf 3162439))) (node (node (node (lf 13355786375) (lf 548880) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 963865984212058158) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319301) (lf 103361073111100) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926621122665) (lf 14497054780) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013756563) (lf 954868679756505152) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949019) (lf 1135012667535917120) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832803997) (lf 1062964973599031378) (lf 14832803997) (lf 14832803997)) (node (lf 1007727) (lf 9002956971651933814852) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730837) (lf 819747494782369816) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 1004400583371014164) (lf 581699) (lf 581699)) (node (lf 7047274537) (lf 7674728314962298044424) (lf 7047274537) (lf 7047274537)) (lf 3440927)) (node (node (lf 6715398561535624495238) (lf 7084324435803647606824) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465414) (lf 118758665084970) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577380161132323209296) (lf 16375513124) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3227987))) (node (node (node (lf 92368171745412) (lf 819744752848519196) (lf 92368171745412) (lf 92368171745412)) (node (lf 31339772796967) (lf 138550948364346) (lf 31339772796967) (lf 31339772796967)) (node (lf 12617996332616565440534) (lf 122608700686404) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153058410315055288) (lf 13288407110) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 116558702747780) (lf 94560952975376) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738222026781) (lf 1135023662652194900) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450596896) (lf 134155384815720) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1958111) (lf 1098997070428012626) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 786456) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 1062954525352886292) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 9932406804) (lf 16040943787) (lf 16040943787)) (lf 3359023)) (node (node (lf 10920940888539839889416) (lf 138549740404776) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8781650092016033906830) (lf 13288333382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 101166210285606) (lf 7718199347) (lf 7718199347)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 95669054717996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020456222074355730) (lf 1004411580500721714) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250566740) (lf 107763548586026) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1171471) (lf 837764099630121004) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 138552693194836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 1004417079669555274) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 14764802140) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644179) (lf 786448) (lf 3959644179) (lf 3959644179)) (node (lf 864795044787617948) (lf 1004393985495842824) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7852597349) (lf 8707610875103090622472) (lf 7852597349) (lf 7852597349)) (lf 1157563659344281792)) (node (node (lf 12953329821) (lf 94568469331996) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 122609640030244) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091565) (lf 972892978165727252) (lf 139104396091565) (lf 139104396091565)) (lf 3375425))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 25841409253391) (lf 105564793733166) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 891813887665029176) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 108863999754296) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389081661512728584) (lf 837769597188259894) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 136901614297257) (lf 7822257256844736544822) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555767837) (lf 122610043715664) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 891816087292264508) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10478164982626875818004) (lf 1135026961187029008) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11806492703664705601592) (lf 990866691188293640) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 134149546344456) (lf 7047274567) (lf 7047274567)) (lf 3293461)) (node (node (lf 56628540153895) (lf 927827291588378652) (lf 56628540153895) (lf 56628540153895)) (node (lf 1941707) (lf 122610043371558) (lf 1941707) (lf 1941707)) (node (lf 16040943791) (lf 11408850980) (lf 16040943791) (lf 16040943791)) (lf 3162443))) (node (node (node (lf 13355901063) (lf 113260637044752) (lf 13355901063) (lf 13355901063)) (node (lf 63225878470707) (lf 12214599734) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510599237781) (lf 909834889686761540) (lf 121510599237781) (lf 121510599237781)) (node (lf 13872528070710259417144) (lf 134153036005436) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1220629) (lf 113260637192270) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 8043744299713359953998) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1099000918718709842) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 990899677141106756) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 92365419511832) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 891794096455729172) (lf 1630403) (lf 1630403)) (node (lf 7584161833) (lf 7674737322161552801800) (lf 7584161833) (lf 7584161833)) (lf 3195173)) (node (node (lf 8486322024707295297670) (lf 8855211866882985787432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300559) (lf 1062954526829281322) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731837136) (lf 101162049536036) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3424597))) (node (node (node (lf 2885804043) (lf 89620667432988) (lf 2885804043) (lf 2885804043)) (node (lf 65424767508503) (lf 119859653066816) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 1099000917779185732) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615675) (lf 13556842570) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 864776894657298448) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 1080983764853325914) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 747672307484622856) (lf 942187) (lf 942187)) (lf 8658067577)) (node (node (lf 1237135) (lf 864791188308672536) (lf 1237135) (lf 1237135)) (node (lf 1035945575395639430) (lf 1099000914557960212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 107762072190996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522863)) (node (node (lf 11342758024) (lf 7822284270745919422504) (lf 11342758024) (lf 11342758024)) (node (lf 5436465169) (lf 14966980688) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 120957419880486) (lf 16443662515) (lf 16443662515)) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (node (lf 8633913991695749628042) (lf 116559775957036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361361107) (lf 118760075051058) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028069) (lf 129753781469226) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301723143) (lf 1135001675037114412) (lf 5301723143) (lf 5301723143)) (node (lf 35737953558553) (lf 138552827412566) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 122610043666506) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 16375513192) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 102261024309264) (lf 12550643867) (lf 12550643867)) (node (lf 1135011022429847708) (lf 1004403881100640264) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315693637) (lf 972870987127537672) (lf 7315693637) (lf 7315693637)) (lf 3285391)) (node (node (lf 352291) (lf 105563585773596) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 12818645028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9298240007368016167084) (lf 1062968269248233492) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506497))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 11142328850567594852366) (lf 136351119769646) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 118760075100216) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 14497022008) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 1080963977066709046) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 8043708259921224646714) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839366271999406669852) (lf 1062963874087403600) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345000124) (lf 7674737355146901635140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186389) (lf 756690501989793816) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 1099000913752653832) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 972878683709046792) (lf 16040911015) (lf 16040911015)) (lf 3473689)) (node (node (lf 88859811120682653817520134) (lf 981870487116922908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1810641) (lf 12819185706) (lf 1810641) (lf 1810641)) (node (lf 8855513644349823500462) (lf 12616957988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293515))) (node (node (node (lf 13745036271621) (lf 89620666875928) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816619585683) (lf 105565599039546) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206597) (lf 1004417079266902084) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303956283609) (lf 14497120324) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10182981046451145187332) (lf 117658683703382) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 138001260044443) (lf 1080977167783559246) (lf 138001260044443) (lf 138001260044443)) (node (lf 778319) (lf 129756869156972) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 990910678565617734) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 11677319192) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 1004417076045676564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 972891877848776712) (lf 8255283307) (lf 8255283307)) (lf 3326245)) (node (node (lf 57727112241189) (lf 105564391079976) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 12819300408) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541456) (lf 107759119400996) (lf 140753663541456) (lf 140753663541456)) (lf 3440987))) (node (node (node (lf 1400971) (lf 11275624488) (lf 1400971) (lf 1400971)) (node (lf 93696104730989123407757334) (lf 138551351017536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 936857580520210502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 13959495760) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 954855485616750608) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 9298276025712291807322) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 846751500763168776) (lf 1990885) (lf 1990885)) (lf 8658034801)) (node (node (lf 1826959) (lf 119853210615832) (lf 1826959) (lf 1826959)) (node (lf 4765294601) (lf 101159298072612) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930605) (lf 14496727060) (lf 68727060930605) (lf 68727060930605)) (lf 3359031)) (node (node (lf 1400875) (lf 927833888658145320) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 14967079004) (lf 7584096337) (lf 7584096337)) (node (lf 16846315699) (lf 7453331373773036159014) (lf 16846315699) (lf 16846315699)) (lf 3162467))))) (node (node (node (node (node (lf 155659) (lf 3211625) (lf 155659) (lf 155659)) (node (lf 90068884532266470469812234) (lf 963862685677174824) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16107839694) (lf 16376127604) (lf 16107839694) (lf 16107839694)) (node (lf 68727597867093) (lf 8707773021182350671910) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286283) (lf 981877088682983464) (lf 1286283) (lf 1286283)) (node (lf 101717107859607) (lf 136353267253326) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006221012) (lf 990900776048754758) (lf 136354006221012) (lf 136354006221012)) (node (lf 16846250171) (lf 14093713490) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330320810210796666888) (lf 12214255632) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399599773) (lf 122608834625599) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990891) (lf 6272640657369000624136) (lf 1990891) (lf 1990891)) (lf 8657838145)) (node (node (lf 6509830173) (lf 138546787385368) (lf 6509830173) (lf 6509830173)) (node (lf 5436383241) (lf 122608700391460) (lf 5436383241) (lf 5436383241)) (node (lf 16175177963) (lf 972875385979420692) (lf 16175177963) (lf 16175177963)) (lf 3391803))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 136350985551916) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929188018558074372242) (lf 97863514972210) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982863588) (lf 107764085456946) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706439) (lf 786467) (lf 13892706439) (lf 13892706439)) (node (lf 35737953443865) (lf 16107044960) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817045) (lf 1062960569982378058) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067049149) (lf 936849884542795832) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111115) (lf 1080977167783411728) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 1004411577682149384) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 108860778528776) (lf 16443613413) (lf 16443613413)) (lf 3408145)) (node (node (lf 10773348923201055662114) (lf 10469769244) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14027415749) (lf 12819152934) (lf 14027415749) (lf 14027415749)) (node (lf 7584210991) (lf 11140382756) (lf 7584210991) (lf 7584210991)) (lf 3260741))) (node (node (node (lf 9597689991) (lf 92369915805712) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 9150449847353957941294) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530437) (lf 882808887433527356) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 107764756545596) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 981886984287633466) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 927847082797678656) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 990907373118521426) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 936856481612562500) (lf 1056879) (lf 1056879))) (node (node (lf 14832378013) (lf 1134992876326060056) (lf 14832378013) (lf 14832378013)) (node (lf 1153027620231151776) (lf 1004396185324437524) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642343) (lf 972880882732335112) (lf 66528037642343) (lf 66528037642343)) (lf 3490077)) (node (node (lf 127004935774343) (lf 1134992876326617116) (lf 127004935774343) (lf 127004935774343)) (node (lf 1941725) (lf 909832139498405930) (lf 1941725) (lf 1941725)) (node (lf 111225898279995991999184976) (lf 14764703780) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3490127))) (node (node (node (lf 92368171745412) (lf 756694358065217564) (lf 92368171745412) (lf 92368171745412)) (node (lf 1089973376418857106) (lf 12483035194) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002017000365523092) (lf 122610043617348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284664) (lf 114362497499206) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116558702747794) (lf 138549404860512) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227823600260169882) (lf 8855419056655101018196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600452128) (lf 1062970465587028060) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2023663) (lf 118761215295568) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 14227767320) (lf 1319055) (lf 1319055)) (node (lf 5839118407) (lf 1004423673115541524) (lf 5839118407) (lf 5839118407)) (node (lf 16846266603) (lf 1062968268442927112) (lf 16846266603) (lf 16846266603)) (lf 3162411)) (node (node (lf 57728185999397) (lf 11275075624) (lf 57728185999397) (lf 57728185999397)) (node (lf 8191291231262545068174) (lf 13154115652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986896979) (lf 6936741474914936373286) (lf 7986896979) (lf 7986896979)) (lf 3244381)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 102815948431499) (lf 1080956277062631464) (lf 102815948431499) (lf 102815948431499)) (node (lf 102157552558725185994768402) (lf 882810542271004722) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250681428) (lf 1062940778773151782) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1417349) (lf 11544059948) (lf 1417349) (lf 1417349)) (node (lf 7010591510958326464662) (lf 14227865684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644776150) (lf 1062958370959122502) (lf 16644776150) (lf 16644776150)) (node (lf 68727732084845) (lf 1769576) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 14227767312) (lf 1269787) (lf 1269787)) (node (lf 139101174472877) (lf 1004384089891045384) (lf 139101174472877) (lf 139101174472877)) (node (lf 8929278100447367282850) (lf 972868788104249352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249018097)) (node (node (lf 4362346513) (lf 8043537106642709839900) (lf 4362346513) (lf 4362346513)) (node (lf 1477237857751433224) (lf 114362027737124) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16175177957) (lf 9002893894868871446548) (lf 16175177957) (lf 16175177957)) (lf 3178813))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 15906349229) (lf 1135001672419639340) (lf 15906349229) (lf 15906349229)) (node (lf 51132995625029) (lf 1098983324385181746) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982748884) (lf 134152364916786) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10035389081661512728584) (lf 16644333688) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11511308765289750265880) (lf 138554572243056) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 51133398294557) (lf 945870277333106768) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653501) (lf 972885284268572732) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129237069845) (lf 1135023662652096528) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564847) (lf 945830694914506760) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 120955406614536) (lf 1892455) (lf 1892455)) (lf 3522833)) (node (node (lf 1368103) (lf 837755299040804892) (lf 1368103) (lf 1368103)) (node (lf 1663173) (lf 1004410480183771174) (lf 1663173) (lf 1663173)) (node (lf 16175194319) (lf 990883183660941348) (lf 16175194319) (lf 16175194319)) (lf 3211591))) (node (node (node (lf 11208351879) (lf 100066497314832) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 102266795671606) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319253) (lf 1062952873400983612) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077753) (lf 120958896275516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 981890282822516800) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 9150666030031676768320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 1062964968028889170) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007711) (lf 990910678431400004) (lf 1007711) (lf 1007711))) (node (node (lf 14832607389) (lf 864783491727163416) (lf 14832607389) (lf 14832607389)) (node (lf 614467) (lf 882810540257738772) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 972885280778911752) (lf 66528037642341) (lf 66528037642341)) (lf 3490079)) (node (node (lf 8486322024707362447522) (lf 7600833269868454576168) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929465358) (lf 990896932791222314) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132188991568) (lf 882806686598234148) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3277139))) (node (node (node (lf 11275411590) (lf 837759151358033948) (lf 11275411590) (lf 11275411590)) (node (lf 65424767508531) (lf 113262583201856) (lf 65424767508531) (lf 65424767508531)) (node (lf 12618104422856248672278) (lf 1062957277017636932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410180837560) (lf 129755660517446) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1237015) (lf 196624) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 981902372954128470) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 1099008064269221996) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 9003002015344788996178) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 16107044888) (lf 1269903) (lf 1269903)) (node (lf 1035945575865442498) (lf 1062930883168428052) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250187) (lf 97866467393556) (lf 16846250187) (lf 16846250187)) (lf 3408175)) (node (node (lf 101716168335497) (lf 7084369471799921393704) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712209) (lf 14966898758) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 103365233573926) (lf 16577896691) (lf 16577896691)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 8633913991695816810658) (lf 100067101294636) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410953392339) (lf 936853737799548978) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028083) (lf 114360618450986) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 864785697394393132) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 14362083414) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 945866978798223434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 129757136912476) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 16107044880) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730668) (lf 12818907144) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047258181) (lf 93467615510536) (lf 7047258181) (lf 7047258181)) (lf 3162371)) (node (node (lf 12886220956) (lf 95667980976156) (lf 12886220956) (lf 12886220956)) (node (lf 12175256455500754599946) (lf 14496292900) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177901) (lf 8117513229723985657876) (lf 16175177901) (lf 16175177901)) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 116559910174766) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 1004411580903374904) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 111063023042616) (lf 7986667575) (lf 7986667575))) (node (node (lf 1225023081257508872) (lf 864791194952532022) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 136902151184553) (lf 9150449851752004452406) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725987057693) (lf 990906280049344592) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 972891881338437692) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280084) (lf 131948912312336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 74773770788872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 972875385174114312) (lf 7047274535) (lf 7047274535)) (lf 3326229)) (node (node (lf 30239724199943) (lf 8043735265026314502172) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832771269) (lf 91266445205542) (lf 14832771269) (lf 14832771269)) (node (lf 16040911055) (lf 93465468026916) (lf 16040911055) (lf 16040911055)) (lf 3195211))) (node (node (node (lf 13356032135) (lf 10939531280) (lf 13356032135) (lf 13356032135)) (node (lf 63225878437907) (lf 131953610063926) (lf 63225878437907) (lf 63225878437907)) (node (lf 134704738771141) (lf 909834883244310596) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554777) (lf 108864805060676) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46731190542357) (lf 1080977171206242382) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393267) (lf 963883576398102606) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 120960775348316) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 9003002007648207601732) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 1116985074618007576) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 1004411578487455764) (lf 1663171) (lf 1663171)) (node (lf 8121032745) (lf 972886380290555912) (lf 8121032745) (lf 8121032745)) (lf 3227941)) (node (node (lf 1384489) (lf 95668786282536) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 1062942977796333610) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663541484) (lf 1062950674377408548) (lf 140753663541484) (lf 140753663541484)) (lf 3359063))) (node (node (node (lf 5033517067) (lf 1134996726765027356) (lf 5033517067) (lf 5033517067)) (node (lf 65424633258023) (lf 12885688384) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 909835989198389318) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255332411) (lf 115462680232016) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 85768349646864) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 1117012562409160794) (lf 35738221912093) (lf 35738221912093)) (node (lf 106994141370981130044981282) (lf 765686706262540296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8658067569)) (node (node (lf 1564823) (lf 1116992771199516696) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 91265840758820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 108861583835156) (lf 1941613) (lf 1941613)) (lf 3162419)) (node (node (lf 101166412513416) (lf 8855301938875533361192) (lf 101166412513416) (lf 101166412513416)) (node (lf 62128917192783) (lf 14094426194) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 11140923430) (lf 16577880275) (lf 16577880275)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 120410819158163) (lf 118759201955890) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028053) (lf 8117414162626811232298) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5301985295) (lf 11678277678) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 14630518874) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 990902975072010314) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 134156257230956) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698127515) (lf 927847081589604368) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898615964) (lf 882780300131205128) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7315693605) (lf 765686710423339016) (lf 7315693605) (lf 7315693605)) (lf 3293443)) (node (node (lf 417827) (lf 113260167282716) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 6980100132) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 1098997066267262996) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 138550143057966) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 122610043519032) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 120958627840056) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 864793393975787578) (lf 5570453523) (lf 5570453523)) (node (lf 136351858475176) (lf 963872581281824826) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832853205) (lf 1098992671106433104) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513899808129212) (lf 972886384317087812) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12684861595) (lf 10469212184) (lf 12684861595) (lf 12684861595)) (node (lf 141300197728441) (lf 81370236092436) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 828737105206640648) (lf 16577781959) (lf 16577781959)) (lf 3490073)) (node (node (lf 100617059377319) (lf 9150566931048665137180) (lf 100617059377319) (lf 100617059377319)) (node (lf 1941713) (lf 860285396771553322) (lf 1941713) (lf 1941713)) (node (lf 1974385) (lf 13153894436) (lf 1974385) (lf 1974385)) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 286744) (lf 22541666230281) (lf 22541666230281)) (node (lf 133602945163411) (lf 113262180548666) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470204565) (lf 945863686705791044) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283577) (lf 120959433146436) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 117108525670547) (lf 117660831187030) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010609527555859234970) (lf 1135020364117311566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 129756868477023) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 118760544206918) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 12214255640) (lf 188431) (lf 188431)) (node (lf 15369674949) (lf 1004418175557320724) (lf 15369674949) (lf 15369674949)) (node (lf 7315742795) (lf 936823496263729160) (lf 7315742795) (lf 7315742795)) (lf 3162407)) (node (node (lf 31338833174537) (lf 113260972589096) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813078204559) (lf 14966784056) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663525072) (lf 1062957271447273508) (lf 140753663525072) (lf 140753663525072)) (lf 3473755))) (node (node (node (lf 1663115) (lf 11274838056) (lf 1663115) (lf 1663115)) (node (lf 93696104730988573316399126) (lf 116562057658446) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 1004417079401119814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 129756331606096) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 1134999473395925008) (lf 14429905047) (lf 14429905047)) (node (lf 11658900734477227884572) (lf 1117024657037197408) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1876131) (lf 118756382900232) (lf 1876131) (lf 1876131)) (lf 8658034785)) (node (node (lf 8191210140627507527822) (lf 1117012562409111576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047094343) (lf 122607894986788) (lf 7047094343) (lf 7047094343)) (node (lf 13429788193594314408036) (lf 120956211920916) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424567)) (node (node (lf 32438747504683) (lf 8855364989270316662824) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223377) (lf 1564776) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 8117414160427787976742) (lf 16309182643) (lf 16309182643)) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p25427 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25ee0d1897a9f630cac7d84fbd86b23ef27c4c1911f113d9e3838f669f3f158c7cf4f838bfe3e0a79bc34b1e6d3cd60d28f349ec70c8c7b14f6f89be3dba78fc32f1e3d3c1e2648f0684970cbc1254251865e09421f6c4e307d908560d182148433068c10c42178346085a24dc4df09350e961ab83a48c5f069431743e789c60f9a1f2c4e307c90fae27183ea85230cb41484295865a0a5214bc32d052d108e1ac842285cf0cac17342e186560b8216fc32b05bd074e0d081d2839f06840e741d58342075210dc1a3043509860d2826084cb0694132442b86b210aa212c359084907360d081cc86eb0d541ba448389c2120a240c4e1090111fe270847e851f0cb41474293865a0a4a105c0a1041509a60d2826884c706941314267834a099a10ec1a304390dde1aa837686e70d541b9436f86aa0dba1b8c35506e110a61ac842888f7138423d447d89c211f21a1c32906850d16194834486830ca41a04f018b5e3c02251c4df0945127e26f849e893b137c24e44a189be12827e4c3551f913ede1ac8fb69f53068c7d44f91832a3e42797c4e11e5d3d7e0d28f5e9e770cb479d47318176096439880da9fbb044409c4fdb82123f663f9873b90561cea7ebc249014a019a7eac5030c4d1d9641587648eff20ac3bf4fd3809e05fa7e8c5b10bad3f3e0ca83469f9b1cd44114fcb8b0a163428742478de2091c0bf4fc980ae150c1bb4fc7814a02840124fc589ae1c1c2744d9585da3f126c5cd95087210d46c54d959b2a1104764442786b2109a7e2c4b513e53f0e08881369d9710e47654fc1830e1fec09b87498f421d224f9c19313e53efe08b86790816125a777c68105c104d67b9813489db135c276436380720d8a76bc5ad0b56143a4f7c7f3105320ac414497589ae061c25a84e8929f25d44f7894f053e25324f7c2ab054a27ba4bac2ad05460aa44ba4ab79b423b5c21b8eee92ef1b5c36f86b8884f17fc213495792ee255a213c0d1084d27ce26b870709d23dac77f497b86ae15cc28742e386560b8a4bbc977054e0a744f9497793f20a8455b495792ee255c14d897a9f7b031c2144fb99f6a3ee27ddc01900cd122e270848a9f73012c0e94fb789be13842114fb58a8214f43784259833e09627d9c359018e109a7d8c68105c535866b184331ac13ebe38683449e330d64213476d9e321db27d6c097047d0b9619582e49f570cac34082e49f5315cc042821a849f0cbc1274fa7865206541a04fa584963b7e2dc85b50a1d3afe76f8ed107063afa76fc38906fa3b7a7d1cfa31f4a29441558a589f4b0a741528a7a9f4725c44af829f12c53e8637b869a87330d3c2b183991f3f067403b82069f3b14741ae47a98fda1ea239ac7ed0e693e6e22986288e6f1e4c39b4f038a863c0a7ccc70d0d7d3e5e20181911f2b025c395c7f510321cac0594f938b4e0c9c04b823c9f230c447c7c70d068d0ce637c832103260be419c4f8d8b4e15f42e54f8b8df60cda7c4c4d70e06100c2754f578a3600ac7ab4f178a363c5a7c3c7670ea51cc63bb87309f0b3de438486f08eef20c43bb4f8381a210aa13dc32504f53d9e1908f6684bf0094784825f05253e062708f0b004a04640bf4f7f90761db27bec4d709d604d47bdc7f10e8720d43a14f798cfa19ec2874f779b8237c40ed8d2a83a306840e84f0383423c0a1a4c3290e220acc1a44f7586520d227b9c15b01653dc62d385cc87d3138c05483e89edf1a0c20e849e9edb135c0c98f6709d63dae3ce87f78ff21fda7b4c30f0d753d9e0c9833a9ecb00ec06180249ec719e408b82ce9ec3137c19586890de13d7e2ff80d104c93d3627b8f4d0b053d7622080bb01b53d6e28c81aa9eb316c42ed4f578332089c0d6466f80760524071466b8cde1b5c3354f558e161ae27a9c80b0ead3d4633f86b89e9f1f5c41d87389e9b202441887fc9e971a4c21f86129e9317147a3c55f0b013d16049813b028205fa7a1c7a51017209c4054f41828a024a79fc04d1e7b00dc034471d8e3a20843094f3b8c9203fc14947b58f6a20c43d14f39802e003c0344f378a4200c4220835c9e6b17f434482669e6710e405e80da9e63148c0d64f2f8c9203fc23f4f2d830e0584274874b10761fba795c0db1e531d64399c8110e6520b632a873f0ff220b2793c45b01cd3c962028f238b5e176a790c16702ca093c37382949e3f16c412740ed8cfe127a073c0ed0022039a038c07d012501be038800d00dd177e06180e28bb3176436c85de9e3b157c2c14005800a000c78e40c3818603040bf43e98b760fa2126c32f04991b0e27185bb07d91b0636086d50d853c762f282589e37138c1f44f199076204a3d6c8310f691c6638c87ac8ecf20c43b34f178d2a160a403c093003e038a3e7c71d0f9d1c6e38d88068ef31c743bc47af8e361eba3b4c7b9104e1f321ccc3990e421da23dec7b510622022124c32f04911c8639087bc8ebf20c43af4f1586a60d8a789c0c7089603aa788c0b71e1f1fd4786c8190e553c2e07c80fd00493c2607d80f700490d1e19483469e0f19fc08f849e9e0b025c05a4f0380ae074a780c4df080a0e7c1f44eff86420ce2317c0c504c9082e36e86d904160932314c62f09fa18a26abc37b0712355a77ec281057906a60cc81a89df71b7436d8ef9809e014c0bf4ef7807603aa6dac225044e36d277ac193066d) (q (ReplayFast.packedGroup 6 0x29ec5138193206e40543ce89190e5a40d23a2c815079a164c3858aa9116222bc3a284a5096a12ac5498aa30cfe40a480890399dae175a3a2caa9030e20541e6859320661c2c7ae89eb05d2401453d830f060a289c5358111206e24643a29034a06f39fc7ac85db044616ac10b8e16a0670f3440a900b8e16402c5545029894a12d435c861b152520568198aa9205229ec0c983cd13d60ba480a879d0e5a246440a9035880a2a1c0318f5a8933045c24c5029956240a48198fdd13d606541948aa9029e246473d84a91546047c4b88bf500be3f946954fdda0662ac44d58fdd123140ce554902f87fe2462814caa915621be41e689eb07de24640c88405150e018c04c9017816a3fde78687f509d93f7655481910df20ba425b84eb0fe21fd43a18f0d107f3dcc09c481594f63fdc4f543cd93d60ba4556883f0de62aa41e6901714f50f367ee8aa9107e1b543798aad13d60ba4386830d06062ac45138a6b0afa19d481785550b92206c40a87c710421a7425284b309522a4c551811f093e128420b8391073e2a6c54383670b4a0f32807c11f09413f76554883f0de62ab417489ab030e3f7453d901d0f3a1fdc8144fdd955226ac0c3883f0de62ab43868ab1096e0ff42758fdd201d40c603180b4a057044c258901b8ce61262807c2e9203520fe4f582e9155a20fc807831114f61c14554901783263bfc3ce872d202e2462807caad05d226ac8078a7b030a1c1480e879d0fee2aa4814c3fd09d9404e1cf84a0a01f26ac4f58aad107e0ba41828a6b02222aa43818187204e24647fd84a509562a8c33f855500c602dc80990289ff7061c8074ff792e20b0c1538e38907f2ac47fb902a902719d441f85a703fe204c7bf87851ff6081a817c403123140b60c48970a0572ab455886f705d226ac8138aa9096e061c2759005203629ec7eec57d1fba289a814ca870e5a169440d85cca04f2ab41fe8aa8a04b0e7c811c1290d121282810c0d7026d173e16881fd049917262e786c70b91407e0c384eaa03b061480c501b8fe21fd441088170d3a1b342e550198e0a3bfa80bc40300c602da3b5c72d0f3908a677f82290ed61e6a80ac7071dfd404e381839f094205bc27687f30fea1ecc40b838d0b9a0d942cf83eca023166431186b8a01f3e24806cf7b027140261fc84032011402e1fe83f120132ab454390078b263c92802c7071dfe3dac27550038cfe12827d2cfa5016540063cf881c9fff3fcc2764ff795521be44f582e912e201940c6891907fe13b43f987f50ff61cec786879f1fee29ec05a815f032a3dd414c810a9ffb1cfc3ce4ffb82b60b427fccf8d00d53fde15387a09feb102c24b4ff38fee206a7f8cf7d01693d764f5897100de3d727f7c5bb04993fb62d4823e9fbb1fc43a182e906023f7453547458e8a04e27f5c0b51efa17327f4c0b70e8b3c343a24fe78f9e1e9a7f2cf8d006a019a7f1c69d1fc320843f84fbf9f123ee678780b49f5b078c6e44fa581322a1a7cec1951ee93e36023804902fd1c7e38f874e9e23100c7888f88900b05844024f8b8166172c7bec72f10393db600b80669ebb246402f8cf89eb7026405a4f4b9b7e14846e64f458df212dc7ef4f418b62092a798c78d0ff53cb606885ff04cd3c86006801901d5091e19782469deb00ec7a2425f865a097a4abc4d71e59253e1978fa4908706847dc4841830e3df2274c6ff09d120fe37b8f8c907b146c7a5483b86423db241ac4d91f7d0e6603b839890670c9c7d64831929e255a415c3211f15209e1a58f9c82d305a47904819805e3cc23fcc1991eb51fb601a8f40867700c47ae423d86420cea103c327047906760ce8206873b0d3c1ce47e1831e3c12275c4d709d509f6192827c837b066c0de41bb833606ea11fc327047d08e6193823884ff0c9413f423b864e08ea0d5c1990355069e0cc81a6835b06640d6425b833e096a3d0c3211de90cde1908336866b0c8419a433386420cca1aec34b06b910461a8841086d30d341b4440d86a2103220ac3510829103e1a8840e8933136424c43cf89ba0f3a3a6c7a10e991e7e3d0879e8f1b1e843c647818f421e023bac7a10ee91d063d087408e5f1e8439741618ff205823a3c7f90e8d1f1e3fc87c68f271fe43f0472d8ff21cb239fc7f90e7d002e3c9800a8ebb1e4c3ae477b8f261dea38fc7ed0e3d1fae3f687ea8fa31fb43e848179032205a3e2c8190f891dc640c87708ed720643b547d590561f523ecc82b0fb11ece41587b2904320d44194787906a1e1a400c83b10011c8e41d87228fb720ec3ed47d790761f5a3e0c83b0f811e1641d87848efb20ec3be4811902220823f4c8110fd11e4640887908f0720443c147e7904e1f9a3dcc8270f711ff641887fc8e2f20c438b47c990621f22369c83f0da520e642186d2900b21043694803907a1b4a400c8390da513de40084f68fff1ffc27b47fd8ffa13da3a8c80509ed1d3e40184f682c31d3c0b0474d8ea205823a5c74d02c11c8e3a5816080171c8c005471f8e3e002a38bc71700150b3e19182ce85a30c8c168449789b2125a237c4db08dd11b626d846c88e3136c23843cd89ba0f321e8c4dd07a10e5e1a7839687370d3c1cd4395869e0e52209c35108253f7e26b84e889cb135c27244e789ae139a7e2c1931f893bbe1958eee86c70d4c1b140ed89be03b27d7c3291f5d) (ReplayFast.packedGroup 6 0x205640a8138a0271d1c3c550058f0e1dba7fcc8150d353fbe01d80929fbb0c8c3c28723059e03bc12982929f4b05bc2504f59837e092c12486e71eb13e2e0df824f1eb305d414a4ab18a86015c1ba4115822a0b3a52cc30114b12ab60548fee955302a4203491980b606bc0fc410182022462551c0371f1a0092549c0371ff12a1e39d8799047925d633f9012821b061c06b810d12e9040608083ff155129ee22f8f1494d7064c8024a3d818a03a2513c4fb0a0e18aa4d5c7d90fe51bce7d483c88b2b017c05a43cd9dfe04e43a3879c824b026405941018de60f340808a7b024a289c72582f705f20bac4d58ab114d604747d5807d0b2a086482985b112e31c2c2ee48378b4a02647c545958ad20e4e73f82271b81049604889ab043e040453d8919205a1bcc1e68e4b05f60bb45588a6b0b2a28f41048e171f5605bc0948125049a2a8c2cf85b10b6a16ec55683a5150e1c14738809907263e7c0598f8b0ece1cb4404881b0b06144c2e64595923226ac0808a7b205a27ac78687f515520f343798e4b05da29ac17d8ab10e0e13ac25284b5095604c45498aa31af2166c09480ed089e1b02080c9190de60f345548101032a3e4483c834715622ab436a8091144e41cc2be8e4b147a39fc1798a6b023a0b94109859d0a4e3a0434b8fa4820324641e689ab02022ab4389834702c616544d58a270de60f3472582fd05e22ac453585931f563d642ed807d0b5608622cacaad205a2aa438989710b2a1fd47868061016d165682a8ab10b2a4192080c9ab079a2aa448c86f30e063f745138e4b05fa0bc45588a6b0e1a25c41a3834302c60a647d58071006a00ec6958d79020204c441b8e7a94b32964104834702c6059c8304fdd9356417451e8aa91f4a12dc558859b1fb93e9681686f31f1239ec3fa83b31e1a0fa47d2505d95521c0c8168097016641ac78685770fea3e2482a8ab11fbb1c347ee411b8222417208cc1190236009282ec2f520b9420e078810aa1031b442384f7d8aaa018c2e48f7d016d3fae2aa80631fd541fe08e8faaa0f7046406f8150821b3f6408650738e0606447ca84eca0e31b5c36f86be8de724643798aa920a641fc51383cd20f229ec383902d20e641c41758ab114d61a0438583cd20f6164c35f507f81221bca83ec1ff1c2541c63839070a0f71294268900505f22ac2320c6410de10f3e2d483ce8bf317e43785079832a41de3898346a0eb16a41035073a05a4122829caa9155a1c0c48c902d20a541c68218338a0df1b64127506d809a01a2835c0970b4e3e2a834c2fb0df63bfa833cf9303fa08c281ad0551ebb0bd481a49eb812e02ca379caa913561bcc48c81831eba27ac78687f520aa2ac4385859320cb3f742735055896e1be427549eb880a2a1c04c903113d53d765548aad123226ac381905494b3082436a86d905ca05bc7ae48af8fea205c78687ef1efe025c2d38f711066078c05a46f3955224643798a7b0e0e060c52c8ab1115e10143858593150e02647ee90638e5613aa7eec3cd094a12ac35f867f154522be554891903060f3455688af05ee0bb45138a6b1fba28f404b8f971f1212ac0598aa30e4a04a47bf8fab03fa3e4a7eec6810b3608247d5816f077a3d7436c86be915f24645568aa90e0e060c4574a5983060bec25b90048e7b082411846f383060f344b886f315621c341a18299056229640788fdd155a101454380610132042c39e8f0d015d3f7652c80f10e06416a379c6f312e2059c0b18183079a12dc37c84eb0fe61cec8318aad0e260d0c030829905623f740855063879a0ef483282fd05ea289c5358f9720c628f2832c4b7079a393a831c20920c33d7437082e49ff712dc0888ffaa0bf044482ec67505a11bce1e6834706821bcc82f50578ad2085a825c52b1e290f361e68aa8a05f1bec40943cda05e0f3254dc7130bb9204e77f869d10421e5a1e6c91915520f3453d87070322412a1e6c81315360f341888713032a3dd45588299056225c437c905c9007200c7f1c7d908e1173e04a815b0b9d204e5568aa90e060ff454d8813062229ec0c982e9115d22c67ff85ca90272ac45568aa90e060ba448c8191102629ec457d0432031204e3818a9b079a0ba445888af061a0c0c0ca8a2714d615f433a8813147a3f8c25284b309522a4c551811f011a415c7ba905f92e20a64158905d94b203c482dc19100c241662768fd90215415e36a86d90942127c7d4841f1f8e09327f1c7031fc63e22804c249049e16d410d4837830e129426584eb15261fcc06b883695372a6c5544fdd81e2296254dc9191fba415c556870b201224647ee9057155a1c2c2c98f25150e02647ee84d71356060c1e682e901661c9478687850fea1e6c80a8a7b060a29ac4b8832302221c8c07780f301e22a6c52c84ed0c920ac414986c504a60b3a82bc9ab0e06100c82ac18320a725c4828c0611fee02da827c09703fe02cc7c9904d9efe1c92825c2e92093410c80a5047866e3ff408550459e120a52821c79d0fee13b2820c40309d940fe34484a2a07b0ba481dc4eb0fe21fd43a18f0d0272056c81bc061015d16462c8850ea06b044425b9033830e4032814c4032009404677f876b01653d76104824c906f1cec08448158e9220da3a2c1170cf20b421e6c3cd102a1c2c7ae8aa913d60ba481985930e8a26ac188830b0626))) (q (q (ReplayFast.packedGroup 6 0x44b25e0ccef188a333466e8bd50be619845e08b8296e7157c5b94bc7978e45645c18cab193230e427d85070cc218aa5e3cbcf07662f1a5e0c4fb0c552dce2c1868d16e62f645e08bcb191b19843144b738b061a345c184fb0a0e18b46034b458a4a00cc5a2913b101e2e0c10f8b6d0ab613ec28381ad0eae202c78b858322662dca63dc22116920b1c1958a1912c2035c048899a98ef1c04329823d0f3e20ba637c8111019317e01a906c8ef7096c3bd875098ab15dc11840758d1a160a021c0db0e661e9c1ae400b833601d4021800a981f0cac1968329149e2944176899897d712542094bc38d6a08bc18b494d82062532130cb7b04a609842928523181d09861308bfe964700cc59141a9969e06a25d3c1b9040a1ff25c1c32b065e4572591cb4f03550986195832d213a0982585c64f0c2109865918b8304c20e24585426186560cb41308b9d80322e3e01a806897072c8c019834d03ba1fe43ad87a91e6e00cc1a681dd0ff209a4195832d170644e46694b838eb61ea421b835c969f44fc3ad4b2384d2317c1a8834d0a6e07740cd832b065a0cbc130909d04c6007c5a785e10a0e00bc10e87f917861d4c3fe85610ac631bc1da8c54901f0cac197856922b90d365d3915f069a2f6a2c0cf530b010d365c18bff0a3206645ce8beb197a00f41dd83af0786203c1a6853522b606a43a9875710162c8c1bf8c93196e157c78e87fd0d2617b465f8cad0a56113478a4b2397fe203c5f583bb078a2e3a407cbeb075e0eec1e28cbd173a2e0c5ff8519174e453c6468c7b18ee17142af8581101e1d740d481d703d2441c591515b97fe2e0c5d381d703d2456a65eccbd17d5458e1118bbc997b0d6c65e8b82a2b7441c58b4beb97ca2ffc5d3914f06f62faa65ecba7078a0ebc8ad916e973b2e9c5ff8b830066453c5f58be507760dfc5f84b8f86fe32f25c4c4490cd92e0e8b18ba7229e2e745c48b8307760dfc5c7517180963cf28b1cba7229e458a8b7cbe5078a30028b6c5f31e314526195832d065e085c8a48214a2d7053407251698f4e17944088610a217442c4ec51678c9e04028b2c45b0cd9189e2838626a2c72e741bd8b88a2c3003400c80e8a2bf0cac196832f18e7098c130850300320752607c32b065a31cc89c8c0ea2bb01f410e515b8dca0cac377832d065e087c8ad85010aea075400b8214a2b70cac197821f0446085c5de515986560cbc8abc573010a08728aac02b0ff1454e38b8753035545461768a6a9e5302ec79447d18fa21d6a8a7c32d065e45362a1805703a9452e01781031e514526280801703a9451e3258490a28b11cc8a1c04d06e945062398488a27f1ea41ae431b825a1a3418d460d8eb22044306426986560cb406885ff04d144f62ee83bf0bad44ee195832f225144e62fa8262a26f0bb45365135803e03a2899c68d0c5929ee01f8a7aa2630cb4194912f8cc20af288cd119035544b62f986b30c5944ae4ce899b05de26b2894c07d04293ca606c8f290ff1449e01780d91e5206aa7d9c4731f65449606380e8a24725b4890c96b095225ca88fc52b08ae0d8a53dc52b14f5447636e86eb0ccd446e0d691198c22445e4088758a22b00fc78a51138bca1842888c6b5062d443e2f98fbca21b3c3c871510ba2160a6c1508962a217252c14e89dca2130cb419482b8a20f0cb4197804b03994416191867510011df63be8794a2071c14880c18f202143fe0d181a1049543f638785d68bf317f42fc50fb8cea1a7287cc61b0c463b7a87bc24d049e08340e1850e879f027c1e750f58dae1b9c2eb50998df24262879c76b047943c608890ef8cea0b3a876c647052d43ae37c84a909d543a638390e2a1cf060c7dc50e5861a0d1a77dc6d91df6093a092c19107f20492871c19107fe13b213ec63701ea09f2870c2b721a9437e17e81ff20bd437625b8138a1b703cc319846ea1b339b41be8e608b8f171c40b86d2940b12dc50250d783ca372286ac7111ee9434e6908e4103d236ea868c4ed219a1e043fd4f6580fa068c7b250cf896212bc5764afb87fa2bea806c187022612ac8068fdea18b0a9486250cd854a03c431a827ca197154450750c981fe120a4a3c4a9128d431e0c6810aa18b03c486140cb819e032c0bf50c38dfe41660c69058a1830cac08e817ea17f0474172508380c2420a85ec16f06ca0f7c23684090939409e2dd80a907d5402e8059026a1770b4485d8efea02b07fc1758679022e405416890bb8f0e1e5a85cc07d0ad2086285bc07d043141fe185907ea16b064c80a44998cf21262859c4d10d7d3ec608e8fb0a16317d4315508f8cf2423a41fc1830e5a1d1c41f50af8132060c1fc872b20a920de3818191106d42b605281c9049d42ae0c890169fd300d404941339fd204ca848c5bb212142a6030810aa14f15c410d50a58ce61a72809d013026d428e36f86430c923ecc24f4fa189663e82850c0f7051d1f163e287f4a13f06bc0f9509d818a098284dc0ff09013f8625986751f433e847f08f88a1333f7c7f0869aa12f10ac23350818f821f5c84083d0a12b07f455650939f8e093a848c0a9049d423e0ff8f93200a0b42846c5f508cd422e085908982be02d2843c3e91f522ab2842c03700d241ce00c80e29fc70e7c83247c39fc61f0a832c6d50db24186250905d82de3c6a829c2b11eea40b636b86d91f15) (ReplayFast.packedGroup 6 0x116c5b5845319ca112466580bd085a138426f84e3092a103c5778ad5188a33ac1df83f1197504be5e5800b08ae336a04ec5e3130e3cca005cced0dda1b8c36d84df001631b466d83c319ca2f2c2238ccb077632ec1d783c5194633ac35c85d5092a1a4c57d8af8801733b4005842d0139002e00580331741002e676852106ba1e9c408800b0bc6171c308409b93de1952005c09b19da14841ae87a710221e8c3bb87ab01ba2c2427084d509be332c1ac8f831852002c5b58cab19b5002e2f287370a420d2c19d80bb0c2618440c081130bd6096c12c84b1092e0bd407887dd0fc61dfc3c6874d219a002c82f409b99da14841ae87a710221eac39b87a30eee0d2c06e8b0909c2137c2308ccb06b23e0c614819f0bca134c6728cdb19562dac19d80bb0c2206040978259013612dc309409b89c2135426f84e315de2b6407a90db01361f643a54cab88962db2269cced0f4e20443d587370a4232ac34684d3088a336a269c4e109be0d647c18c2916da134c5b5812d067532ae67684e109be0d647c18c29194b1794309446199da14841ae87a710221e8c3e485e3081a104c05e8b6b08c233946568ca50c16192c6554cad8db61ba414c86671957336c22a848a994b037426f8a9f01e6063437c8fdb1fbd1186676852106ba1e8c3e485e3082602f45b580b908c23266073808d01d111866768409094a0d6c230852106ba178c3d388111927138463dcb4b0c211ed63da8826988b157c3e687cf0f721e9c1cd8001104d02762208435013a2daa61cc55f092a0e52617c4251f6e30ae00884fd1e2930962268b72984719842454c1d89c2138c5a24c17888e0d8a4ddc4df13762ba42558aec981b137c27180850ae60e92600c5f504cd2f861bc8c1681bb037466d8bcb08aa2dac2298ced088a332c05e845118da00c42168f37079b0f343d54bd9802e024a5d3c4e1091102765b68cca8137026c04e871681bb33944c08ba1180203722e3c4e10c962f8206ecc0d183a0c440968bd916d600bc3468ce5174e2c2437186db19da1ae4291843f12da03744b187350e0e208c2e386330c29307667284df12da25ac255893e9833138426f8b4e982f322c609c4e109be138c1b783710a02005c1d24bd998262f646098ce50dc61b6c26f86b900760ed40718ca3018e332c24a896a835300cc0d44c1382923032607c03f08b203a2606c6e30db6300435e49879f9a184a2e3c57709aa137c271896b12ca12ac49f830b0b2625844b786790b4a0fdc2e3498189be448a4bec3f90322026480849439286261c4be84b71301261e25584b1130d300667284e109be25b44b584a9094e25cc4b3861f17c3123c66d4bd99e4e336a5eac667091d2f3e04f9074979713842448cda978f2f042754bc38e06100c7c48bc19fe617325d3c4e112d101b6025806c96db138426f8b6c96e717cc7db4b6d818e10925a7c3591f052d2e325848e968b01341b84b198c6603cc38082ab047a1e6439d87d91052042c23883830ca926de4dd84a9136d2ad6344812905c9204e37d8673102517ae2f5867504b5251e0d081f289d3135c259860709d227bc32949439286251c4a24a43808a06ea520c70f0cca1b9c2ea4a2b823e128a38fc4910c7a12221e6c73701b10986208861108d6192c24642558c924322101cfe706b906de3ad87a9036700cc292835c80eb2dec03a8be503662f842928033085a2d3c5a541b58e0e13aa0d9cb7b17ca01d42168261036e2d240d981b5184906ce1178203180e02ec117834d0bca06cc0ee8bfe836f10b460081b70a4a00cc5a791630359080e1958329222101d603a8be4836700bc2918203035501d603a8b7b04c206cc5a4843d0882095218dc185079909566038b7317f506ce0d981b71779080e19583290eb61d6439a881101b60c6c30941b7845644ea0d9c1b317b506d61c4837b1632317c60941b3969206cc0db8c06836702ec292803306960d340cd832b065e17945a788190356087c51581b3036a06c4521820104061c7a0dbc52500660cac1948b45036e0d743d5875d177e087c11183170d6a2db20dbc077069a0cbc5d38bc1017609545158a370a4a00cc1a5819b036206dc8a94a2b86560cb41978ab5148207fc5154bc186560ca45e18c2a968b2f042928033178e2d146524bc786560ca45e14bc1974e0ed460042558a4a00cc1a5821f04a92d161118b448ab702fc2ad4bbf8a4a00cc0d64ba784462e0a12ac1ad04aa1d4a5c1c52500662d125b9c32b0652053c35b83188ab717b4209407580ea2f8212ac34d03360cac196832f14a6298451b8255174d06e61a6819b06560cbc0dc81b70ea21c5c2ad8073043901d65bd826100ea2f92157c26d055d2d2e0d6821f044244ec5de4b45969e06b203ac07506560ca45308a7105d60bb450e880f8122268203ac32d06522d145a58441185e307403a912f181901d65a58441185e10dc60c85f3087a308c2928033069a07640d587570eaa202c38d80750442203c34686b31856160e2b08582901f0d34314862d0c96149c6128c2b0a6e15642e283bd182d01d66178c190be62efc407913b170630ac10f855b09f601d43164b45869a0cac196832918f62d1421b8441087a2dcc1368a4f14a2303c1758091142d2dce407852500662f1c5e08227035a1d5c4058b7297930bbc50d480f901e2f645e48bcf0a4e)) (q (ReplayFast.packedGroup 6 0x3cc82c4cb7809a0dca656c5e50176096a655c5bb176532a61eb8bb2994702ec12c4c93802e0862645cedf21ed142e0c4905084bf142c12f4b0b8a2a2c2a305c51b0c1513a637a84e898ff00bc794483787f620da63dc18721b931b60c49082988b0ffc82d4843a20e210a621c1910e55134e25584d2986f00bc0d548b1886622c2617c5131e9130ae25590ce9853029477d4c23832240a260dc7131ee9071607d81c496b319245ac4c1585ee4072606c2f521e12fbe0c2906892eb061c82a4819898a25d20ccc19910311e8638387a097d708b485c444f889e443a5f4c4df1e0d21de5f48beb11960bb443b4beb85de0bec4374be9917e234c17a8870862f0c5c5f0c31f023a0b9a04ec43901392f5601b80e89797192484d42af83b20aba5dac19521c9130e2618bb484f718d413d4307860e082455a4bbb80fa01e412647c589d61f141e84bb5882e2b7608f849e926f00e4034492780aa0dc2492c927124a0fd42008adc924b249c49283f3126d15ae2b583a4924f0ffc1fe83f1124d2ece29d8372975f01440bf41c5838a0a525d5c1eb21ad0e065d98bab175e0e0c1c04bab97662eac6a6837f1aa52ece5da8baf17660e025dacbab1a952ece5d7838b1d790e061c08ec6975f0e1c5d74bb18176156a5d7c38906fa3b6a1c0c38b07023b0a5d5cbab1abe0dec6aa4bab870a0de46ad4ba7869a076c58b4ba18bf2099a5aec1a106aa150c7bc4b59a19203fc224848096af1f9c3e64b47933a29c4593c0d712c52c5617689a6961f0bb44d14b098b66143a583c6e11e351cae04b84030e563e2241dc70710752c1604c83fb0b4a0f42540c07d0435283e36c86e10d7127fe3848664937306541a244d38226134a401c187026d134e0c38138813b00bc04e42598bca0962212c4d3100610941b289b787762d1a458c0bd17d5200e2698ba1084919ce0a4807d04563fba326c0bd0176306a2f5c4e109be17cc21545c7809601a22adc02f1e5606aa2a5d11515a914be4db89b889a7134c5f484ef88ae2e9a269c37b0849122e2198cc4884b109427084e3161110963268425164e122c26985e30bd62c5401581e90a321384216855b03561d644088c7a891717ac58a81e909de2b54339855b08b6122c0fd89e089df19cc2f58b1503d2152c8a58b570ab6125e3308496884b109429784d2884b138426f83591f0613bc40188b1085a11042128fb71856171a458c5eb162a07a48aa87591022156c2f285191925200e56a8cab0ab51d2e18586bc8b8f138427185c68ce710b4326cba70ab5152e05e80bb0a962c9c2ff84ee8bd730745f7454b89c2137c05c80bd08562c9a29ac1491fdd14ce2ab86108a6310e4308452f96e611242ad44f3941e0fc44ff44ef89c2138c5ae406d8a6a14dc2978a810ab6152c2f58b59176201b458a84ef0e962b52036c03900d913be29a85371756134c2ad854b0bd62c14299853109de13cc27084d509be00a45878b070ea61d6c3ac87c90e6a204432688b1164d193605e84390822036420986110c2603cc326867310052eae2a585eb0a6a14dc2ad8a8108ae308a583c1e90355152e29a85371756152c2168441086e134c5b98b268a972a0429a85370ab6152c26986610a6a14dc24b855a8a972eac018854b161d2c1627084e3160e3f245824bab8a6a14dc2ad8a8115aa2c3c655848b00662c9c26984350a9713bc279854b0a9a44625d4d11703552dc630f831e96cf00bc06c4a818a6a14dc540855a96bb30547e48ba8964f13842718bb31f92320a540cb5d15022c9c0178b0e964f2c3c29b853516ae079c27781ab0eb61ea427786db09c21ba424784890cce10b422b835d0bd52c5627084e3164e3f2458a4b5d89c22d7422d848896bb1b6c27086e917a92d6627084e306dd2d5e27084e3186e3f245d54b4d83d24552587c4e109c62c3a245c66109152d1e65a837f19092d0656884b315b5122e22d848a95ab002c5a08b7115aa0f145a94b4180162d045ac83ab075e2d5a5a0cbaf16ea2d345a3800b168214640cc8a81069e1ffc4058ad516a60f0c1dd8b6716ba1a4c2e2857e975f002c56a8baf0a562d4a5a3c55f0ac22d646068b46975f2b545a9803d1e2a115c5b14b4d89c2137c2f185e516be2d3c5a64ba186f6319a0a6c14d01cd2de60c88f1096d732a424a8cd095c32c041f88ae096732ce462e4b5796ba0e145a947498e9220e2305c6930c1503ae00f80ea95ab2b541bd8b56837711545d340418a6e01040f181ba968715a410d4b3987120dec1c28c7f183a2cb2587c5370a6a2c265bc8fc917192bee0c98707047a3dac7e24ad5983a0e245874a8189c2138c29b853516863f245ab49ef89c2137c458c447185d1f76670864f187d1d2e22c8ba68bd7138427185370a6a171e5d78fc918a5156e27084e3176a3f24642406d83de01b2269c4e109c62eec7e48c90892f13842474461885e2e9c633434b8e0622c2097c4950ab503762fa80c504cd002e0978c6d1796002c06e84e119b61124229845b199633945b5848f0cc2310c0818b3908c201341a58c8b092a0de465183ab197511860058bcb19b6116c5b580dd09c2123c3308c4302062e3c59c434b80162f2c66d845b16d60374270848f0cc2310c0818b390696137c271804d19160d9c540434b8696328c1d58cbb025e2f84636434b825e31b40058bcb19b6) (ReplayFast.packedGroup 6 0x38641118e909a13376c6988d0919f1376e6ed8fad1b4d376e0f481db1bed347e69881e719f134260f481dd1a11341e68f81dd1a0d34362f1861299fb376c6a48cfd03ba34326edce011bb6078c6d54e0183b607a470051cd9a6633e41118d16a38339fc1118e16a31b39a469683831d1d40ce0c39032a1b309542474ead9cae3a9e6958e7d1d470e2472c4e579cae0e141c58d249caf34c41c38e609bd337a46988d2706f634926f4d0d907060e2472b4db79a5a37140f48e8e9b4b0bb48c64d3b9d4634ec1c48ea69a8b35140f181e91b4935166db81db1bd132fe65f8d491a820e146a24cbf997e0e2c1c48eac997f32fc75851ab8bfe46aa736c51f035538d67198e3506fa34824a2c9452399386e6e48e1b04463a6a70ece15044636fa6dacdb5238239841bc8e6c9b6b3964733837b1cf925166da8e1d0442372a4a0c945128147367098e53044636f2566c18715994636088831a928325048c651cba17215445e051c98aa217326cbc6e70a76453c8c74c7b8dde1bb463d4d8d9b2e10d46c651c79cd23a3c1bd8e5ca38b1c1411e51c38e0a172a8e0c37f070a395a7f9cff30b91410e8218f66a093064c3839048a37f3dac85a4ac3873e0f9a4a2c941031606144a249af95860bbc17d89ae95872b0c17689c68837124420d848ea37b082418482309e6325d4798811a8983130435c50998c0e12cc84c41bd808a06f28ddd19103f5408625c90209497026404b8a4aa37307ec14381f4a36f2e3c0fa48f58316060447a51b1832613b27e9c30f23613b8637786ed1dc23f4c0ea51b583f607cc8d9c0350b8d46c62cd8f98a35f0c3c2cd84cb1f3146b6062915a81371bfc04d51ab81a210a28d4c10112160aac47751a780a2120a82fc04520bd469648d82fb11e501661b68058a3471bfc8d0c06107fe3114855c15f21553da637086d91ed1467e7ba8165052946761ff919b87ea2a0a8ccc3f11219465e1dd8d56a32b245c1ff8aa6a2c71b8436c9162a2671b843739132959b04448194abb857a07ca4d8c9b115760bd456651938bea09928bfd17f14f12b2e37f870115953b16370822b05c63b12770c0531dc125060c98187031a2502773cebb1d5e0e246a34ec58ada08726aecd5d1d8a0e2477351919dfa07d28c7c53b06dd462627c918894934324524518d92f206044d8518b8dc21b6426086bea31313ec2de51878c46283a8bfc9a905da29a2770c6ef0dc21bb436c917e9dab3b841be8ed480f701ec03c817ea30b00f4049405180a20dca8c1c56d0431460678a8380a2ff3ed40ea517d897e126a8bdc0ef052d255e255811312ad45e62b68216a25b035c4f048038dc21b6435d83c70d79026e89686330135056625a80d7031201841ff84e722b21fc40ac88028f87027c1f887c2a2ef0f1c2ec5175932a0bb450c517385260a4407d81d0a18b1bfc86250b38dc21b6485951638c361ae28afc18d09d1456e01d80e29fbf06840d282909f8b15b485b410983023f7c3f987f10e761d0c7e28108a027303417a811120252c262db8b08a2b312d406b84e71fb33f6408351558c123d328a9c1bf056a07e28a7c47f08f603f41b950c986b20d5423d5053834a0d642ff850e82d30ac482981bf02d1431686489192189106620c8490a22344444ad4a499e161202522ca4514911a6e303869aa29702ac0bf5033a066139a89fc30b0d75437624090dd08f544ee0408218a267128c897c16d09053f6e06b8996948f06340788fda90071d0c40147c381ea1f0a522ca470c0e29123e1c3670c6e1f0a807c48f0922105c12a44c98992403a896c6ff09d9420e84181009fb73f6c273512381fe0a5a804c0f508dd354e6a99008a23326a406b8a90a223265406b8a1ca21f016c0fa4fc19f8213aa883c37b1b1d43de36c86e7056e199a3e1c7c307a143c6205846e9e9f3d3c08550e58812035423350dd81f210a286dc16d052d09ee078827aa1af128424d81231e31434637f90c8a19f18cc23850c9831a434285cc70309d9139638184e4a14b07d40df8ebf857a07ea6abcebf1aad416682c80f114a1426e31a82a50ca9420e8628a16a0eb0a7450b468f8d1e2002834c491082e123a82fc53906d1416e09481210851415607f8294829b11540a65051806606aa823c0390b8d40a65ea801900d1240e1fe84011205404618586be948714e45214fe7829e283a7e6c1bf05790b5606682d49057061417d882a98f7032c214481582262054852474989ae1d2463d4fc582b204da7dbc373014a0922655cf1100ae32aa7c1c7010316411a7a4c35f0a59356e03d8d5a87c30f841e44f2b8092120a794c4c50d713c4602b81d093a3014c4e8482d8c6a20b46364d538142354a19bc70103160cda564c3f515913c1e53c8ce5154d3bee31a84e89aaf35946ab8d4e9db7015423b837485ab0b541334ec78c6a03c44024ec38cc214b275ec6ff1d7306342764bd9801a2f626afcf391fd1356e09f809299bb00ec66e4d5581e241624e8c28703a51df633082c2866f43343be8336939f273c1b389d099a71bfc6694d5380fa09226a6cfdb09d9352e182826699cb064c6724cef820233b650d82ab12b533ae0a480e68f433f147b587a099cb1c1c82187a099bb05244034cdb803e024a669c09b09d933363308490999718d432a4cbf870e3ae265ec11d05c5090e12185bc9977)))) (q (q (ReplayFast.packedGroup 6 0x158c2a68c0900ee0e142e2851518d22d5c3498c610f7a315c1c584bd163d158e2b1854d181201dc1c2800906fe0e2c6288c87164a2d5c90983628ac715341c2800906fe0e2c6288b2508a20d8a2a6c38518ca15341e18cd68a9b302403b838518ca171428a86930f7a0ebc64d407780ee0e141bf838b18a214ce62f8b1e8a230dfc62844bd89b2136c26b8473168a0e7c577439d8876335a03bc3c500ed0e561c58b3486c34454586407780ee337c0048c09007a0d843dd87cf2412333c2238f1486c30f0c67383af194e00f403b8cdf1812145400484dd09b20e5427a8f1508b2111c5b78ccf11621f4c3e4875d103e14cc5d14351807a3c5203bc009085a0d8c1c58b3a804f137426c80770ac60e72004cc0909f2009c294800919d20dfc1c58c8f1676337c8a28ccf0a522e8c674851106be0d441e18ce686a3178c26c84d7086248243e987cd0f921d743f3881f097a14cc09680e716dd00260048b9f09fa13ec288835f06c20ebc650855f240a1eec3d687cf0fd2202478b8c4d06a233241e18ce30d26481c78e843f043e088c5b48bd31f7a408c540435189b2136c2f18b57241210546718439017245ac5b440098a220dfc1c585c5075e2ca41b08b5706be00241e18c9e8013178c1a884d909b6157c90287bd0f7e1eec39086950eba1f3c90484150872002400180b90e9e15347368b9b170245ac59f4b298b8a13ec28884f917262f4459487bd0d260f0c6174b299652326c8a28c788f7b157c90287bd0afd30be59a8c87241e450a5e8c5c507de325c640855f240a48443d683e9101230bc2bf821f04461a4c1e190b717a147fe90291ff240d484e2238c8097272c445c58b97228a2e4a908c36f196e2cc42398b2ea41f331c2398cd6a41b10b42f192090fa61f243ae881f16ae14cc66b845916c914ce0178532a4171c3c31e86649e2f089c78b4027804e3022903c4d909ae481a904c4d909b6178c20640278a2213e426c84db24120e1c1c28379166e3364644804d228611cc66484350bc610343e787a700d2009c1ae520989f2136426d8c6b06fe0e2c6288b1f18ca01348a1847318c2178c037806903ae009c01b8b51170a10e420687d10ff114ce29987f896af136426d85e3086248245ab840ca413136426b8693086212ea03fc07f0049481e34984baa40b137426c855f0729480e0f38c36a403136426d80bd081d47fe3d687e4a003134480049ab8e1a0d0a1cdc55f073511c685c89ab08e147f625b82fb184547ee38184eaa2af45e48ab8f1aa3f3185c30e8b088b230cb431f86f08b1316242c851f78e0a3a3a8f8c05723e147d631e86669df33be40ea51f391f601844a551f18a860dca8f7c06500c623ba240c6450901429e16c90a6a3db17e4131511b8a46446a8f5c607020117de2fd85f70de147a62f885ef0de1479e0f7806ea3cb060c17e8138a063063c1fa90309fdb063c1758efe987f027c7f64c3d987e30f40bf50438e0a064c1fe9042a3c718ec31c850e98db08f40af87990e7642a2543c18f053a2a1c6364fcb8e1e3f2c31c86170ccd43ce0c790f2a3c3063c02f90f3a1e602d2867c0f3219d3ffe7ff8f70a15306248544ffd9ffa4712820c7032081477e38486b88ca31bf420190410fe61fd441488170ca2477636885cca0830644820514f85563d9a19dc521067617944c34e8f8b4e025c6fb4de389f213f48a790dd085200641b94da79a5a3a3c1c48e5c83b3378c0ec81e703c2369a8edc36f231e476629f86f0a3af2ac412785bb231d475687f80251f8e012c12751d38aa227a28e8c1a104a1473e009801b00d5472e0c78efea3931bf48e451c394e228741758a6080a3140c0284d159a2a397c74c84411afd440e21e8e5aa1770fec8814de39c82378c6dd4bc994322f2451450559cbe0e2469750159cbe3a1421b8d7ea0030c4c2cd86c09fd71b8436a85d69fb3132c36047c78dfa0ff48e547878e021dbe0c99042840f1b8436a85da82a70bac0ff87050b4e054c103815502b642ea0a9c76f1efe1e1c3ca82d102a640621e7cbcf079e1f1c3b94fb1884a002a6d8c525086e02f48934bc78e06061c5e349b186aa36c24d7c9af13613eb650984b113213d2e74a8e6b06f6397a04ec52301393cae0c99014848715b41214f118a4a3d2a47ac18911e92b2e37e8aca84f70a9413d44c98cfe1322707c64920a9382e2a18f108ef70c2c7d8419f833e1dea6fbc4011fd537b60268f2a83b337dc0ec8dc8995714f46554de58906123a6f1c1dd1bd936c629d850e9b5f06347ec4da9809a2eca6c2d1170c29042e0858ffd066535ae0258e188f4b1f9c3d24d159a2a361421d8d749a2b10fc21e8e649a27370473e81dd1be134066808d1303d2076c7054d118a7a073a55cc0f101e62ae2687cd112389090e29e82429a0b359468781dd19fd340e6818e0f1bca076c6b54d039a0634140ee8d149a0707a468149fd9c8238cc1c48d2089e713cc1f983fd13f92c660c58b189a2340048e14d019a2234040ee8d689a27378c0f18dae9a0736cc0f18de499f70f0c35c4cf58a463a7a0efc1df1a16340c67a81e119f5342e68581e703b2344a685cd0b1a7d077e6d481eb03be07946d84da99bf236a40f18dd49bf307a40ed8df89e97147428b8de49db3146428f85251db1386629e81d09a1707746854e019e96148c2928e649bb7) (q (ReplayFast.packedGroup 6 0x17721efc61f13fd0e8e05e8439072f178c20943958e26175a1bcce0b015247c21acd0411ed647121abc061020d0c663bd811d02a200ec51e41778c4218642874157865e16e437841279dae1772072c1270afd01fe01a807e801300243a74073861a41da004c15711be0fbc039839501ca00247f186ab097e18b20abc39500e600241f7865d1fc61aac7cd40e5872a00242f980730db21b541f7839f07ca0f7c78d40738012135c1f7807302ae0c640bb85f10be617bc1ab80e5072a15341ef847f1e36114c2d785da86af136426b839f153d05de0398009063205dc22984d7151d05de46f83ef02ae0de41ab831900e6135426b872102ed0d5e1ac835706aa14ca0bbcb090fce120427a850f07463c6c0bd81770de10de618c80730012136426b8ae508ba114c4164319872a055c039800909ae0fbc1cf87bb0f7a0d642f9841706d611cc46d831920c21a1427a847b0a4e0f2218cc0090b6611ec416415782ae01cc26b84db15c6136426b84db15de0e7c26c84d709b62bbc00483ef0f761124226882c843b0acc4dc415789b6135c0398ae309b212fc57740738fd601cc0bd8157043a002426c84d509ae0fbc47188e112662bdc31e840115ea16bc8f486f10baa149c2b3850f06d60de41d683e4843b136426b815700e624cc216800907de100457a85af043a149c2ea421d82f6135400484d909ae24cc2008af50b5e47a432590070c4905de36f847907bd055e0ab807302de20640bd84d5001247a421681770c4a124446e417782ae0fbc1cf83e506d60d54039816f103205ec26a800923d2029c0b3842d09ae18f47b086f10d0a11ec0bb8b8f0ac505de216836b06aa11ec1cf84730cc21eec2638b8f02ee32fc7ba831882ef0ba41a289ae82af01cc0ba842d00121b9c2db85b307c6120c1ac85f308f60de2039c39507de11f41ca86e100e610b42f0847307ba128c09181270d060fbc3dd8a2b0b7616bc2d9836d06aa0e5c00486030d9e05740ab86c909ae131428880250f9a447c23d803f02ee08741c5898322322c32288c8e710ca21d428888c88f9b0d5401280351cad17861f78ac28a2312e417a8ff9204111ee2958f150026143a1cbc5b706d60faa1bcc379070a14420bbc0090be617d42f08176843b00242f985f50bc205dc2e2838507160e5c23d821d182111ee2f984fd085a447c78a83c1165e00fc59a84331619087626c84db043a0f1462b8c61178a02fc20a8769004d0e5e638911f167508765f58c0282ef136426d8ca1184e332405f84150f9a1ee4902802719d22fac5e940738012137426c84db07de20240bb86e70b6616ec10e85e10bea17cc23d847f07ba05b464d8cc3183e02fc20a87cd0f72009c1cb8bcd00e63b1485b421d8dce16cc216800921ba20b42958f15002626c20bbc42d001213541f78f1b07d605dc1b5882d06ae14ac78a8013043920261f7880908f905de8f485f30bde05dc23f480991be00241f7880d0be61b9c86485b30b6e202428748df80122376295882d98ca0e1466c480d8dce11ec23f83dd0a9920262d784d710111f9e281850506d612022bfc1230049120658483e507d60e8c0ba84810a1d158e6328387166115360b68175160e128a23ec39f1e350f7e0b783df094511ee23e847b02ea1b9c1f54077854a20b2004c00900ee336210ec3a10a1d002626c84d700122a7a072c3e507ce1b9c0ba848280131d3c072800909b6135c2b1854d06b21f9c10e8af311ce15fa10ec74f01ca0fbc10e84c50f7908762a6821d085a45023f3c4db09ae0fbc78d83e502de11cc40c8af28a9b158c3a780e50012135c1f787e70a660d544068f1b0a9a05bc473867f0945203607283ef0e9e158c3dd84d7101a1004262893a901b03943a785af0ac60fbc3dd84d7098a2c023f3c3ef0f76136c26b84c515e5158e26d84d7152e039440683ef00121d3c26b853306aa158c454854c8ac7002410e874f07de03943f384a5101a1a0c299835508ea1b845158563080223722b1c5af0dc2055c26b88e51582270c584856313052376370815709ae215c47b891d161223c42b1c60101ae158a406c3ef001203943a784d706b21fac239842107ca16bc584880990ae100447247eb89b6135c54b47e789b6135c3dd87bd08e62a5a3dec3e507ce1b847d247bb89361274370905c8e9f137426b8a828d0704a481f421d89b2135c54f84dd09ae2a0c1f7800901ca087426b86831e360f940b7835508e6153424e8721897e236a341c0e5043a1b84341841722f91a0e2d784d70bb72bac200892c8aff1084584421d89b6135c57184db09ae0fbc07284dd15ae0fa452684d915de01dc004857f1e360f9405180a712620dd4200850115e212fc8119065157e08742ea8bd30b2e07fc516457f89b6135c46e84dd15ae136457788df0dc22c2420e917c8ac7094c809454d87ca3c6c239836b02de13d42514533a2660f9227ac6830d0a143a25ec5af1e350de6644837918d50e5626c84d7153d039626b80e509b22a7a072c4dd09ae0e7c54140238026008c07240eb801e03aa1b0c70b0bb501de03b8563070a0e2c29940778786153425e8077181214541b08395088e331c9068b9a872b12f41b0800906c60e521b0c38b0012302427a842d087e0d8c1b044f59812145403b85c50d26481c3f487eb101a208c2bf84f50c2500e601c906c897b) (ReplayFast.packedGroup 6 0xadc14885a70dee212c0808861012e18d40c483450e9a228433a885b02ba1b4c41c87710f023e4c165827a90b714442d3809703120c9c5f18ec68e9b144419381a5034604a417082df10b622921a2c84b116614441a2886b05ea22840948d49188622a21a2c1a503463b14048874c852322b446a887c851f06940d082b105220a3c36b81650689216e338810f09b23b1a032c2b71985008628888a900422354032888910b63d3c47448898042235445688a9239e019442585110df206840c88403115e3e242528c2f20d5019601088d51152211c444888b00ca220c035809110cd01ae17a8ffa80cb100c28881a503463b147cb897510cd008645483290a2213fc28481a1034600842ce894510f22274424889b0df2064420188af1f1225d487584a510d222640ca84df023e05445498d0880430084032889f00c621e2032c065108d008645488d90df2004c0108bcf00d6024a5e7c5111092025c0c883ff202d01ae0d281a31d8a004c00d806b114214440d182f303fe346246cc013003601ac28888a9034a068c42d889d1d6206441ff8f050e4a3dfc4728ec5119607fc68d8bcf080a2362472c0210026024a46bc01b0342004c6de8def00ce076c69148d583463c3a44fc21f10fb008400990790125215e14c833290ab154c2e6474d911e228417988b28a23227c288885510ae101a166cebd0fe61dfc3fd87ef09ae0c9431a827b0e9a2284166880090ab215442cc87d03423fb40fa48578342068c7a04855913e06840d18f41113e144442b88d510aa21641fc88d691ab06846894857913e075c0d081a30026239442a8fd71eed215644f851111aa215442b48d5913e144420183fb11a921561fb88549fff12dc535484585de2252032c06300ca2112469c89711a60bcc45f4ff985de472a3f3c2a723c1144605485bb0a21166e0d182310aee1f9a173c1a30b3608c2082c18900be0412094c12905cd3fce1b390809fdb004c00d80689fc70adc037401d803a43a27dec47315610b8e17182df0ae242da6d6c1e303d236b27d3c96f0afa25ca32ec6570cba1bc22e9cf3d1e7201240238ef48ba317442e991e88a9b16c42a64fa58a4a145c6e44f9b951e100c4874f958dce1b643324f7d8c761512758c88b00c6216a6a4c86b115212ac4524689895e12e425a8af885cf06940d1868905cd1a7625b869c9a8335246a083831d6135261be837b1a913d8600a86190c42322a7a7c5550afd3cd63828a869e5f100c8354f23856e1a0a78bc2b703e51f0e3878fd08b5316a43e1476f8e0e1dba78ac22b214d3c3e2cb82308d7b1c3c3334355a37e43a21a9c6e10d79007678787e0802b00741a9801506aa01a46f44f118c7e0a52779c71106020d0a6b4c6351ad13bae36f86bc9ad30a948af40778dfa154403b4d598806172a6a8cd511ab20dec6b44d4d831a3532267c4cf08cd3b661bd8d749d8b0c0c6b54ec19c2236ec1118e428ac706442b14eb3855a0402057c725015d39b617a8fc2883f1c3420f4e578e223f3a2dcc05f0b71377e31f86689bb7376c6e2420380661494101812e9bbb14948284d9f8c7e0a426c5c75f037935ae08e82de95c73acc1bd8eba882b136c26c8414855f192c15741a98a4a06a2561cae31585343679a849a99871c441a141bd8a7206f265fcd8b1da6367c21b8eec992f24c45da8711057d32060c4859498f30a240e94c4d832a4382617cd010d3233f260fc19521a9300e0ca83111f5d2f4e3898fd097a312446ab4bcd880e0f225e2cf5d12e92f0617a90fa97533c343fa9040972705b40b2815097031afc37085d696af3bac76784351de52ca638390e91ed63fb2583c3831d811b0e05486c281db300479680cd01d92c06159834286930acc31f829302ca0d22578c4f90a0640e2577c5fb08452bae1bc824c95c70bec8954ac3a26e44aa560c40523e12afe2658466949b1c24333866d0c3e12222b3c53f0c7a450a2b2c5650ace1bc2516c0f1054a431a515c07b229523de47b8346935f44644b7462789f6189a4d5d0a7067e1bc24c1c81901a23cba4a4ca5712de0a7453c48f981f223e2289ced91e22377c2898ddc9267185c30e850e92630c347d3492d8a7e18f41bb491d899611a247cc63d08fd049e387812691db15a447648f782ce093a478c6d70dce1772476cb43042e020412748e781e63d3c86748e39ebe38a246fc187095613aa116c569045a2a0246ec5550e060ff47ff48db8b2621963858fd0905b20b447c806511d920b6031806112912066324912289ab13547e4481587a647c2406c1bf049d1dae3b580b090130bb480e47eb82220bd409c47e7896220523e6c4011ef91ef610a80a322ad190627d85070c59107e187834682ab13843204073832a01ca091c0ff0c923cec14b81bf0585030e091841f093902de06180e8816302c40aa80b68f77477432a474d864a03c43a6474f8df6044c258831a8e43026485d46cf8b5e10142ee46c98b263c8a355c71306851a163408f988d070c3c4d545efa3e22f2a2f0c4f90a0618b22edc4031fe63e2210ec711043916e60d880970b4e20cc82680b48aff169c381904108062f022b1d04108063e522a6c6e71ad60a52299c6df090514460d191d089ab3cbc78144a38c7e0a4a240c18b031e23c223ec467091111e61c4800a88bb148c5d48d0c87c71bb436d85d70772))) (q (q (ReplayFast.packedGroup 6 0x5445b684df1126325462e8cb1092a10bc5724893894a1b8c36d86bf0b26223e27189249117327424a8cc4911303cc6a648878a2a14645d245898c7618e4373858921f909de265861f12ed02be0c480ae825304a407881af221e09da442c6f91889163e31b90088b0f161c2c7850e90b3162c2cc884e80cf02f421b84108037269c2588a9e802721640eb801b0342004c0338d08910719fc79446698c7a19a2440c19101650d2e2d3834a90fb12dc62148798f3a21de3fb904090eb1be4276487380aa2eba2b9c703203d02160428573043121c6053802490df0bdc535486d83224262435c40303223efa209c0bd082521a637386d90ccd02be04c80f300c23fcc057453b831201847f891c8824f14ec8ec4015802a049a433c0151265218600a8af090bb00548494177802a05da23dc01508f501fe00a807e89eb005427a485b802a40e2072c01501c9214e00a91d48233005408c4851802a3f2a427c01523c5212e00a9044909300548fc4589802a1622423c0151611211600a90f8905700546454813802a3d92406c0151dbd1e5e00a8aa28f27005476b4781802a253a3b8c0151f091db600a8f808e9f00547bc474d802a3c223a4c0151e15009600a80248a1f005428746fb805e179488d419f817617940cf46d39a8a341c67b410b8316042a101c42f04051a761988ac28b3b063446e44c18cfe13021acc19306b1166e0c791f68a1b02648184235846a342a11bc50d046d142e38391b08a131c4458044ff974e2dea263c5b11019120628c92028767064c24043b1831e47121ccc07d1e2900260048b5a868b00245f943398012316a19bc00916550cd60048cb88637002465742e7801231f2166c00919650b2e00a82330a223f1a148c1871f810a3e0c0915884f30604810427785563e0a12fc3ff0a1508de321825e846b07946fc415d8a7a3b82094c29d066d045e8e08dc0804314440d18021046a41f4094410f822e423a010c15d0042043c17588d5111d043e11b88a2804306940d180211dde057408788950b262512087c10f025a06940d180211dde0a420aec10f00423e440ae423780423e440874235834a068c0108eef114105760d281a300423bbc45088a30a22068c17588a91096223c456815d03260b34118415d8e0622b2087c10f0253223c1738020821f087c47240f58b4e1c0c7c9876d1ab100860108129021e22cc11a851101ea21bc25b88c88043144411a802101eb07fc0d182791c25008611a8021021e22fc4598129043e13fc28482370b3a232419c84b307321e643ce88c3023e1f643968851094a06940d083b5077e049424e84a11182105c36f86e11e020f944628175217a0a5c07a88b4825308d40d182cb0042043c0ae88bf025209e44598e4f098e232446381931025057613c82350a22068c0ff8e1f02ba068c16582348253043c13c82350a22068c094907d10dd04a608788b3046a00842888129117e044486f878b0e8e4794429415d878e3882094c10f04f222cc11a851117de1e543c290df13e62322087c1a503460b7c08e81291166043c1a28276821f06940d182df023a08d40ae88b30df6043c170867104f20c6c14782cb8aee2512147d02f0316217213bc3b110e505760ae8237846a068c4a2415d834a068c16f811d004221c44598129119e12c40ae88b7021e0b8433882790a220c9c0d083c71d42387c6ff88d104ee08dc37c874884f322cc11a821f004206940d182f905fa234c6b58870846b223c11a8279128e22cc04886fb0532068c1188577051e21ac0c2882b0b361e5c41088a50252228433a869d11510a3e17d886a84f3008445142358042228c13c828f00420b2c44e889510920ecc37d818f23962f8c11a42cb8042235c048887684f30a3c2888327034a06840d1888b11060cd437d88471bde2f8c7098e25012e063c7fc823705961e743ca8161220a03bc13c8631052e22021d9c845112d08d63ce87950a220c9c0d281a1034637bc7098e25036208dc11a82cb112644140b0863122f50e6646584a9118d0cd644582ef11050a46048886e851f22cc0d281a305be04744358511004206940d182df023a0a3c148815d066a06c409482fb119e12c41cc81a107660f1c6fa43b3858a06840d18db31bd638341d98e071f3e1d9c3a983c3177e38121ccc02105f6225c0d18c54866b22dc17d886c8523221417d8866851f00842888291051e06c419a8878852306940d182df023a057409488b711721d3c436428f834a068c16f811d025200841478291066b06940d182df023a04a4442888710ce1bec0c2859a852300841628129034a068c16f811d0342379c0878511052221c443986fb05360cd43ce87950f263dfc61f83b10732406a1d8c4a910e90a460d08dab0346379c16282911c061b4c6ff83b1078237f46fd8f9f1f0e2efa369c129068b12dc25888e08523008409481a503460b7c08e8c55051f225c44c874f10d105760d281a103460b8416f86df21b5008628881a509fe14240d18021051e22cc0ae8291117a0d1476288b50da61674449857d05e607fc71046d381220d16459815d00420a3c14888bd0dee213c28881a310da060c472823111760b362bb8f2e85230a3c46a889f112505760ae86ab116622b437b85110b4e212c45480970322100c1a18711020221843a682cc82bb22cc0108511064e) (ReplayFast.packedGroup 6 0x6ec0c7c18f19690ee60368bfd078605cc60e8c5300160dfc0c78c5c837701b40dd8bfc83c7286c3d08a2282e701b45fe817d02e60ef4596417382fa01b45fe83c3001605cc0c7c06d077a2ff20bec3ef0dda1b6c27185dd124905e60c088e682e70e2462e416b88a2122205cc00d20e501b6036818f07c6117c7d8800b07a210b405c8b7f1866146423040b987c63ec4036818f08b6002c0f0854a80db02e403684650dd20f4436d866707e6002c0c7842d110e3acc080864f0fba2e942238b2318e901b605c8ad507e6040c005806d031e138c7d881e102d6115c0b982a502f230740be8b8718a6146461b875506fe1c6c62e85590b7e101a0bec00b031e10b428b8b2302f905e6005818f085a2c845898517164505ce0c7816b08ae0fcc0058fb103c202e456a8103085a05cc1f887a30f561d7c3ae81bd09022e3460e8b1282e707845c38b210a3230dc60e87531b16314a0b5c3f300163ec40f08ad501720f440c7842d09c2138c1dc816b18ce05cc1f8826d0f461d7c0de8b45190905ae05c83d10772002c60e89b6817305ac7d8800b03c607740c780b915aa117c22d849681730f44374817902d63ec40d782950016078c0ee8519031e10b461b91270eb602e439a85eb0c9a17d4363416b8016078c1f981e702d61ba41e886db0cce14640c7842d1646459c63a43f387a22f7a0b5c16b07a21bb436d83bb078a30ec2ea888e82d7118c56a818f02d6307400581e30a3210b40f3848118fe449c3ac80bd10220fcc32783c50c2a1a4c2454463831e1ba41e886db0cce002c22c87dd020105ae37483d10db6199c0b5800b163a459c59e43f39922002c1dd837f1981078e0f183f3170d078e005816b162630740bec37b171905ce0c784a508c63064610416b82d62b540b984e1091e05ac0058ad502fa221c0b983d1031e10b426f87dd12fe26145cc8ce1095236145a6417d8016063c7d8845b03c6152a0b9c3d1031e1b6c37491650ccd05ae1e8818f0db61ba406a86e308f205ac5c4866682d703543718479183205ac0bc83d10052002c0c7842d02fa13840b9848f184230f405d80d907121cd46338823184a33842f28b0a88f3063c232847918c6115c66246e380b60f4406a800b09c21ba420484651f62078c3718495106e222c52689809117002c270848f18260e0c6424837831e11e462c845711151b8e1e88fb1035e137c0fc895288cb0f440c784a50db613843748667091e119200dc01b096e12a44d246c796ce02e4132864c8b07088c2c1454b9732063c22f8497831e10b40db8c66877305f40bc816b02e60ee2212c03701c50f461e8849717310f4600583e3031e109422b83d1077632d21e8c38b06fe0f4224bc49707c510961f1842503ba13842a58661091d152e28c818f085a2c8c63343d187a22cca1cdc4a9131d0e5e5108a23095228a2003c39b000e0e5a277c5231949122e27084df185a2d3c66843f38dda1b6c27183bb078a2e442ea892487c70fcc1f1446183ba2c8a1fcc75d1bb90fce37686db22790f8e60583e300160fcc271840687e7138c4928b3887c7002c25286e30db60f8c1dd83c50d72138c5fa8c050b8a1a4c57043f18a2e00c41ae43cd9e6e00c41e643d1983a32121dccc3d1666040c5b141b7836e37720c7c3d107720fc4295818f0866152a1f8c461031f0ee45b9818f07e2318c21e80e716bd0fc61dc8b730a560fc488a8b5e87e30ee45b984ef09150ee636d86e3094a0fc41dc86b887e3063c1f8889b13750fc626f868907e2129c25689c687e3137c34489c1096626f21dcc18f09be0f441dc83f307f21b1c1f88689096a164c57a43f189be0fc44de46c7894e12b425789c70b26270a1fcc3f9095e137c27189b3096a2b621f9c3d10772137c27186c7095e12d41f98ad88d8f0f441dc818f07e60fe626f84e3136a129c4d943b98d8e0fe45b683b9087e22521dccb75198210f41dc46c7886210bc66083b9877231d21fcccd5196210ec1dc8c6287a3063c26f8a8f151a12ac4d0418f89be22740c784b306cf12b454f418f906e0fe40c78aab062229da0c7c893122a0ba4270818f112e026488080b30d8e1c943e083d106ce2a5a44bc4e31505224e271919b12290fe644e84df094e244c2538893106e137c27183f915b60c2c1888abd16522b121fcc83705d202641fc8897094e20dc26f8aa5062229d244ec89b106e138c547889d14e20c4454a489d85d21c1c53f897d121d226e54784df113312a454648978e0e440244acb6316ea10c421d8b5f13de2d4a449c895106e224c1898a229127224c44b84ad112a2aaa44bc899112b224c41b84df0966129c55283131441224e26f8a8d11262a5441b83131439224e2548a8e906f20dc44988950966129c26f8aa4912b20dc449889509522a5244ac4df1519224e41b8893112a22642568a8e9127224c41b84a502d605cc0a88b6d01223124658889907560efc5b58699145e089c5ca4893906e224c44c8897151d226626f8a9e912f138c2568adf07ea24ea44ac4e109be2bcc57c840b15d9224e2718893094e12a456983f9125d224e26f84e311260fe45a04893925612cc49a4837894a05ac0b9815116da1b8c36d84e30d7e15dc1df83b50b260f14449892509be138c64a8c5d196212542178ad115ce20dc495489382e612940b586e30db61afc1e283b5077e)) (q (ReplayFast.packedGroup 6 0x2b3a4fbc9f913ed231619688c4962708345894b2d955a3ea43614b2b8df62e0c1ae8dcd22d236e2497c92f1c952ca651789cc964735e421f8e8096431b7c36a86648c031b9c3708601108d13d62178eec883b107427a4b1d9de23b3c1bd8edc962b203412749f98aaa15444fc4b138396143a585c0111f750fd6159919e87a345241e840678b32019a057c3f5015d2c260098f6085cb0b948ba465d802619722c1c51f0b05217687f885c8677110419d482b802620aa3c0c0130f012c060c38f448b0f004c2c343cd835e0f32270c32909c10c66185831895f31c0c6ac4af59d6627a2579c42d135d24ce4998e4c88bf02ac0bf4147a252021422f8147079100761ff801c8df739947138dbf0df635d2578caab14ee0bec4d34aeb94ee2b9e4b682a713cd0a4e1498fdf0e9922fe21988bf1d992b6e3c984628837123c20d825490973f7c4254ad994ee25b414e8a5495ab03340bf4ad393ce33944ee4ad194ee2c545334ab7a29a07d2430c70b10c2175c2d588671f2922f655b88bd1d96177a0aac155031d2b163878860953728a454d8a1a958708d46dd4abd8e161afa551c5f903a106c60d88a1685530aa40804a9b85f62652549c6e10d7d28be3b78a22945734146d68e0903b63782502cd471d760e2c75b49ef9ba63aa40f48d3c93c7461c4f141cf835e073c1e6c34d0799278e8b187929387249c70590ed06dd270670a83891a2d0396072849c931728144c549bb933a0be44d643a585e22672172c2eb05ee266a090c2e502420e9417048f1865a1d34012817f019a0a5a00ac70f11e200542938666936726cc74a49b7896a12cc4c949b582fa434a4d9cd2f070639aa4d5c101055a0aa44b1410b81e6042a4c7ce331c6e38fc7118e3b040636ea4c3c4a71381260669d898107160e1c75249819a720e1469f497f8cce447c336462589f2140c31242178ae2085a4bece311b76089c72144798e1e199437584788b53278c4ec89d713ce16a44ef4477801611dc0bf44798e1e199490586df08f10b7619680ff0c9205fc16e818e8bdf17bc40c49539bc207ac67f494f871234ca4a3ce511a460e2472349359c3a398a499ce91044e3712497ce5106fe3922110cdc10442385a495cd811db235da47bc0311ad923b6291855a91d3147c67a40eb81d614d22dfc0351eda1fb42df48b5891622d2473c1951835195637e865491cb3f6c4ae48e1997e259a46ec1031b61236685b811691af283c0dd46438dbe190a16cc57105b1190e2ba864291ab1c2c2eb45658a4e159431645bf806a356c2df48d38b32162c32148d188ea123a16cc2d9042d233e2fc81cc9197123c6ed4465879a1192452c6a71149232686b8422918f1614385858d0d4a2316321818e8c8b0cbc125824d009e23021efc0170c8909de13b83de91871c2423143b987720762460c3cd03a51bd629286f4917f10f42ef48bd8bbe110455b47a18b620e561ca83bf1535191600687a082ab0554322850e917725b41528a5490db242c477829d120d13a60c8886d0d9613a245cc10114a6434454748b7820225cc8668a5a916b125c23348b390ce21a2457c709110522b6244870923e922a60658f18914b1ac40c748a3824e0dca321c6470c86143a450c7090466144432c815710cd227e6d78eb8913b196432f818e9137373c6ea837b1ba1225e476824a912b15a428748938d4a1abc0c7488f8cb6198c0c7488b88ea063a443c40506e521ce4c380da90a7106c6f247559a821d54755434186820d0c0b3906e908715143a7483780fa0b8c10a4823802e460a409c54118f11ffe38486ba8fbb074c08c874d02fd1e8600c88528f2f1214558477182de059c0a847698dbe1b5433343d180fa0f447f744539f362a421e8c07d07a2050402984528eab3ad41c48d428e6f1c3447b471b8ed204ba23bc47706e11bd621e8b228de30ffc53b46ed8d261a6472a456f921e23bc06b88f28abf1d24241449f81ca127a29cc2110ae913d627a849a89ef148c61b40079cd237cc29c8006892b466448a43a588c209921a7c56f0749001e7488e831ce637cc7468e930336146c2af834f092a178c3ff84f70f721f3c00346e99b6a36a475646e387fe1dba36dc2eb20911b1e5f082e08d373af47b5914e8cbb0adc35e90f70c7618e42c390fc8c9b063c0058ca882f312e40bc45f980a6013c0bf45f799562bac70545eb827605fa23fc47f01f203a22efc5df0bd6366421d8d888bd710bc2188d8e8bbf36346d045d3813216946fb45d1856e1aaa005c00b10e516fe0058fe4824f002c09345918016174a2b2c00b0ba11566005865c8a97002c8f64517801628aa271c00b0ac9138600589aa816f002c05b41578016055a26fc00b174101ee005807a892f002c2fb448b801647a223cc00b23b511960058ef888c7002c2c84461801617e222fc00b2181114e00588128197002c06543f380161e5a1f1c00b1f19091e005824687a3002c77a43cd80163ed21dcc00b108506ee0058770831f002c378417f801605fa0becbab1a3d05e637a869a82e7002c09d85de80db002c439837280cf002c0d0869f0d52162c7da850e801705f40c784e109120ee400584e309c205cc5a2837b0a2e06ec56a8031031e016c0368bfd085a114c22283f11922320c3d187ab0f4e178c05e87c90e6e204458583cd00ce3ccc0bc86108377) (ReplayFast.packedGroup 6 0x34e08c80d282e305c40b9453b80262c52282c505158909162b682448a5f068c44a414797d6051a0d0c1a10fb905ce0b181728803100429d44ad8a5e261c256489991322a3a4dfcaf7138a272425489be87d72d041f540e19452265425b8a2281bf038406f802495fb161c8ad4af795ee12dc2558afc9207240c51243a58182120a110c2211c9503361328263019a3eaa172c2e514ba0e9450d4245848a44ea34dc95b14461a6c50d4baf837e383a57fd0ad03921b9c4254acf95fe1dbc56747e78fce04024e3c9c7146a2ebc53b4b818dae2e02612c19112151f9e51a82ab12b91e664ce82ab127d0416382823d0fce1e640af8104813b027473b41cd9e061b0c0e64b23964639ea587c0a3108e3c6a539ca63161e29ca610ce851afe10e474c460d878a183260ecd2b1cce0e0c73e4c1b924a39e260cce811cf610c473b4c139dca3ba42188ee295c72b8c757460d877e18346da4c0b88964362602c143027a0f8a5f1c28505ae063a1f5c0a307d5248e8ca840107fa24521fbc3f71245183662f8be2834f179430681a697fb07d41614715867e1c525fac05122992cce247906916652fce21d81b6938720644e14051955a01421b8d1d7014a02a41b84be3877e3ab25f0d0551d29014602891f109f23eda091c12305792cae0a08b2a87ef0fdc49049b7936e262a5efc999127e43444d34b038596092257bcaf716052f3e527896121a2299a45cc8b912cd2ade1588ab68b971bf42e546538dfe194a5dfd0150866440a5d7c34b14f12eae0fa82b522992e9e1408c7285130a2415e4ba588e6109a22fc5f9050e117a3c0c4731f91014655691f10f0201441244ac79b8239f40f48d2a923f003c074874d018a0a5a1fbc3f70806247a0e6ce0b039a344402783ec86d70dac5e5487187f62b1a2dec5bd031d028e051887086a71b641a949c78ede2a9c4e38a388c5f1b5c77545b9831216e2007c00f226916f61e685bc8bfb427431785fd217d2e863a6829696af11cc24b4aef8cfe2bba599d12f093913d627a8b569133226454a44f589ea10ec59944f589ea3b4a500c4a709662a924c5c98b140117ee4b0897305de258a170cab523560b8416f85fb20b5271e2d38d0e8b93154c2e449bd8aa63dc208fc11f093912b64e384ad13792e6655589a705ea299a5c0c6df0dce1bac0aa4b3388623b22561c1270a1d21464d48aaf05ea29a2411c9db13120bb44ee46db93ba1b6c4f346ab8e162e02333c017168512e625c89908c770ef48bb406d87b201b230ac74f0d75165e25a8afa8b0f004466d456580f63fba23bc0c509bd05b68c785d6802b2b0c2b28d9f0e1e18fc33385f51e2205d4336816502da383c19680130b0e2ccc29380150f26143c7be840508ed161e387863f0cce17d4336801310b6188424445658aca165c0fc882315861c3c2eb85ad0aca07e43558301176a077c493456583f2208c30a8ac300260ca435585650b5a214431d88928acb07e430a89b515861c3c7ba81671e3e0ca431c8ead0b0e159424284050b5118560fc861510470a6c4fe461583f22b0c38789b50bae16b42d78fd11eea065447d89cb0c2a37a40308bb3104647322c3c5870ccd1bc6378890a91671a8c2ac45ad802616ac2d688b2972b03c444249d393a6272a5c8c36b09111a2e03081911f723ae216dc2db0d15249e4f689db13ce249c4c44b8d9caa394c3498e4e80b303f402c41e397920e5c0f145818ac2160245ac485116a425a561c1f1158618e42478e0f054501660538058971346944854ac383e22b0c4a589e711f6468c08049d393a627b25c3c68106292dfe0808a77055625b2595c0df0276002c01249d385f227724e6c9cd2092274a57bc4b115ed0e6e25b839a9603186c311850e95db367c14d45818a3e16040d64497892e108a4f7c9e713da262479889da92ab0f54055485d8b62217214dc29b22151a2e2b8868a92a70f34551453fa3e214fa4a8c407022d24f61ba91d71925249e7ae8b008a7f383c1b789270a7e0a52128c5bb04a10e1e6ae83871aca0e146a7438787160e1c768488797b2221a475c95313dd094605482508c2b2554475893d12b242bc4a8460f8c2a13c43074ae1875e0f9256fc3a10791161e31d858685372b7c4b1829b12bd2b7e15382a114a122264448a8e8c7326d431c495392a607946964639929618e447d4ad58e06097a31cc0611a59161e31c85869597256c75989ca8193032413349b98e2226e2508d1c5047a2b2c57f49878d1212cc4c3493ba1962842494cae1125224ec1fd8ade92530fdc20189289087283c42149d98e061bdc57648f78cfe46ba37dc6fb16562e0c47b40238042052401148f18c7e23c245fc145027e05fa321c6e70c8522f627c8fd485470404151810113b20a944a540c981922b522a2c5ad0a89177e45e85df087e22fa151c2ad054527e6511908312b527de4fc89f696eb27743b789e696e735d42178d7a96db39746be843d1d192dae50d895b054e272a5b3d0231e592d8e080855723a52d7e8f58a2896b71c243334b5391de25b4201896e968b23ec4f4840313cd2d0636c8fce869f0d3c2b58462848f055c4e88246935726ac4a589dd0556040217ec2fd05ee29f259ec71117690fd6388863f07e9041639d8104967315c42b6889c85470a8c4af4b33865a18fc2714b2b9c022caa4fcc55713f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e04427848e8adb12448e34565853223ec48a82b70ede242a059c1911fee02ca29ac3ff221a22021e3c3c70ee112568488543204d115624a8d8f0a6a115467945358a6a317c6c845359b46441c24ac3bb1b26368c1bf8d91092a00e467944959b460e2c1dd8d9288ab0e246d1444b878a31621f9c1d700dd0ea61d486c285bf2e740fa42458bba16bc37442259cb206dc6e041dfa33a1252055c45b1999016601d880700b2116422a8471028204ec009808700762cac0a4907b07e60e0202cc0590076007c071808700b311c40098fef01be04ec0a085f900762cac29a83ab0156164422c8059002a302c83c82bc80b3004c7f780df08e204ec0a085f9075602ac2c8848f00b2101a053c01308e2059c0ba8079014e037c2b240ab877e115466e8afd028241ec09d84710b22116c22c8013007614b43608755015621a43b489b903be1bb42ba80a30ad9077e009807d004a17e40ef81f713a6251a055c45b08aa3374360844b15fa047c0a0907b027611c42c880130076196c33180ab00fa00942fc82251f9e07d415c42258bf203ec5d0817f048a0b6a055c75508aa2bf466e814120f604ec24284710b22116c22c80130076089403c82cb014602ac20385f905be251468489ce85bf174415a82df0dc908963aa845908b614b422a844b15fa047c66e814120f604ec2388591002600ec0bf8087004a1d342fc85fd05be089430084070b52174437245a98b520ae2300c60107d916a6242840717a616a2112c6c11a0208941cb46e58d821b923aacafd08e2004c01d808716551bb600988690ed20fb42ba856d8ada101a230cb8d0dda1182377c471010e0fca372c2eb0ea913fe0a586c088e31bbc3728be508e213fc603843517f22fdc0a5803b1e2513fe5bd86e517ca13fc0db46ef8dca2f9423884ff16f6301c5f98bfa89ff075c03784fe8dcb2f2423883af180e0d6c37286ef02f61b7458a83bb078645bc5f88f1b17f61a4c4944bc98dde1b7489e447188e20cb4194829b08e244245ee467780de11c61a681af17f244c40f94445973a303a12bca7d0626267208ac67704ae0452098c131087a010e018804285f32e3c0258aca85e7111424842eb85e629f451482eb14d90bce3468bc905e60be452e4081810211c216fc11d0bfa0b7a63fc371204d0f9e1f2824507cd026e0808a230136287a63ed12d131131e638882b31bbd14c62f1853098eb18148aa4c6f82e63a32636c52b08ae0d4246ec1e511b9319e01f8459147906ae291802b03ca06aa631c0371e253176802883298b718fc5ad4c59877617620b8c0b9008e00340b8814107c501b60a2806d117d2e5650b8a29144624045ca895a97ab116c5ea476b8ed60ec235dc6bb11a902ce05988810da53156037801498a7185c42d4c498d0240424fec1af069a1a8c51385bc911701bc4fe42518d8609442dd888b156131165568c3f943a243c51b8a8d021f2a440878a608f4b1e941ae4acb83e601ba473c7690d7118ce29f825488e3429c122818e83ff075c03789b48137256c0c686ff0c6603cc0ff8a2511ce0ff42388cbb0706026a473c1ff144a0ff43258acb19de256c1528a1702d2285475e87f51e1a240404b888083ff1bfc4ad864b01e624044ad83ff00c2438c62289f905322b2c677816911ce28544ca809721cd04ce0c1813281eb07fc07a4c3d806e40a22e3c03700de171c0f94c3b83f618e2619c6c1214e477a617c0870e992bb60898ff495931e8c1ae48858df242ac44248738bca02ec4394a93854e1dba11ec2a70479282607990a88e0301bc6964401812e169c20042ab8312018438082ab18da43ca503c0e71af926462259124836328540d889ca931b2bb44d5498b888206da2afc63d0abd06a671981a91b751cde36c8a928a970c3c39b44b98972262a20bc54b1322284c50384171591152e2a584b70956282420b8a0c8a9726344c98417073514ce21781b2850b063c142854a87a309041e8416f8d860fb40b7816702ea14cc23249cf905a273c6934c2d8d26183c6378f1c9387382c4e14c2589a21b024a7c3a5091115c64a78e62842b086410a857119792e1e3a682bc8da31b446694b41906e04748944b15878a33ea57dc3831ccd1a6e34d810095ef18f44ff4a9b934e035c4b648d1911e2342376c6970dda3a7a230ce970d2a3a6216dc46105b6063a4fbca9b1ae9210e35c897710851aee36c86e10d7524ee09383748c2b008429686148697064c1a5455793ee155c49d4803876a200c78d4ad78d722e1c3604acf94f227cc5534a9b9b020e246784a2f8c3e3f6217ec2fd1535155e2ab8555159d24ee3b7893a924328bc50d4315863e0c54265868123bd1a3e2e0868e87670ecc61246d387661b4c0c48920959312c425b8a0a92f3004c3a6845f052d1b4e1d98c2512f102b60af80ac844b340c369822519f92b167d28dbf0a323982561c08701bd26ee0df909090e329c441d8a8e85fb0bf44dd43f787ee2b24201887081a7004c01280d3012528062718ac29393286c57d8a2282af191c0ab49c589ae136c26e8ad6936f39f46e081e71c7112e64db84b91425261e5a290489133219c4278156912b0f340ea427f81e209fa3eecc2514ed1e663cc81008d7b3b3c6b183891de10e960749125074915b642786bc85df276c4f682ef13b90d9e28c855a82e7226450083671555) (q (ReplayFast.packedGroup 6 0x45c45db443186fa0dec59b441586fa0dec59b837b0fa61d745cf806f0a4a0e760eb8c36868b10dc90041db86f633a20b8c5ed017e1052019c7b10f724812013c02707760d12013c34512f230244e98033004e10b40b88c7118d210fc5a88b8503b61d4c7ab8ceb188d076e3d683ab240a315a0b8c027085a00cc4e9834512f2302421d843512f60e746738cc7173605c43a987ad06fa4814643897f193d05c67ab8ceb1895009e4e98171006600b40ed834512f20eac0138ce70f6a327a013cc090a420d743d387e90f461eb44bc84d909ae1e9425d8ca70d2e009c627867317ad076e4e98171006600b41a28979181210c43f2837d0f9217ac90483ab13ea3cdc4ea8ccf0f563ef43ae8bb91746076c27b47e582e200cc0168c090a422b222f5c9791812321c3d28c8e886325e46048b650f4a2dba0b8c9d3068a25e46048c71086231a2019c9d3068a25e4604803318e231a40b88431a3fe0eac62b417180662c7c4e98c69181210fc2188c6516a205c4630403393a63024019843b086a25ec1ce8b35198e05c679e8c630092011c2f5403393a60d144bc817119ce2e6c01987b5140105c64bc8c0902e200c43d28b3b12f2302401887a519d200d460480310f4a25e41bd906d191d05c60b8897918122e8c59f8b11240e3cf48b887e5009a2ddc38c89c5171505c64bc8c0900661e945b78b3b02e23cf2500c3ab193d1e9629087a493eb3024290835d0f4e1fa41a287b5240e331c64f8c8712fe335a3d2c7a5240d27564bc8c0919be2d8464d803108821ed63da920493a70ef41a249c589ba136c82f498187c601a24bfc47307a627120f5cc6b07062c7a0f2c1e5162207ac5cf41e583ce079459b497b887611045b24979877e0d120b7c25502dd204e14d84a3135505464098246823b0474181815092eb01840c487f30fea1cec786908a92a70a64498494d8a560d4249dc4d1141d23f62488e3c8c9b158432648bf984222fc6bd843108a9235e00981f50072210a468d04703e5231e28f88c6919f2ff414a42cf82220b3a466c03903e9231e28d8dd8918329c44878a9112ce3cd452948bf984210cc21f8e8a8e43243c5488a710e4229fa45ac9fb140627d439088fc9167180c360407580ea3012036c07500d916fe03a85be84a301d4128428580ea0a12454c075127505be03a816e914b01d446842db80ea0b6a451c07511ad227603a8be2912701d4500488f80ea2a8a403c07512f11e4603a88c68f1f01d440345bd80ea16f23b6c07516ad11de03a84768ecf01d4459449780ea125a3a8c07511691cfe03a8952819301d406446f580ea2ce2375c07511511b7603a88be8da301d4449415580ea0552344c075114919de03a88a288cb01d4232464d80ea2302308c075113917e603a888e8b8b01d4467456180ea17e22acc0750c99068603a81a0801701d4005412780ea049a28bc0750ab1138e03a851689bf01d427140b780ea02da256c07509bd01ee03a807a891701d424540cb80ea032a1f1c07507c506ee03a81ba892b01d43b6418f80ea063a0bfc07502fd11c6201904888270efc4c04237846e143a1f3cd731c9e391c37a8dbc869b12b4615868915d212dc57241f9887a07e2197c4572095043e51b810f121d0cb60378de8865705d48d34329831240da066c0cd1ddd019e03a806685ff0e7c36142f392de25b48218962858f1f1c2a883fd0da10b06158868284bb004412e829284d3287451184b5094e26545f48a2084c325ec24a8084833b075c0378d0880030b1c28f86990ac20bfc3c787910ece1d640ce800103590816813808507cd07e621d845483c317144ea41dd92e60bec49f40ad80c21cfc39680ad215106e62f18439017a09820cdc1891ffa42a2094c4810eb22044327843f0d26183a03acbf90252301c636807482532dec2388b49005e01d41a6852317fe07743fc8759102207e45fb826917b617940948611087e0f0c5fd412988e22d24094843f17f6192c5fc81f905e62fda094c64b08e22d241a68b7b17fe077401787f90ea61ddc0fc8bf704d22f6c6518cad0bca02ec5fc8075088e1d64408875d0a6e148c0f08bdd03360cb4197832909de156c893868d05ea0b0409488cd148a1d440dc8205177907e61a68b7b17fe07742388b49005e1fe43ac88110eb61cd43a987c917f2148c03a85e3017a10e422e84131e6614c420884b10c9611ac5fd8451091907865ff832b065a07845ed913903f1078603a81e114f607e614c897483c30d34136829900ea1b7437581e112fe19dc8b38c0683c32d241a681e1053206bc19681f9129a2c5a4bac975180d273e31a865292eb44748b3448788e6121a03ac47100e924d6239916c8abb24fc4c4805f11e5067e28d82c90aba067a398c5e50e61215628d8c2c847f169c11f46d38dfa21520bdcc1709f24512040c17b010105c62388170847b062c11e4503895e2bb220ec50308391a16182868487670ecc36949298076024c2f5c14108e217aa45ac8b508d1117e196845e923f3d9c50841478122051a433cab703f5201e01d8b2a8047008c48f4769975607ea090c32b0241069e29181a6883b13f420e41a383462c4a3aac9350732391a376c86723bd1ba629f8bca8dcb25d43f887430fd518067f580130e161ae430d885a8aaf155c72045fda3e237a22e8c47506e116a60db8e588b23) (ReplayFast.packedGroup 6 0x1b207ac0491e79020601d8141016d00160488081000a3e442c98b6b018b248c4904079905a3482002c00502920204048800501ea01e42c983bf018a2d0c07dc9230441031601d877b20fe03141658bea81eb03d4002809100de18e401d814100b202da07ac005029203d4268835281eb00140a080810b323e441618709000a0ae4461868108ee18fc048801301ea0a5c0ba80fb0076021c47840f58c7e2d744ff80590076253a064c01311a50206036800583b6066400287090d5e020470d870b16c502060ed813f028a3e44048830b000a1c24358870b0d1a04b47d491291502132461485010a0e03d479680c9048202a40ce84f3010103d64d5807d028a0ba407a824103a6049436e8011007a0a1c07f842b131d03d60ce80f4824b09040d040f5968a2b4a040c40701390016040819903b60c2c0488f91028a053c09f80f5000a04942b086e70dc2386412381fe824b076c0408013024a234c36841258332076c0a78091000a1ae41cc85bf23de473208acd15078a0eec50785d712462c8a002c19901023e440ed830b029e09ac174868d025a27744f389db03261c1c85a87950f0a049408a80051a2a0f1450785d7130d001600280bb02a6371c4768e98800b11546b68d8109de207c41287770eba00143fc41538176054c74e83671b99054e05d85e504b21cc43bb802f103e20f411441159c5e35bc6dc8e2b0a4610fc27b855b0eb2045438e41258616276c17482531e5a3d8c5f489e481eb067407a8a0f0d72175c3388399049627744ed89e902a6275a07ac19d05d2004c2bb89dd13ce23ec4ed81250326225c3c889d7168a413c4f4408183b60ba47c880810dc203d42bb8145027e19340ce81258b3e27744f388fb216a1e743cd872d102e049457c89df0b5e27a207ac93b010306640ed830b0122004c7c881e701ea07a433f867d03d60674040824b13ba279c4ed89e51e56275a040c6df05b2020412741eb8122076c1858199028a04fc54085c5155a24944a841e98122076c18581991f22004c0f380f509a21ae207ac5770d4a1b440f4819d112e279c47d89e913b603d44eb41e9839e15040e986670c89079e2ee85d707de1a9436885850b1a213c41882bb16ea0ee44da419981223e44480819914460ffc0808b6b14461e1c50d41998122240426889cb0d1a192c037895b00be33c469a8cf91a5e10fc30791170331079620185c883b730940378593078a0efc1e3880303672494753409d9b8235e404e8e8082e32efc5b99014819f00bc439406d829213fa019c0270e1e18740098c52804f0efc1e2870f0489002609f806c8007000c00482e7004e0eec6284027800600240d98c88801300cc01382cd066a00241c48338804f00cc0b8831b019e05c40ed803300b6009c26e83bd03ce07a46718c411992079446e842f16d2116c0f58ca107a620540fb89fa83d700cc62088dd16d200ec1018a3d184d07a60d9817083cf05c40f38032819f05c401980cf03cf0e245cf40cf8066016c0ed80cf11d63ef411a40cf82e2076c01980cf07123102067c1710066009c067831b01a3112449a40cf82e200cc06380d11bba1d641c4878319b22da46138fbd019e040c1578bb682e3076c019805b004e136c0f58009077a31ac5c28c3118d207a40b88c61089211cc49a8fbd084e07dc5d690a1182209b44f8417183d600246358033170a07a428c81db1862079c5a88337018a30440b887d116990cde01381eb00122d4422d837c83cf040c05e8433224d076e0ed81eb00122f9a067c3bd004e17cc2248473126a25fc2118019019e400c312837483b700cc0ed83890669076e019831b004e19841de80ab0366338c5b481db03ce33220edcb9f068a1f3c3d3853283670e24019c02709b2135c1ce803303b62cc419b8b11077a02ac59a8b0d087a06cc3d187a70f921fa41a284bb165e1a342248c8c83cf112424341db8006317c5f64033800600cc58d8c5f186900ce1ce8003004e00cc5988b25066e2c440f283bd166a37743ad87a9036614cc216843d165e2c342f98fb280670e7420681db172e079c01983f90f7d00ce16683ab1936481401941db806a000c0ed906d05cd076e001802718be076c5aa845b1879076e2068003073a317c5c584810eb61ea4207843d03b5103e1ce83f1081b000c6448c5f166d0e76001802703d60e7488f8c5f18a10e760f5802718da2c7a18dc38919b107ae16683bb18c9076e1de8c8680670efc66f4003863600cc1df800303b500ce207800303d6315c019840c83d707ac207837b0a3a328490287bf0f6e1d743d7843b00de0e745cf41eb8862000c0f541db83b631c2207c3ab0637000c19c837b0669000e00180270a560d441dd844d0635000e001840f07760b32207c003001300f419780268007000c0138c6500122d4422d840e8013002400192010f961ebc206c9c5175a31ac1c191b3163d00260018339085a103c00484330819103e001840f02e21f2c3d789c5175a10548b88b1e882b0e0c635440f81aa3044062837c881b0ef4634437d993200265a883bb0011000e001842f06fa0b341de8cd686fb000c217843706fa103c2068b9d0a49103e19b83bd1669103600483bd16c9000e00187a30e321f24900843a8007136426d8415081e103400184f106b914965ea8026882b1f2c3d7841508770dec4e2843116d2))) (q (q (ReplayFast.packedGroup 6 0x21c04685f30bea034a029c5270d3e1aa4009858b1131013e00280070a4e1a7c35480131f222fac116856911321dec2fa852f0386055c55d400780a6032402b8005009e187c31184d1000e004c7c8814f028e101c043808d075605840ae894511961ab4351857502a905864dd90910d860af47d181e712f90576268804f01920244002861f1f2244a43bd830b20e224cc02c8449091e2e4c2418c5f2375053e04880050c36188c0098f9107de0fdc043814f040a1e3c1308f1b07d21dc418587bc829f188c4a28ddb0196115c56f8590828f024400281171cf20e4c725845706161bca001c0030d1d050e0018804827b000c882411580063f72087c00302c103f60018722819f000c41c40ad80062002029c0ad0192015c002804f0c3e13440038f91076602443018013019e1dbc1f7900b124a31dc046863101962514499897d00b2115c15e80530ee226ec0a340cf8e0e3e8c8d4825f0a6a025c04c87e713762592056c005009e187c7c8805707662dfc48f879d0192001c30180cf015a24942038c77072618c40658e4a819f0014027861f1f22015c1d98b7f123e1e7406480070122180c0568c770c62032c4a2893312fa01f4224848f057a09544dd836d042a2e3c8c840ad927202b44c240cb8d5a1a8c0c740c980ae0014027861f0191015e00388d4809f001c46a8057009e03260488f91018b240c34d4057809e02440028f9100ae032414c80c48193004c30e874f03e607ec0e38b8e80af001400386112369013e0438007000a3e440278945027e051435686a3031e01b402b404f809e0244002821b144e1bd48da404f89a2001c04880051f2241fc1858c49063201f43848a270432013c8168fa312f902761348e8c80af07ec0fa86110511001e02b8005019213f4295809d000e05240674007813a05140a78013000a16dc2d98b0110923e4400386dd18f6032c37584c901fe03f403f8ebe819f2fa40098005012216ec7e2907f0b6e16cc58085af013a0ba40a78171187d03260098005012216ec7e2907f0b6e16cc58085af108e17cc5f4809d05d2053c0a48c3f06a205c204ec013000a02442dd8fc510923e4439b8945094a33bc4e44057a36a134437080051f221cdc09f814500ae16d4450806d2149015e39b8145027e02740fa805702b9027639b8145027e01b61f18b8e80af07d48dc807b08bd001e1ed83e0800b400426880050b2600141e28057013a3e4400281a11a2a001c7968be9099e287454691c3021d001e02b80050d1a04b449183bf0331001604e80070d820494185800500da3cb479d81d480db015c04e8a0f0d82235418582e90d1a04b45f488bf187e07a42334005813a0014360830b000e01b463981f280db015c0038f91024a1a340968fa31c7e39146dd8d711c46148c21f80ce80af01b404e8007000a004c02b86af027a050c35281f303f611942b083cd006e032426f8599010e08da02bc353022a001c00283bf00ae0ed41f2405783e607ec02b8f3c822b027408a81a197d641fa08ac1a1013a415c7c88115000e001400981db03d6074c61e81f083d715dc4928221144a2854511834b1435076e08a840683a7162c357813d02861a942de88d308c9068608a800503ae10b44928407078a089204ec4d1000e0014048809d0db216d40ed81a115023d620d0c09d000e16ec2d88f9110d23e8c0e985bb0b62101a04ec09109a2068404e81eb03ef3fac7aa41eb812206842c9809c83b71a043a541a189a2001c0028f8b037e25dc317830b112d02760038091000a3e4404e830b03423e8c00981db210e2cb48488ab1038600245dd808d0e91079e0e18ab10e9200220edc40703a7249471c41a1813a001c2688013024a216436841258e12239a04ec4d10c5e1b040038f9116b63e8c1df89231c71013e0b38fcd049d001e0e9830b03ce3cb40ed81a1029e283c08a804f024a0014346812d03d6133c04e84071e5a053c45f80a907b20f545d38491000d027679688bf08a602720f5cf2d075e0eec04e892507d20f945d388cc83cf06840e9814f022a049400281d7025a079c1dd89231b8238a46bc8b2311d22ec20f3c115024a00140eb81a103a6053c4918d1503b605d44bb830b06260ba40278013011a08941d58407099202a41ec80a322523114429891c83b706840e9830b0626013c7c886dd057a03fc1438d5303ab44a4465809a83a730940d0c4d1078a0454092800503ae34541df8923044906667148e811af20cec72c41158b261c2c35d8fe70bad014e0438b86809f014c02785931245014e02784d1000a0ad4092868d025a0efc591809d1cfa3a046e08d791ebe145401788731c51013e00281990cb6074c027805309a21c2400981e711ad014e49d87090342309417484fb009e21940e980910332196c0928f910d122a04556811506be1c82027c1d3000a0ad449d81db09f2309402781f5126e012402386dc809f0754029804f0db9076e0e98199024a1a3409690fd03b6111c0f4c923077602720edc35103a740040cc8ec30cb6001400981db09a2074c0f3c1c31145076e38481a1000a04947c884d1056a1c2414c81d7141e477c68a90fd0cfe085c17988c112461d442b28921173a01848e641d3941e092c12780a118650686340913e833327fc26889768107020c0a9c56103e9020e85291b902fe020c4aa41258c1a) (ReplayFast.packedGroup 6 0x53a0abc089077a0eec02a870f004e004c28290f51fa2175c33285ab141e0cb40eb865d1bd200d479c80f50a5a0584829814e81130224047809107560ef41dd805502ae05720b0c55f08f90576013870f0bae004c10f852d0f2637a4013870f0bae3e5400985051fd616ac376864b173a10940ae842d090a10742338b4f0df5057600984890abe10841a68f4a82af004c0138505077a3fac38785d70b561bb487a8089011e02441d583bb00aa05dc0ab86611492355c5ce916d09360d3458e4157a36a004c01385050e1e175c2d58177077a3fac37687c301220eec02a81571a22067425c8c550cc22c720abc013004e141438785d70b5605dc1de8feb0dda02240478091077601543a681570a9a26d425c89b282af19840378d5682a30974012414f9fd6175c7e286c7062e0bac1f34147803212b202ac40502ae006400b801300aa32643c780b880ab054402a866107760ef42028c5f23e2051c23984850bbe34240fa89e0828f1014013870f02d901560a7840523e200cc0a886590e1e051c1de83ab02ae015400c80170532009c0b086410bc218b41b78de32046300440c81750122002410d815c82eb0eec1de840502c247c40198c5f145607d425c86bc82c31c3c0a380270026188442d415d928a2e520abc0270e1e05565d985d682a310148f883bb18be00520a7c40508f1051e24585f30b5e365a023c04707d903d679c80f51e7a011c49440e3805e038a08cc3af1a51038e27b875b0e6a1d4c3e4845d074612c47994075806e3cf403a80e2822f38cc6dd8e45131635c207bc21f11b103b608c84e281bb01642c38ef681a7101425e40c99bda2e3a036c0351e72356c3f6806c816701f47f440a588061bfc02f82ad2156430a04ecefd17f902067a1858280ff1ad4028c5f5000a0144184858704ca1ab435181a500fe020430e8ada8103001402883090b0e01fc04e86ad1e4a17d41328bd9060a0b540408fd10516029204ec6b70c461802040c07f00a20b4c7a086ad000a0c2479285f50b0e09945ec830505aa1a8c315852b016619dc2df8de880ff001402883090b0e2f6435b80811dee02740649025235605c403f91b7033a278203fc00500a20c242c382d301922ab403f84f90bea09945ec828103a2357c0fd40c980fe187404e800500a20c242c380811dee17d4132830505a61adc35682e901920a0414689fd1eb201bc31c89b5116a05c43c08de88193187418485871dee17d4132830505a61adc35682e9033a0324065889d0c9207cc78c8171116903262c386e723122c0c124803502ea233a03fc09d010217d400280510612161c1328bd90d6e1ab435181a50c56118c4248bcd075601fc0d9409d929a02062fa800500a20c242c381a50c4602041d7803d0776115c5878c1a8103027431185f5000a0144184858704ca2f6435b86ad0d4606941e4807f010223144d88db481030e84040409d8c4617d400280510612161c1328bd905a606941d58643013a032a059c1f30506029204ecca9171e37a2028c0b3000a17d4133809d07560eec2c3822b0bea099c00c86ad0d462c2c02880c9050a32a46f440518d5a01443618fd1080d03262fa82671616098c07b8019018a0a54707864706ea37a2062c3cd03a102ce2fa826704c60b7c1408b9d03f5027600285f504ce161c187822b04c603dc00c82d5034a027429583af0c86032c4238007014b065c271409d800a17d41338587061e087c00f86b701da098c79680dd0d5a1a8c0d283c9013a02940658285051a07cc0b881d9135606a2052c5f504ce1adc1e480ed003e15ac1ee8db4813b1ab4351846310920d3a040c677070101e604b80b280cf004c3c94057801624b2003c2330a222032002cf910122001c02b806f00ce01e400283ef0c720a646db8933165100167c8800700de019c31c82c3000a027434080810c2102760338e791f22001c048806f00ce18e4161870900ae01e400280130c3a187c32c82b90102063c0dd86a1014a421c1b5821715de251404e40a580262184492408180f2015c8594079800e3e4403780670c720b0c00280570026218432c80cb1092101c60d406780ae001c048800500263e443be806705d20c2c03c808107de101c05088490ecd02864d5855681031df4174807900de26d405089ab1c7202042798ec1210e1ef2050c2e90026187430b8767109220342799179022e273203cc06f136a219446a85d922f216b41f789ab1d822732033cf91000a001c3be806f00ae024403389ab12fa01e2040c3ef1c8626d472085d903c1019e02b870900ce13446244067800e01bc7c880050efa26d430b80570e12004c30e885b0122272c4ed8b450db5015e003806f1f22015c03389ab078a104a033c00700de015c31c80050a4e1a7c35480130c3e185c32b8893077e02348c04057800e01bc0028f9105860f143308da680a735b46c182271ae5013e0a8873e800f0324002800701223e4402780530b260312029c61700ce07ca027c04f0192001c0488f910b260a641d985771206271a027c0c9000a001c35a86b30122004c1da84c9009e0284052877101be014c22780d2809f013c83f8005000e1ad435980910026093402b8845010103ee0f981fb00962252069c491013903260648005000e1ad402783bf01f503262c9800680af149c0098b930ee209346a9880d0382)) (q (ReplayFast.packedGroup 6 0x8409d814100761e3c0058a3d193202dc89280c107b223e41bb84d500ae43b415c87110cca00142f0402381aa449427a8a9113b22a2c4448966801f03d40078023009e0b0c01382b9029205040a5907b004204ec01d80a3185e05fa027c1490282052c007907b004204ec377814102760524007802102a62b0a013c70f004e29042ea86190c42019a011c149001e008401180870f1d008e0a481410296003c83d802100760fac0a490790185003e00780230292395a011c0e901ea008c27c806f06a20e1a011c141027603a41148023111e06740bd402381ea008c0078f95028204ec07482290076052c14c812901522494027412982fe2744127404f8596031c60981508047050409d80e900de003c07a803b025200142f086590cbe458415c8023009e17c423d838681d300ec0748b9d025e03d453d8386825f08a40168453005a03d4007803b224a050405b91610452052c27a8b8f124a02a43b48f9515c1003e01d9125045200ec51e80f5029200840a5813b028204bc00782c3057a00140b9849d21462e840df839f08bd04be1168149007600840a5812f0daa3f3a116c0f50452052c002817382e6248c7724001928a20b46b38cff1ac634dc68e80011a8d08a630685d882db05040a49077058503d60b68489012201640a4803b147a024409d822d05c6001401081410922198c32d8fcf01ea021c3a4817f05d60e946918229035108b60a48141045a0d1c3888490845b024407a803b147a0524010813b02821c7c24880870e9205fc0548991074a0cac8f8822921da0ae2114c2b503ea1da41208bf48147004c05181bc844b039c2b78d731216240417b88f2820b0a9c08242218d0e14e210dc00d15fd086637e89bc8367187c0d9401f803e097210bc705047904d60c18134842b201c149420596e20c52101c3ff110907c620b84b883171b9c45240038b86000a082c18b020907ae14c898c839b073484841e980de2d8c0d48d3083cf278c1b0407d80fa46120dec407018506e66df8cf9071237220d3c4850cd1068638885090692118c16b847682f72d140164151951e1dbc538412f95ba3c8424f412981ce001432040f78be62322071cd6912b5036630f84cb024903465af8a1c8187249401640ab91a201ba023c3bb007224ba01fc04d008d00de0618d0c805b39e4055803f1af203640168e81164611041e18e58805b00dc01680d100220cbc75340d9806e3072055c0ab1af200fe071803f132200b2055c0371a5639f457d80f71c5200b42398e7d006e34ac06c81031c723704055851910223a9c223848d0c9619848898e8081ef00b42398037084e111c75340d9806e34ac014802d01561ccc06c80bb1c5239f47538383088e2e9473340ab8eb200dc0948d2a805b00dc055802d1d02115c2168ac7044900b60558037005a37040718459025e35e2016ce770bc602ac21687530eb21f24016845908a235e473d80bd11621044738846b075a068473f402d8eb61ea4055842d006e34ac72c802d0a420d72055ce7701563a046e0852301ee35e40a887530eb21f2440881b882a303dc6bc8dc101563a0401b812f958e13da07bc0371a56370473e8b4d1cfa00dc69587531d461f2473b80ab006e2b1c6958dc100563a046338e2901ee39ec60c812f08ba39c434983ad1cfd03de6338e29006e2b1c6e083c1029a39fc72583930d2a451c0d340ab815603dc6bc81e714f6396207bc0371b8202ac07b8e7701aa10cc0f88150815703dc73b80ab1af210dc21981f11cb103de07b8d7914f6038a07bce77017a00dc695802901ee38e408180d90e661d64094ce7d169a370207bce771cfa03dc72c8dc10cc214ac8588e290bda00dc6958b4d0ea61f241e183af1cf622c473840f786b6038e753803787e6038c11280e31cb204a401b8d79085a11047408661091a00dc6bc80e31cb210dc73b84731b69038e01b911f01c60f0c59140e382520fcc01b8d791b82447c74084f70eae202c3a9875f0e3239f428c802f23ce37c429b80e3182e111c0bd84fb0a52399c73f8045037a290c135823301ee07a4325848d08d60da42a885811e8e0f3a071c3f3006e35e46e0911f1d0213dc3ac88110ea61f2473e85191cee038c0dc84511cf504a60f5911f1d02370429180371af238e473e84810c9e1d6440885311cee305c2948e7f025207c61e18e7a806f00dc0f88e81088a39641018435132239da101cdc100de111472c81d7036d07c6055832f03d739640f3c35b03ce171c1ad8eac83cf26dc0f38d7883d31fe43ac8811222614c44718e7683cf3a9c0f38dc11cb239e42d484371cee45146da41e79b6a150c56541e186e244ec49e41dba222039c6b841d98c5247ac22a41d584de02b20e9c2ff080d0746003824c815f25bc5d78a9902d229e40578b19020102be48b896f175e2a6431f8f8b0b7602bc54241c7942a288c480857f144903f604c80fc83671c2426041a9a3de47ca071ce771d0237040718d78834b198c38a41a190222d2c3054199864a0c841918ab282ef0bec7ff411d832a04720bac3fd2171002676d800882db024402c416181e643c20aec06f1a61055e1d4840682a338e46958d791cb2237473b414f811a021c0a8408998fa252a02ac089077601546f4408982ae02241de83bb00de0be47f180270e1e3f4401981d705f20ad45ce80f52326) (ReplayFast.packedGroup 6 0x48403380ff094a24940668aa709ce1fc43fa87431e1a04d2082c59513d1033630e8617024203fc033892503020854002861f000e1adc2528105027e3c8c0a28a831472288c1788a6713d60334392414581ae1c0c0a4413f924a035c0a28a831472292c56880cd0e4a0ca2066cf7f0f821f5c3ed8f93160a07f41b28ab505c2033454f8255009e2a5a082c61d0c2e03fc0338925042a035c003859f0d6e06644f3813f020a29da0ccc0d7028b1c0c053413f9472292c4f385b91902295439282b31efe3ebc4198165035e3c42090c6b70d4218440908709068504863508709031e1adc0a2861d027e118c30b80cd0426048411a80050d6e187c11286a10e12145c30884631c7a187c0028ad903320fbc20189711291066603c8d7c828b08d43508709031e18f431885170c22118c3598215000a180c1728199227229cc5688e3d02e621b40a2917f0e06100c82087ef033636746cd8d87040e170452e82c90159066e06b819b164d08d6002861f01cd08467cb84ea8243118c0c78121042204fa10dcf970ae5085630f800d029505460a881bc840f365425a850b0fe61f54221840b098a29920cdc93f12c212d48a84179934205e4530416d922a29dc55c819a80271834009414385ea050a094c61d02d900fe2168128802f005c01f4203802e086a0fbc60d1ed107c63068fea83cf0a6440941e380c2080a0c5c6df03150136571804d1dcd043e193827304ea043a0e7c403175222020d5c113095640ca072c39f01c9056e7008dbf1cca3494309911703550526420815b029101e62b781d9168e020c3838078806f2d9c01b41bb861a26220c2c3a70d86101a0a3c60d028d02362d08f4c8027004c0464151802605420b6c01302d9053e009814e82ab004c42140e5802603920a9c0131601051e0098860828b004c2c4413f8026213a091c013109103fe009884681f3004c42240c580261252012c013004902de009850e8153088c0a98582813b06ec506839b14150236387885a810f0eec8e340519c5a39d405b8e86808f011c571403d8a56115c315402780be02a2006c63b0c1a07dc013806f0c1a1aac351860d00a2021c46d80270e1600f400a80c5039e003400b90f5052500f6009860d007a0eec0f3904a810f02342258086811b009c0374087804e021c15f870b0d9e236c306809d09f2188c0468737157a1a045e88373028e270a046c70b0d9e1834028808c813b021c38586cf11b6009c306823700a21804046c2bf13862f42013c60d11aa021c38586cf002618344f18229077615b48f88da903e9006600880190b0e03e401340878c1a0154019820723bd007604682b101fe021c3248013003a29240c2801d0026023415880ff010e19245248983004a0db40aa8228803b0ad41148491099a024404682b101fe021c202809d00b601b462f8b9d23ce001442e8b590c1a118451f8a7d1556007448d409d856202740a2813f237619240918214813b0a64247849100b218343b884c71fd6027400284c316821b1c4a281e282ab004c32480550dd229242f78efd18be07d2043c087032e01ea05cc229080a123c248806f0172123c235853f1e7618cc807841b046a38d42ff8d4b03e2250c15689be817318345e987130c9201bc19e8feb1bd205542ac8473138602e484682d481533af43fa8f0d0151092630690f4801337a475680091b4d0916122891c848f179c2f480ac848b11cc55f423f8cd6049426588ac81030204413423d82020a7c52742378c1a1aaa0c2cac1045105e60c282ed1dfd050e33a8178819f025c06781430eea09c441942359aa23b541c48b06845b0c3c3068230837f11a40df846683d70a6c37391730a7a07aa110c2990edd08160738d7103b32a6c54741c9840a28ba0dfc485169d06ee2498fad073612ac4c941b592da33944b1412b844204aa053c061014d06b628f81ac82ff025c435417b8e0641620b9c99d127e0a744cc410f821e1dcc11f416d909206ea0b0c30d1371054e7a981ac82a32124065414b951e2a444878ad512cd05260c89062828318d41528652814f06441ff8eb9014e227a09dc6c50d9a1732097c4050bf9013602688a882531a340ec411f92da0a8452a411d87f63d6a075c14901d503d6491802c8003000408e40ed9e1a1fd443a40e99ef6061425581b481bf003400b81c91095030e8d1802080eb2e7403a40858e2247d201fc085230600fa05bc71b187102a684490c2814f057c7dc40a391760402041c8e5146d015e201828f02be21aa027c5030d960582013c01301d9008e78680b0804325b449f84b712e5003e20285fd03e9002e01180010016050409d856103de003c07a8149004200ec04380df016e009c02782bd15521da48c6404f828204ec005856102920084043803b01be44940118001000a07bc00780f502960ad4041811f18dd009e0a0813b0016021c011800103de003c02a82bd214a101422f4023810e03d4007800b0002052483c8141068e1b5c15b814b000a04ec2b083ef004200ec06f83bb224a11fc14c8022801704ec0a0803b1302002a011c6290045002e0fa80018002002c0b640018016021c0a0813b001e0524010803b0122000415f84070e9a029c0bf4001829603d409d8091001e0efc0a4812d007628f40378407000220dc1e89090801703d4007806f232e021c00780f50292)))) (q (q (q (ReplayFast.packedGroup 6 0x101400c83bd002a112c2488de900b20154006800f08e6270c23388bd180200044434049802a08a42258049009708a402a800f05860052024c055001e41dc03982bf077a02e200ac229089604bc00a401d92e6246c02f89ec801f08a400783bb003a015462f856c803b08a402a82490c1a003c01a80d31e72009417c8c5f077a012c0248545010e0eec1d5848f1666120c06484490a5a02dc0338395003a0334049401d8452015400e82bc810f08a462f808681a72e7400740cd832e0eac09583e2801f08a41dd800f0451032620c848e8157004c17e409580de3482040ce330156348203bc963010201dc4858963012a29e40118a7d0dee097c53b407780ee29ba05ac5510dfa02d440e882f0f7502d639787410652057c8544077812a29e408085511216258c200807700c228d452889bb02b9025605a8095045102d64b18081921601840404095880a29ba040ca7701021bc43ee84ed0fea3c347ad890a8103242c37f86f90202008c53e407980460402027c0070e123ca2011c005009e039c019860d0046001c384888300f2001c3848af71f2a125c47040798e12001c0198b211629013e0198078804700cc0118005009e01e63068276809f0764503402380660184380801305d20ffc824803300c2001447a8023028e013a011c60d07fe01840038299024a129401184e680c70ffc81d404f9c7a0ad40bd8a78808b001c457403380260ba438480050066011403c804f133a41244d3404f8e1201e43068007043e001456b84a51282004c174804f122a29dc41f879d06660a6462d8ad8809f139c43787f512163c347b99032808b0114026c2b70c1a001c11f4045801a248c00983050066001430682e9000e1a3402689a7122a22ac4538a6713ce2a9c0c1811100c615543e681330162035439487250e4e1cb43d987650f0a1d0c40d838f071a04e409d803103f2209c16882cf01021e8c10080bb03da011438b404d800a004c17480070e12013448b88f30e06220c8068912809b00140c8804d131226a4031804e809b064400982e9000e1c240d5804d0fea3c34058806311062792026c0070e1205d42738aa1094a3d42019c0050e1201340198a23120226544168079030e0034512804fa172008e01187f480670014306801305d2001c384830f009e269c48a8a7713ce018c03c8033094a1ae433f8a9f095e2a3c242896d15d6042c54b407987de248c36481de8067013c30680070e1200cc4418a9e8067013c4f380130612299c1878a77122a00144d389410c1a0ba4003807900661a9c04a850d1e1a1e6c42b8124812b29dc00982e91506025456787051b490256384900680f3245403187df0fc63c343c6850d0fc21d145419095147100ce02789e700260c3c48a80630612299c53b8005134e25041748499072200cc3c587850e5a1e5428680b5203a2a0c04a80d3154d00ce0098309009e299c24c8391000e18348ef8005134e04444f3830f14ee24544a082e90e121d140fe807915061434019872680f3279c53b891504a200b451c859b080a2a9a027c013061e00144a083090c1a0ba4003868d00f2013c8ef84a513e61bc452e84e702221fc4019c743026e132c019404f8cfe013c255811313e61bc4819407985d2095c1aa88f2809f244c1aa8a74809b0134003860d00f2049415a87090d7219fc027800d1e46001400982e9019214b4066815503de37a2066c92305323c1c0da8941019a12140b690b919ca25d448540cd9182039c3b685de8193003404fc3bb01e901e6027800d00261c2435386890bf218f40f980791562055c0b58db480f317e423180fa809f18340038a0f001a3c8c00280130996248c0a6802d080e0edc2dd83d700f224aa026c0050c1a004c1748a2312020ffc0269049143501364ca801305d2001c0068305056e289450c81250e060444252829101b24442023c0d71f8500ce0ec9049168d004e003860d0ffe1b040f88923077a00b2003c00700261834019804f0cfe3e64023865902a1011e02680471875013e023804d1876187c30b804f209600442148013000e011c11a804d042a0adc0d48d6119e1013e0098047046a013a023c007008e1d9c3308cc2808f00cc30e861701fe06f2003c60d009a011c33081fb136a08d400986170c3a187c0028709013e1afc28b807f000e02240f58d70813f0134023866103f626d411a861f000a1a8c3408823011235ca023c61d0c3e0d44023404f96da0852026c04d009e145c33f86570cc2185c30f8b9d149a10a4064404f8c2e187407f8067080e1b84026911f013e36d2026c61d0c3e0d8c023c0050c3e039c10a8b6d0027185c30e8013008e013c35086b70e120edc2038123031e145c31e804c813f1c240938cb70ace04a2023c04f0d421adc384809f031e145c5028567008d027e02786b7042a185c30e861f000a001c0738d7315e6085400288e50c3e15bc2b18a9a809f185c30e812100ce001c07f859f094a0014027893f11de25bc4ae89650306025c1fd896d0e062f0c0bf83830f89013e30b861d0242019c0038005009e26a44cb89a7000a158c479404f8c2e18740908067000e03fc2cf86e7094a085430180d70302033448b890d120a0c9c04f8925122a139c38187f30fde1f143ec87d50fb60d942218409098a244c4ab804f01de120c48840cd8302085406b86170c3a) (ReplayFast.packedGroup 6 0x9a025c0a712c100c60038882803300443458972802f3ae44b9401180a200c414c804d00322a0c0188059122a25b400880170202028c0b484011471005e02c803105321a0c55586f700da269c034891521c2019438881670602299c33a811100a6295400b80f114722ab40fe811b0f121e2c39d87d90e8e012c5478b09034e018454b837118fe18dc23780cd02164394083405380b224540b4834907ea28e412981af0b4e3174606401192da00c414c89e71d663bcc4b6803113ce3acc01e8aab023e18fc388891500be01b44d3806900322a0c14c801514ce2e6433a811100a6025c51c85bb155a080c1a4806f034212b479682db19e2004407284bf03b1014e0298c8080db254c0184069922a06244b64053822a1c9200cc3cb003100c6029803100dd014e029803100b2279c2aa8d308063014c02c8015122a00c43b58076806300c402c8015122a0adc4b680b502010136026896c806300c46908053922a01844b6403180da00c4842807512da26e4026403180da01a402d80811ae238f4018805280db040402c8015122a02d44b6406980da10b4034406d885a23f2034c96d040a307c026405380662aac02d808100b2229c45589150c1a2a3c2428a9712da01bc50480f303ae1ce43eb835b0a261bdc0db835d113637546eb8b7d0f460d942a485c10af21ff4123846c809b0134028c0091445013648a807700b21c140268a8714a9013603b804d00a2048451c4051922a016400a807705560404011806103121f84786879b20320244578404d922a279c573805f0129012e162868d134e2e64024c11104f100fe1748012807b0c3c009402f885a039c325803f0ade47ac54d8651085a039c346802e806b258406b899a805f04042a880ef007e015200bc5a7012e0c9c08780ce801318340048945005e00d410f80690032005c2dd83de805f002400781050776251c11381b880130124095802f0012087c21680eb1a2a05c4174806d020a2f844fb8de9087a11cc3aa83ab01ed00be10f8009085a03ac08283bd07762db2004c21f19ba0124025821f03fe01b40dc89f70012012c007802f036e045c01e8d248097087c036800f005e04140248da7037237a4111801907ae03540c5818f0732270470d4009843e01b400481050776369a004c105043e01b4025804d0cc200bc45e8c6d043e00246f48bd9063e3b6c65488670ba20cf403d84e1024d012e0268661005e22f43138c6d043e01bc3be82bf020a0cfc19e804b001237a42fb8bd9063a0784654837905b901360288c6d009a222a028c29903fe003c017804d01f615f447f895915aa284a026c21f00da07ea01ec103016d00be01e88ef000a24fc0c180670c1a04ac017896d039e42e42b180990fde1fd43fd895d12ca1e1478688170f3e16ec84880b1182a06bc0d48077009a05a43428101179e1544178813b0b9d00f6002803d01ce01446be856f03b22b540774051825200f6095860d001e001410f807d006602cc30d8f27007a11245ec8ac5171e2f84028822700a636fc6e180bd0261014610f80050066186c01e812b17b2183406e8b8f17c2003c4a3805101f23f1470e8e1b07124732028c449006610b400786ad00fe032c00c848f079611d4028816f03ea030206ec3ab020902ce03e8033000a087c06e80491abe123c1228de880fb1834002821f1bb602cc03e8da682570ef4082412980661242029c2e900a5049e556801882470e7c01c41219376006208cc0051235041600a802c8173277405c8177131100060008104821700040c240ff8002052a07dc00113d103d60008a2481df00044d740d580020692069c001038d02be00080ae819b00040ab40c98002074a063c00110a103060008b62817300045a240b780023e9a055c001129102a60008af481430004121409f800226a204ec00114ad024e0008a68810f000451d407380022a12038c001122d019e000896e80b30004553405580022aba025c00103ea07a2024c001013d00ae69a86931a5d002e01d830f0016001c014c06f0091002e01d822f001e0c3c189822b0d1a01bc014866f235a03040f3800b058634846dd8e11118e00ac054400b807600a4265866f018e01bc117800f085a087c32581a919f234bc69a8b8310aa04640054029800200ec117800f061e08ac346821f005206cc04f864b085a132c0df86fa805301bc4d582c31a4235c46dd8e11118e00a4054403b80de00ec009804980920b0c4da404980022d1416180a08077183426587371fb2186c311823100261a0c7c791af0d0a0afc0b3867d22ba068c12740398002101a017c00116a5006600081bc802b0004491400b801e146c3018d251cbe396c01586930bc6056c3098e33104a1d7400581ac801f3a6c00a8d33001e3a4479f8e6f088a0dec731400b801600ec10f8cdd00e2251200ac0150032398a00ac3891d35003e00a800f1a66006674d838b077600b200ac00f0ae23a6a007ce9100de075c6c18e9b1b9600bc00787ab0eba1fe2007c0150776003a00ace9b005a003c01c837f1cdd003e0008e631b063a6c1c483f11a6610b421b838506f63a240168e6f228a2e44203400d85d202aa000c00f00de112c6d3822908960034007800102c60ef41d58405009606540f884a11bd22f848f8819d0139000600a822900aa003c15f822900aa123c024804b0f42)) (q (ReplayFast.packedGroup 6 0xa944e781af135a180c0fb854a809300bc00884a50966129c025804f009202444d6404f8096004425384b3005e00043068077012223cc4d689a506b219fc027879880970044259802f001226540028a2880933f4c33f80051349009e0088027096600bc0008563023223ca013c001005e004401380351886024447940478f8e040201ac0110002005403b819323f61fbc7bf883b05320024480806716d5009e11980350202009c0008015006a040400884e50fea205c10c87ef1efe00bc306804711e626247c981fd00ce08c414c82e9061e13a44d640478002005401a8101002213943fa881704321fbc7bf860d061a419c0ca88fb11de24c420f818d05320ac448d8efb120d00d6000802f00221c0c00a8009006a2404479830d02c223bc032821d0532241c0d48d54806b000462180108067004c01e8311132900be0008015001200440c384b523f61fbc7bf802f020200d411985a7008e01240198007007a31e4480883303620adc02a4049806a00440008049002a12d410d40498092004425a8187000200548fd87f10e8604b4216804b1235012600884b5005e040401a804700020024024890106020194477804d8b3a23ea024c011096a00d400081870e55011e0088187000200548fd812d00ee29ac17480131f2e2e2201ac011030e000400a84b523f61fec3cf8049006a3d9c03b4035809200d40048901005e0404096842d0022000438181db12b60adc086805f139500d60268049005e04040088001002a12d4381803d14b200d415982b7008e035c0868a470212007417a8a4e808f004400a8973178a258201ac12d085a00bc080804d01ce296401e80490022061c0008015096a47ec3f88743198635c41748035206a011a026c02f020200440c38001002a12d48fd87f10e8610b40048a15120a00f40268a3e80930a640298055009201dc01781010022061c0008015096a47ec3fd879f025a01646118bef03ba015c14e805b003a454c52d405980ee2fbc48d40498532015401781010022061c0008015096a47ec3f88743025a10b402c8a5919860ba40238049009724242b78e6c808f29b40238972809301240b4802f02020a6402c8cc305d2296400881870002005425a91fb0fde1e14381804b02b2257c4b08965064a044433a90ef0b4a0752025c05914b200440008015025a1c0c55681fd1e6200d40254049805e040414c805919860ba452c805500da01244f6406d80de05f2024c011030e000400a84b523f61fc43a1894b0092276a02cc29900b20ba40048901002205644ad4059805e330c0804055805e040400881870002005425a91fb0fde1f6c004860d00261c240198007006219a402a803d060a288450f883514310156017810100260ba400881870002005425a91fb0ff61e7c85a807680a700bc0808011030e000400a84b523f61fec3cf8009142a014c01e801300ee0ba485a4053920a002450a802f020200440c38001002a12d48fd87f10e8610b451f91fd00ee013602689d700a6017c4ae40538002004425a890500ae2572026c12d00ca0c040418e6d146500be00881870002005425a91fb0ff61e7c0178077216a0ba4026805900aa014c14c864b0fde3dfc306823103fa1f9c2d3909f047500be026805900aa014c14c8011030e000400a84b523f61fbc7bf812d0d0601b4033802f147d019e2d3817f123220ca026c05900aa014c14c804d0022061c0008015096a47ec3f8882100e201dc341806680e30134000805500b2014c09089070022192c30684711b2a08f4174873c80db0004341802f1235019e0b48a5914b6050c527405980a6192c02c88fb1d6623ba02cc0110002005425a806900b2019c2a786090ca101a62a385a3178d016600881870002005425a91fb00a6015402c87f1104204b40a180b913b629647cb89d680cf00440c38001002a12d48fd805300b221fc43d864b0012019c060865080cf12d4302864f0bb602345e340598022192c3fa8817000200540048eb30aa6079436986510b46168430386050c12218c42f8f4c80ab014c0268011030e000400a84b523f61fd440b8009120222444468a1700aa272c2a981e50da619442d185a10c0e31d202ac0090c96009c0b48cee80a700440008187058d013600881870002005425a91fb0fe620a40968703009a014c02c805119960a6402a4059800200440c38015096a47ec3f98829025a10b431a826b0c96039c15182bf0caa35c42a9808880ab000400a80110d064314017897280a700440c38001002a12d48fd87f31052014400880010e06002484d895a80a31544000404d802201dc14f8596804f0004004855101a5000600a800901ea0044028807700020c3c02980548003014403b801100e2002407a860d0002040437f80270462019c0fe8ebd0fde01640d7804d013e24c4002829903c60152026c071032201340438a5902d24244049809d00e60c8c08880f101f90136026807080b33af43f78f7f00e2434404e8169010e025c11c4027802200040808071004e019a000c05100ee01c400480f500ca00f407d806700be01bc6918001012e021c52c8b3d018d0006008805100ee002407a803d00aa019c0328071032203b4000405386020c340498bc5013d01460338011152603ec3b78707066201c414c80ab015e021c026c0970d15009e07d81910152) (ReplayFast.packedGroup 6 0x1600380170002183400891bd10f2002c00b8005000201dc01380110e0618341d881790532048406c823d1012012a00bc60d000201dc003800b001e0024008835908e20ba434c81210462296c104829d0bf5002e00080770012129400881910e0600a400b812d23fa12ac011800b154a174c54490250d3a11c200bc029004601dc000800900221c0c00a8031007212a44f6803507621e743fb80168073002403b801113ca1b8c01ac2a7224100c603b80310016004449f82a70dc500c6003830700ee00c40278077000211c40084031802a1dbc008400d804e0004008860d23fa12ac54a80451519002e00880b913d90026306800700220004004807718460ba47c487fb0f3e0034005873d00ee000417782170bf500260058009002a00c401a87110c7e0d2415983f5005a19b43cb8039024e03242dd82da806b001c52c800b001a00d40488926806b04040038a59001600440008f890fe21d0c0c880a512e625843f58091127d00c601380fe8017003400380270002004400589e1006200f408080a512cd00c60138001002a004403b8871184600fc154400b800e002c006c1210013001c013860d0012294c0068a5b006200f434182bf00670c3c7c78167235e3f6433d8623105500c6004801100023e243fd879f001a296c0028999000e183403b8c2310120ba439e8a4e801b00240068999005f0244003400d80220004004800723fa01dc52c806b149d00260088001002a002403b8c2310760ba414e829f0202004c17480070c1a08c410485fa8013001c004800d005e00f415f8682805f00440008f890fea3c340c8802f1512007408e402f8002001c52c8a6d00223e243f787db039a0e4424c839f154900360038009192e296400880011f121fbc3ed87f5032200344cd802f133e07341c8839f09322692017cf0d0aba0472006c009000e296400880011f121fd478687ef0fb6005400689db005e297c04c8c8112c100be0e68391073e40ac532400d9f121fc43a181910fd5000e00190d08013001c52c801100023e243f887430fe61dfc0c88027002a0034004802f02021c447918b3d21c203fc15b81671612069c0188637153a268c3728a628063001c52c8011032200047c487f30efe1fc43a1800d001200bc0808f23167a009c07f82b721c2059c3888b09034e00c454e89a300d6298a018c01100023e243f9877f001a001c52c81910fe21d0c004802f02023c8c59e806505d200c4078827f0fb200542c7803314da2b344d64033817e00440008f890fe220843f987b30fde009c38180150066266c87d813d00c2227c2bd85c100860e3a019c011032200043818062806300440008f890fe21d0c0c8896112e61fac49f402f8382001c00a80110c1a43440178195061a24c45da82310532082c120827d011603144b4402f802a009c32588b9000e29645e781c30c1a2f7c3f588b7061e1c34116820d02a61b041e186148013003400880011f121fbc0048f17020100261928015002218d48688008801b06bc78b81af064a00440008f890fde08cc0138015020218d40018009800e424452c802700220004381860d12c2259c4b285a5027a02b44b98679061e152c8c5896a800718d41928f890fe220843f988290efe1cec3f78703054a09ec5168a470282426c2f280bb00ba153c02087630ec21cd4408877901b6184c12d80031781001e004890112b601840048001002224044ad802f020202944e5800d000e01dc00a817f13f205a450a402f801200444808001001a0054381802f132a001c03b895b032200c481e806480630024008890100020034029402f800e01dc0048011120200040068f890fea3c3400a8195005d0036006800700ee065400880091202000400a803120821fd4786802fa1c200ba018c00912b6240400080150202026c0188299016900c6006800700ee009c0048a1d18060e5c26186d51f3900360048011132a03842558a210012183400380770e1a00c40808027143a13043018901000200440288650800f009c0048a1d002a1834198869b001a001c0e480e0800f00540088221001a129419880010012240400a869b12b60044306800706b211c42b1907505d6285431f80df029d0036008800912b60cc40008901002a1a6c01a8a15107641d431f829901be308c0068005029e0baa003c0070249009e0048033004e004402480011202014e7c487f51e1a0054017c82d0161009e0048033120200bc4ca8049085a0004008802705d2308c03b8311189a0c0c51480d11fc22862013c009004e00cc50a802f132a00440298077189a3e440b481011452038c50b4053802201240008009006624047c487fb0f3e0cc461183b119da040400982eb12b641d431f8009004e00cc50a829901be00bc0a7899480670244019404f85de0a9c2fd4033809200440008015006601dc0c991fb0ff61e7c013802f11e6265c61183b105d2012c00981dd02e6085c090898880970404154829f131204844cc403380220124000802f012223cc7c487f51e1a0054019855d016100ce048802f004e265c52c899b0012012c0808033135a19d4008893f009200044798f890fe61f6439d819100ca05a415b82e913323e84078860306ae10e42c780851345012e008802f012224fc024800111e63e243f98829004e265c00a80a5131205a44cc8bdf1ad2))) (q (q (ReplayFast.packedGroup 5 0x4008800300ee00248fe8005147e025c00b4009805e0022005c00300ee004400380270002002c54a91fd101d002e0008005004e28dc2d380110322011c0018077000e009c00080110026024417489a1001a308a001c007001e0c3c0058003012e000400880178e06005400c400f800e000c00080110c1a08c40fe8f9310ee1dca001c00b000a001c00080150022183451f803d061e04044ae80a51d7a275c3f982c1105228c40018141094a22ca005c0110002003c017887d0002003c005801103221c0c7478988801f0014003800f0122265a007c00b002212dc00289d7000200444ae805f16f1002e0028007002200040058101167a0194180800f132e01ac519400f8016040415b8007167a1a3400880010e06005400787f71f123ae4010400f8b4e1dcc84f88328017000400a8011001e3af43f887430fde3dfc0058007218a24c400281910c1a002425b806714621fac519830104620d0c10786d7038a007c0478024801f001c00589310d1a0014000801112ba00847c487ef1efe019a005c0070d1a0004008860d0562002c4af800f0c6a005c3f78f890122008200bc001000a25742d38327002206443818015015a1a44108400b800e002c04880088017000400884b70802000e00280270002005400880031461002600280010022158c4cb4005800a005c0058299000e0c3c0048091002200043818022801700140038017061e002430684a50122002c00a8011003626b42558aa5003a05a40148a5b020243144b9401d800a001c00b830f003600240088091000227b400e8101014a25ca00ec015005a27b400889ad09562a9400584a50e2201bc010801d1eea34840b282a114b6128c0918036803700140038017061e002430684a50122002c00884b7003606ec007803102021c4403780210aba3dd4690802b02ce0a843108619133207440d1853a8063002400380050002004425b8017003606ec1878091014a008200dc60d000e002425280050122006c00884b7002e0c3c005801502d226640148101218a0082014d0e102c6059c7b78b091e9220aa00bc009000a18340038091001629640008015002208c40fe80170d06330c1a08021020206bc05290d113de05a452d84b717bd002e2528007004e00444d084ab096e2a340058a94802f0a643068007000a08c400484a50122005c39b85bb0142008401481010002005405a40298c1a001c11881fd14b20054032819d13dd005e14c8007000a0024048801100021c0c00b803d004746840104017800e18340028231041a0024252801700661b042a582bf0396054a00bc1010532001c004809101860042005c67f1fa5) (ReplayFast.packedGroup 3 0x244c255811311be21043f987ef0fe21fd43bf88290e86205c2698069001a241419385a70432172c47d82c111de241c31a827b0282067c056400d80ee001c001800b1236009c487860d0066001c1878027000600ec487400b8022000c01788f3000e00545e2890914b2002648280010b4e000c01788f30022001408081870f8d00160088003005e23cc0038001002a001448d8bc5121223bc004807714b20c04032804d1209002600a817700210016001802f11e6009c4878007002a0044306803d002606cc03b82e9122603a42694003800a000c03c80050016000c03b8001002218342a884710ca20ba43018fd8800b)) (q (ReplayFast.packedGroup 1 0xcc40028003002a0044003876f1f460aa409088fa800f000c0044001800a0404001802f11e6009c487884d000e00440008703002a01dc005891b11ee) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25427 : (runProg 6 (evenMask 217) (s25427,get4 s25427 0) p25427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h72 h76 h82 h88 h90 h100 h102 h112 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25427 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3771,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,(R Z5294 u112 112),Z1031,Z1031⟩,⟨(R u36 Z2049 36),(R (R Z6394 u24 24) u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2961,(R Z7350 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),Z4202,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R (R Z5561 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2240,Z6579,Z2240,Z2240⟩,⟨(R u127 Z3154 127),(R (R Z7551 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,(R (R (R Z4785 u26 26) u72 72) u90 90),Z567,Z567⟩,⟨Z1528,(R Z5870 u112 112),Z1528,Z1528⟩,⟨(R u113 Z2530 113),(R Z6760 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z759 15),(R Z5050 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1825 36),(R Z6191 u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2776 u38 38),(R (R (R Z7092 u24 24) u88 88) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1081,(R (R Z5335 u26 26) u90 90),Z1081,Z1081⟩,⟨Z2121,(R Z6432 u44 44),Z2121,Z2121⟩,⟨Z3005,Z7442,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4374 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1402,(R (R Z5578 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2345,(R Z6619 u116 116),Z2345,Z2345⟩,⟨Z3209,Z7584,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4855 u72 72) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5992,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5108 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),(R (R Z6224 u82 82) u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2808 63),Z7169,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,Z5436,Z1167,Z1167⟩,⟨Z2156,(R Z6483 u116 116),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R (R (R Z7509 u24 24) u88 88) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4482,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1445 u76 76),(R Z5702 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2380,Z6652,Z2380,Z2380⟩,⟨Z3228,Z7737,Z3228,Z3228⟩⟩,⟨⟨(R u70 Z708 70),(R Z4910 u76 76),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1653 u88 88),(R Z6104 u82 82),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2635 113),Z6829,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3439⟩,⟨⟨Z949,Z5186,Z949,Z949⟩,⟨(R u102 Z1967 102),Z6302,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2860,(R (R (R Z7208 u24 24) u82 82) u88 88),Z2860,Z2860⟩,Z3680⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z4066 u26 26) u76 76) u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1282 u90 90),(R (R Z5525 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2183,Z6547,Z2183,Z2183⟩,⟨Z3113,(R (R (R Z7528 u24 24) u88 88) u116 116),Z3113,Z3113⟩⟩,⟨⟨Z503,(R Z4694 u112 112),Z503,Z503⟩,⟨Z1495,Z5836,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6688 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7791 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1757 102),(R Z6151 u44 44),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2707 49),(R Z6869 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3503⟩,⟨⟨Z979,(R (R Z5228 u26 26) u90 90),Z979,Z979⟩,⟨Z2019,(R (R Z6358 u24 24) u88 88),Z2019,Z2019⟩,⟨Z2912,(R (R (R Z7284 u44 44) u82 82) u116 116),Z2912,Z2912⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,Z5302,Z1051,Z1051⟩,⟨Z2083,(R (R Z6399 u24 24) u88 88),Z2083,Z2083⟩,⟨Z2979,(R (R Z7389 u44 44) u116 116),Z2979,Z2979⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z4242,(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1376,(R (R Z5565 u26 26) u90 90),Z1376,Z1376⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6591 u116 116),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3166 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4814 u26 26) u72 72) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1535,(R Z5942 u116 116),Z1535,Z1535⟩,⟨(R u113 Z2536 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z763 15),(R (R Z5059 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1834 36),(R Z6198 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2783,Z7131,Z2783,Z2783⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z5339 u26 26) u90 90),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2134,(R Z6440 u116 116),Z2134,Z2134⟩,⟨(R Z3014 u90 90),(R (R Z7494 u24 24) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4406 u26 26) u90 90) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1412,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1412,Z1412⟩,⟨Z2351,Z6624,Z2351,Z2351⟩,⟨Z3214,(R (R Z7679 u44 44) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z660 79),(R Z4882 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5999,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3394⟩,⟨⟨Z887,(R (R Z5112 u26 26) u90 90),Z887,Z887⟩,⟨(R u102 Z1952 102),Z6244,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2826 63),(R Z7176 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3986 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1176 u88 88),Z5463,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2165,Z6512,Z2165,Z2165⟩,⟨(R u127 Z3063 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4498 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1454,Z5729,Z1454,Z1454⟩,⟨Z2384,(R Z6663 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R Z7754 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4921 u76 76),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1657 u88 88),(R (R Z6114 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2653 36),(R Z6836 u116 116),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3458⟩,⟨⟨Z960,Z5192,Z960,Z960⟩,⟨(R u102 Z1971 102),Z6326,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2882 u24 24),(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3697⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4126,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1287,(R (R Z5529 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2188,Z6555,Z2188,Z2188⟩,⟨Z3120,(R (R (R Z7534 u24 24) u44 44) u88 88),Z3120,Z3120⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4726,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1500,Z5846,Z1500,Z1500⟩,⟨(R Z2477 u44 44),(R Z6703 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3258 127),(R Z7826 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,(R Z6159 u116 116),Z1791,Z1791⟩,⟨(R u113 Z2733 113),(R Z6878 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3524⟩,⟨⟨Z986,(R (R Z5232 u26 26) u90 90),Z986,Z986⟩,⟨Z2027,(R (R Z6364 u24 24) u88 88),Z2027,Z2027⟩,⟨(R u49 Z2929 49),(R Z7304 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,(R Z5308 u112 112),Z1058,Z1058⟩,⟨Z2107,Z6411,Z2107,Z2107⟩,⟨(R Z2989 u26 26),(R (R Z7399 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R (R Z4259 u26 26) u90 90),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1389,(R (R Z5569 u26 26) u90 90),Z1389,Z1389⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6600,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3185,(R (R (R Z7559 u24 24) u44 44) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1542,(R Z5963 u82 82),Z1542,Z1542⟩,⟨Z2541,Z6775,Z2541,Z2541⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z767 15),(R Z5069 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z6208 u82 82),Z1871,Z1871⟩,⟨Z2792,Z7144,Z2792,Z2792⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5418 u26 26) u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2142,Z6455,Z2142,Z2142⟩,⟨Z3018,(R (R Z7501 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R (R Z4416 u26 26) u90 90),(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨Z1425,(R (R Z5586 u26 26) u90 90),Z1425,Z1425⟩,⟨Z2358,Z6632,Z2358,Z2358⟩,⟨Z3219,(R Z7694 u116 116),Z3219,Z3219⟩⟩,⟨⟨Z690,(R (R Z4890 u72 72) u112 112),Z690,Z690⟩,⟨Z1606,(R Z6011 u44 44),Z1606,Z1606⟩,⟨(R u49 Z2595 49),(R (R (R Z6803 u24 24) u88 88) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3412⟩,⟨⟨Z922,(R Z5144 u112 112),Z922,Z922⟩,⟨(R u102 Z1958 102),Z6260,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2841 127),(R (R Z7185 u82 82) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4002 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R (R Z5510 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2173,Z6535,Z2173,Z2173⟩,⟨(R Z3092 u44 44),(R (R (R Z7519 u24 24) u88 88) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4538 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,Z5818,Z1471,Z1471⟩,⟨(R u102 Z2394 102),Z6668,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3241 63),(R (R Z7760 u44 44) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z720,(R Z4929 u76 76),Z720,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6131,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2664 36),Z6844,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3467⟩,⟨⟨Z966,Z5202,Z966,Z966⟩,⟨Z2002,Z6335,Z2002,Z2002⟩,⟨Z2888,(R Z7229 u82 82),Z2888,Z2888⟩,Z3704⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4146,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1349,(R (R Z5535 u26 26) u90 90),Z1349,Z1349⟩,⟨(R Z2214 u44 44),Z6563,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,(R (R Z7539 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1508,(R Z5857 u112 112),Z1508,Z1508⟩,⟨(R u49 Z2511 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R (R Z7843 u44 44) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1813 u100 100),Z6164,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2744 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3540⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z5241,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u36 Z2035 36),(R (R Z6374 u24 24) u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2943 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R (R Z5328 u26 26) u90 90),Z1072,Z1072⟩,⟨Z2112,Z6426,Z2112,Z2112⟩,⟨Z2994,(R (R (R Z7406 u24 24) u44 44) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z309 15),Z4294,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R (R Z5574 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2319,(R Z6610 u44 44),Z2319,Z2319⟩,⟨Z3197,(R (R Z7563 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1549 u90 90),Z5978,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2545 49),Z6782,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5102 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z6216 u44 44) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),Z7162,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1150 u24 24),(R (R (R Z5427 u26 26) u90 90) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2146,Z6462,Z2146,Z2146⟩,⟨(R u127 Z3045 127),(R (R Z7505 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,Z4450,Z406,Z406⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5639 u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2367,(R Z6643 u116 116),Z2367,Z2367⟩,⟨Z3224,(R Z7715 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4899 u72 72) u112 112),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1630 u24 24),(R Z6020 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),Z6819,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3432⟩,⟨⟨Z935,(R Z5174 u112 112),Z935,Z935⟩,⟨(R u102 Z1962 102),Z6287,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2850 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3665⟩⟩,⟨⟨⟨Z139,(R Z4038 u72 72),Z139,Z139⟩,⟨(R Z1259 u26 26),(R (R Z5519 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2177,Z6540,Z2177,Z2177⟩,⟨Z3101,(R (R Z7524 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z483 u26 26),Z4646,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1482,(R Z5828 u112 112),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6679 u44 44) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7766 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4936 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6140,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,Z6852,Z2669,Z2669⟩,Z3493⟩,⟨⟨Z972,(R (R Z5222 u26 26) u90 90),Z972,Z972⟩,⟨Z2010,Z6346,Z2010,Z2010⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7237 u82 82),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4190,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1357,(R (R Z5539 u26 26) u90 90),Z1357,Z1357⟩,⟨Z2229,Z6571,Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R (R (R Z7547 u24 24) u44 44) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4768 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1515,(R Z5865 u112 112),Z1515,Z1515⟩,⟨(R u113 Z2525 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z753 79),(R (R Z5008 u76 76) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1819 36),(R Z6172 u82 82),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2755,(R (R Z7088 u24 24) u88 88),Z2755,Z2755⟩,Z3559⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z5266,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2039,(R (R (R Z6382 u24 24) u44 44) u88 88),Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R Z7340 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,Z5295,Z1032,Z1032⟩,⟨Z2050,(R (R Z6395 u24 24) u88 88),Z2050,Z2050⟩,⟨Z2965,Z7351,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),Z4206,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1370,Z1370⟩,⟨Z2241,Z6580,Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R (R (R Z7552 u24 24) u44 44) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R (R Z4795 u72 72) u112 112),Z579,Z579⟩,⟨Z1529,(R Z5871 u112 112),Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R (R Z6761 u82 82) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z760 15),(R (R Z5051 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1828 36),(R Z6194 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2778 u38 38),(R (R Z7093 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1083,Z1083⟩,⟨Z2130,Z6434,Z2130,Z2130⟩,⟨Z3008,(R (R Z7489 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4378 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1403,(R (R Z5579 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2347,(R Z6620 u116 116),Z2347,Z2347⟩,⟨Z3210,Z7645,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z657 79),(R Z4856 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5994,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5109 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z6227 u82 82),Z1911,Z1911⟩,⟨(R u63 Z2811 63),(R Z7171 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1168,Z5447,Z1168,Z1168⟩,⟨(R Z2159 u44 44),(R Z6484 u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3057 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4486,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5704 u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2381,(R Z6655 u44 44),Z2381,Z2381⟩,⟨Z3229,(R Z7738 u116 116),Z3229,Z3229⟩⟩,⟨⟨Z709,(R Z4916 u76 76),Z709,Z709⟩,⟨(R Z1654 u88 88),Z6108,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2636 113),Z6830,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3452⟩,⟨⟨Z950,(R Z5187 u112 112),Z950,Z950⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6310,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2870,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2870,Z2870⟩,Z3683⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4067 u26 26) u76 76) u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1283 u90 90),(R (R Z5526 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2184,Z6548,Z2184,Z2184⟩,⟨Z3116,(R (R Z7529 u24 24) u88 88),Z3116,Z3116⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4696 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1496,(R Z5839 u112 112),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6691 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7818 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1762 u100 100),(R Z6152 u44 44),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6874 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3505⟩,⟨⟨Z980,(R (R Z5229 u26 26) u90 90),Z980,Z980⟩,⟨Z2022,(R (R Z6359 u24 24) u88 88),Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R (R Z7287 u82 82) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1052,(R Z5303 u112 112),Z1052,Z1052⟩,⟨Z2084,(R (R Z6400 u24 24) u88 88),Z2084,Z2084⟩,⟨Z2986,(R Z7392 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u70 Z290 70),Z4250,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1381,(R (R Z5566 u26 26) u90 90),Z1381,Z1381⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6592 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3175,(R (R Z7556 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4815 u26 26) u72 72) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1536,Z5958,Z1536,Z1536⟩,⟨(R u113 Z2537 113),Z6767,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z764 15),Z5066,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1837 36),(R Z6199 u82 82),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u102 Z2787 102),(R Z7132 u44 44),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1110 70),Z5345,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2135,Z6442,Z2135,Z2135⟩,⟨(R Z3015 u90 90),(R (R Z7497 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z349 u72 72),(R (R (R Z4407 u26 26) u90 90) u112 112),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1413,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1413,Z1413⟩,⟨Z2352,Z6626,Z2352,Z2352⟩,⟨Z3215,Z7688,Z3215,Z3215⟩⟩,⟨⟨Z669,(R Z4884 u72 72),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6003,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3395⟩,⟨⟨(R Z888 u26 26),(R (R Z5113 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 (R u70 Z1954 70) 102),Z6248,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u127 Z2834 127),(R Z7177 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z3994 u26 26) u72 72) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1177 u88 88),(R Z5484 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2166,Z6519,Z2166,Z2166⟩,⟨Z3071,(R (R Z7515 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4510,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,(R Z5747 u112 112),Z1464,Z1464⟩,⟨(R u102 Z2391 102),(R Z6664 u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3237 63),Z7755,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6118,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2655 36),Z6839,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3460⟩,⟨⟨Z961,(R (R Z5194 u26 26) u90 90),Z961,Z961⟩,⟨Z1977,(R Z6330 u44 44),Z1977,Z1977⟩,⟨(R Z2883 u24 24),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4134 u26 26) u90 90),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1341,(R (R Z5530 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2189,(R Z6559 u116 116),Z2189,Z2189⟩,⟨(R Z3121 u116 116),(R (R Z7535 u24 24) u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4734 u72 72) u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1502,(R Z5847 u112 112),Z1502,Z1502⟩,⟨Z2478,(R Z6704 u116 116),Z2478,Z2478⟩,⟨(R u127 Z3259 127),(R Z7833 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z6160 u116 116),Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R Z6881 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3531⟩,⟨⟨Z990,(R (R Z5233 u26 26) u90 90),Z990,Z990⟩,⟨Z2028,(R (R Z6366 u24 24) u88 88),Z2028,Z2028⟩,⟨(R u49 Z2930 49),Z7305,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R Z5309 u112 112),Z1064,Z1064⟩,⟨Z2108,Z6414,Z2108,Z2108⟩,⟨(R Z2990 u26 26),(R (R Z7400 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z4262,(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨Z1390,(R (R Z5570 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2295,Z6602,Z2295,Z2295⟩,⟨Z3194,(R (R (R Z7560 u24 24) u44 44) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1546,(R Z5964 u82 82),Z1546,Z1546⟩,⟨(R u49 Z2542 49),(R Z6776 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z768 15),Z5072,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,(R Z6211 u82 82),Z1885,Z1885⟩,⟨(R u102 Z2793 102),Z7157,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5419 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2143,Z6456,Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R (R Z4418 u26 26) u90 90),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1427,Z5587,Z1427,Z1427⟩,⟨Z2360,(R Z6635 u44 44),Z2360,Z2360⟩,⟨Z3220,(R Z7700 u44 44),Z3220,Z3220⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4894 u72 72) u112 112),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1627 u24 24),(R Z6012 u44 44),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2596 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3417⟩,⟨⟨Z925,Z5167,Z925,Z925⟩,⟨(R u102 (R u70 Z1959 70) 102),Z6272,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u127 Z2846 127),(R Z7186 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4006 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R (R Z5514 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2174,Z6536,Z2174,Z2174⟩,⟨(R Z3094 u44 44),(R (R Z7520 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z455,Z4550,Z455,Z455⟩,⟨Z1478,Z5822,Z1478,Z1478⟩,⟨(R Z2397 u112 112),Z6670,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3247 63),(R Z7762 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4932 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6132,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,(R Z6845 u116 116),Z2665,Z2665⟩,Z3488⟩,⟨⟨Z967,(R Z5204 u112 112),Z967,Z967⟩,⟨Z2004,(R Z6339 u116 116),Z2004,Z2004⟩,⟨Z2899,(R (R Z7233 u44 44) u82 82),Z2899,Z2899⟩,Z3706⟩⟩,⟨⟨⟨Z194,Z4170,Z194,Z194⟩,⟨Z1350,(R (R Z5536 u26 26) u90 90),Z1350,Z1350⟩,⟨Z2217,Z6566,Z2217,Z2217⟩,⟨(R u63 Z3127 63),(R (R (R Z7541 u24 24) u44 44) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1509,(R Z5859 u112 112),Z1509,Z1509⟩,⟨(R u49 Z2515 49),Z6747,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z7845 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1814 u100 100),Z6166,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2745 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3542⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5245,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u36 Z2036 36),(R (R Z6375 u24 24) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2946 113),(R (R (R Z7315 u24 24) u44 44) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1074,(R (R Z5329 u26 26) u90 90),Z1074,Z1074⟩,⟨Z2113,Z6428,Z2113,Z2113⟩,⟨Z2997,(R (R (R Z7408 u24 24) u88 88) u116 116),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z315 15),Z4302,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1399,(R (R Z5575 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2342,(R Z6611 u44 44),Z2342,Z2342⟩,⟨Z3200,(R (R (R Z7564 u24 24) u88 88) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1550,Z5983,Z1550,Z1550⟩,⟨(R u49 Z2546 49),Z6786,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5103 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),(R Z6219 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2799 102),(R (R Z7164 u44 44) u116 116),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3881,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1151 u24 24),(R (R Z5428 u26 26) u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,Z6468,Z2153,Z2153⟩,⟨(R u127 Z3049 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4454 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1442 u90 90),(R Z5659 u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2369 u38 38),(R Z6644 u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3225,(R (R Z7724 u44 44) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4900 u72 72) u112 112),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1631 u24 24),Z6023,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z6822,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3434⟩,⟨⟨Z940,Z5177,Z940,Z940⟩,⟨(R u102 (R u70 Z1963 70) 102),Z6292,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u127 Z2852 127),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3666⟩⟩,⟨⟨⟨Z141,(R Z4046 u72 72),Z141,Z141⟩,⟨(R Z1260 u26 26),(R (R Z5520 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2178,Z6543,Z2178,Z2178⟩,⟨Z3107,(R (R Z7525 u24 24) u88 88),Z3107,Z3107⟩⟩,⟨⟨(R Z484 u26 26),(R Z4658 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1491,Z5831,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6680 u44 44) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7779 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,Z6143,Z1712,Z1712⟩,⟨Z2700,(R Z6853 u116 116),Z2700,Z2700⟩,Z3495⟩,⟨⟨Z973,(R (R Z5223 u26 26) u90 90),Z973,Z973⟩,⟨Z2013,(R (R Z6350 u24 24) u88 88),Z2013,Z2013⟩,⟨(R Z2909 u88 88),(R (R Z7245 u82 82) u116 116),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4197 u26 26) u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1364,(R (R Z5540 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2236,Z6574,Z2236,Z2236⟩,⟨(R u127 Z3151 127),(R (R Z7548 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,Z5867,Z1516,Z1516⟩,⟨(R u113 Z2526 113),(R Z6752 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z754 79),(R Z5010 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1821 36),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2764,(R (R Z7089 u24 24) u88 88),Z2764,Z2764⟩,Z3561⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5285,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2040,(R (R Z6386 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u113 Z2955 113),Z7343,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3774,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1038,Z5297,Z1038,Z1038⟩,⟨(R u102 Z2059 102),(R (R Z6396 u24 24) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2968,Z7360,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z239 65),Z4210,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,(R (R Z5563 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2271,(R Z6584 u44 44),Z2271,Z2271⟩,⟨(R u127 Z3164 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z586,(R (R (R Z4799 u26 26) u72 72) u90 90),Z586,Z586⟩,⟨Z1530,Z5890,Z1530,Z1530⟩,⟨(R u113 Z2533 113),(R Z6762 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z761 15),(R (R Z5052 u76 76) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1830 36),(R Z6195 u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2781,(R (R Z7094 u24 24) u88 88),Z2781,Z2781⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3849,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1085,(R (R Z5337 u26 26) u90 90),Z1085,Z1085⟩,⟨Z2131,(R Z6438 u116 116),Z2131,Z2131⟩,⟨Z3012,(R (R Z7490 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4402 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1404,(R (R Z5580 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2348,Z6622,Z2348,Z2348⟩,⟨Z3212,(R Z7649 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4879 u72 72) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5995,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5110 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R Z6232 u82 82),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z7173 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3974 u72 72) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,Z5457,Z1171,Z1171⟩,⟨Z2163,Z6486,Z2163,Z2163⟩,⟨(R u127 Z3061 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4490,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z5727,Z1447,Z1447⟩,⟨(R u102 Z2382 102),(R Z6656 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3232 63),(R Z7749 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4917 u76 76) u112 112),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1655,Z6110,Z1655,Z1655⟩,⟨(R Z2645 u116 116),Z6832,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3455⟩,⟨⟨Z951,(R Z5188 u112 112),Z951,Z951⟩,⟨(R u102 (R u70 Z1969 70) 102),Z6311,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2871,(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),Z2871,Z2871⟩,Z3684⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4106 u76 76) u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1285 u90 90),(R (R Z5527 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2185,(R Z6551 u44 44),Z2185,Z2185⟩,⟨(R Z3118 u116 116),(R (R Z7530 u24 24) u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4710 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1497,(R Z5843 u112 112),Z1497,Z1497⟩,⟨(R Z2475 u44 44),(R Z6692 u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3256 127),(R Z7823 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z6155,Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R (R Z6875 u44 44) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3510⟩,⟨⟨Z984,(R (R Z5230 u26 26) u90 90),Z984,Z984⟩,⟨Z2024,(R (R Z6362 u24 24) u88 88),Z2024,Z2024⟩,⟨(R u49 Z2921 49),(R (R Z7290 u82 82) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1053,Z5306,Z1053,Z1053⟩,⟨Z2104,Z6402,Z2104,Z2104⟩,⟨(R Z2987 u26 26),Z7393,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R (R Z4257 u26 26) u90 90),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1382,(R (R Z5567 u26 26) u90 90),Z1382,Z1382⟩,⟨(R (R Z2292 u76 76) u100 100),Z6594,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3177,(R (R (R Z7557 u24 24) u44 44) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4818 u26 26) u72 72) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1540,Z5959,Z1540,Z1540⟩,⟨(R u113 Z2538 113),Z6768,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z765 15),Z5067,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6200 u82 82),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2790,Z7133,Z2790,Z2790⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u70 Z1112 70),(R Z5404 u112 112),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2136,Z6444,Z2136,Z2136⟩,⟨(R Z3016 u90 90),(R (R (R Z7498 u24 24) u88 88) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z4410 u26 26) u90 90),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1414,(R (R Z5584 u26 26) u90 90),Z1414,Z1414⟩,⟨Z2354,Z6630,Z2354,Z2354⟩,⟨Z3216,Z7690,Z3216,Z3216⟩⟩,⟨⟨Z671,(R (R Z4885 u72 72) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6004,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z6801 u24 24) u44 44) u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3397⟩,⟨⟨(R Z889 u26 26),(R (R Z5114 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1956 102),Z6255,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2837 127),(R (R Z7183 u44 44) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z3995 u26 26) u72 72) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1179 u88 88),(R Z5495 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2170,(R Z6523 u116 116),Z2170,Z2170⟩,⟨Z3082,(R (R (R Z7517 u24 24) u44 44) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),Z4527,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,(R Z5749 u112 112),Z1466,Z1466⟩,⟨(R u102 Z2392 102),Z6666,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3238 63),Z7758,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z716,(R Z4924 u76 76),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6120,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2657 36),Z6841,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3463⟩,⟨⟨Z964,Z5197,Z964,Z964⟩,⟨Z1998,(R Z6331 u44 44),Z1998,Z1998⟩,⟨(R Z2884 u24 24),(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4138,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1343,(R (R Z5531 u26 26) u90 90),Z1343,Z1343⟩,⟨(R Z2211 u44 44),(R Z6560 u116 116),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3122 u116 116),(R (R (R Z7536 u24 24) u88 88) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4735 u72 72) u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1503,(R Z5849 u112 112),Z1503,Z1503⟩,⟨(R Z2479 u44 44),(R Z6708 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3260 127),(R Z7836 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z6162,Z1809,Z1809⟩,⟨(R u113 Z2739 113),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3536⟩,⟨⟨(R Z993 u24 24),(R (R Z5234 u26 26) u90 90),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2029,(R (R Z6367 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,(R (R Z5313 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2109,Z6416,Z2109,Z2109⟩,⟨(R Z2991 u26 26),(R (R Z7401 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z300,Z4266,Z300,Z300⟩,⟨Z1392,(R (R Z5571 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2300,Z6604,Z2300,Z2300⟩,⟨Z3195,(R (R (R Z7561 u24 24) u88 88) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1547 u90 90),Z5968,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2543 49),Z6777,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z787 79),(R (R Z5074 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),(R Z6212 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2794,(R Z7158 u44 44),Z2794,Z2794⟩,Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3875,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1141,(R (R Z5420 u26 26) u90 90),Z1141,Z1141⟩,⟨Z2144,Z6459,Z2144,Z2144⟩,⟨(R u63 Z3025 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4422,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1429,Z5591,Z1429,Z1429⟩,⟨Z2361,(R Z6636 u44 44),Z2361,Z2361⟩,⟨Z3221,(R Z7702 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R Z693 u6 6),(R Z4897 u72 72),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1628 u24 24),Z6015,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3418⟩,⟨⟨Z926,(R Z5168 u112 112),Z926,Z926⟩,⟨(R u102 (R u70 Z1960 70) 102),(R Z6276 u44 44),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u127 Z2847 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4018 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1248,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1248,Z1248⟩,⟨Z2175,Z6538,Z2175,Z2175⟩,⟨(R Z3096 u44 44),(R (R Z7521 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z459,(R Z4634 u112 112),Z459,Z459⟩,⟨Z1479,Z5823,Z1479,Z1479⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z7763 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4933 u76 76) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6135,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2666 36),Z6849,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3489⟩,⟨⟨Z969,Z5205,Z969,Z969⟩,⟨Z2007,Z6342,Z2007,Z2007⟩,⟨(R Z2906 u116 116),(R (R Z7235 u82 82) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4174 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1351,(R (R Z5537 u26 26) u90 90),Z1351,Z1351⟩,⟨Z2223,Z6568,Z2223,Z2223⟩,⟨(R u63 Z3128 63),(R (R (R Z7543 u24 24) u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4757 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R Z5863 u112 112),Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z6748 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z751 79),(R Z4980 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1815 u100 100),Z6168,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2750,(R (R Z7085 u24 24) u88 88),Z2750,Z2750⟩,Z3543⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5261,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u36 Z2037 36),(R (R Z6376 u24 24) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2947 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1075,(R (R Z5333 u26 26) u90 90),Z1075,Z1075⟩,⟨Z2115,(R Z6430 u44 44),Z2115,Z2115⟩,⟨Z3002,(R (R Z7409 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z318 15),Z4310,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1400,(R (R Z5576 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2343,(R Z6612 u44 44),Z2343,Z2343⟩,⟨Z3201,(R (R (R Z7565 u24 24) u88 88) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4845 u72 72) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1551 u90 90),Z5984,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2547 49),(R Z6788 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5104 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R (R Z6222 u82 82) u116 116),Z1897,Z1897⟩,⟨Z2801,(R Z7165 u44 44),Z2801,Z2801⟩,Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3883,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1153 u24 24),(R (R Z5429 u26 26) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,(R Z6474 u44 44),Z2154,Z2154⟩,⟨(R u127 Z3050 127),(R (R (R Z7507 u24 24) u44 44) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4458,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5682,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2370 u38 38),Z6646,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3226,Z7734,Z3226,Z3226⟩⟩,⟨⟨Z703,(R Z4904 u76 76),Z703,Z703⟩,⟨Z1644,Z6028,Z1644,Z1644⟩,⟨(R u113 Z2633 113),(R Z6824 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3436⟩,⟨⟨Z941,(R Z5183 u112 112),Z941,Z941⟩,⟨(R u102 (R u70 Z1965 70) 102),(R (R Z6294 u24 24) u88 88),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨Z2855,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2855,Z2855⟩,Z3668⟩⟩,⟨⟨⟨Z152,(R Z4050 u76 76),Z152,Z152⟩,⟨Z1273,(R (R Z5521 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2179,Z6544,Z2179,Z2179⟩,⟨Z3109,(R (R (R Z7526 u24 24) u44 44) u88 88),Z3109,Z3109⟩⟩,⟨⟨(R Z485 u26 26),(R Z4678 u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1493,(R Z5832 u112 112),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6682 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7787 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),Z6144,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6864 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3496⟩,⟨⟨Z974,(R (R Z5224 u26 26) u90 90),Z974,Z974⟩,⟨Z2015,(R (R Z6354 u24 24) u88 88),Z2015,Z2015⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7254 u82 82) u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4198 u26 26) u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1366,(R (R Z5541 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2237,Z6575,Z2237,Z2237⟩,⟨(R u127 Z3152 127),(R (R (R Z7549 u24 24) u88 88) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4777 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,Z5868,Z1520,Z1520⟩,⟨(R u113 Z2527 113),(R Z6753 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z755 79),(R (R Z5047 u76 76) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1822 36),(R Z6185 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2768,(R (R (R Z7090 u24 24) u44 44) u88 88),Z2768,Z2768⟩,Z3572⟩,⟨⟨Z1023,(R Z5288 u112 112),Z1023,Z1023⟩,⟨(R u36 Z2047 36),(R (R Z6388 u24 24) u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2956 113),Z7345,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1048,(R Z5299 u112 112),Z1048,Z1048⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R Z6398 u24 24) u88 88),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨Z2977,Z7375,Z2977,Z2977⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z4234,(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1375,(R (R Z5564 u26 26) u90 90),Z1375,Z1375⟩,⟨(R (R Z2289 u100 100) u112 112),Z6587,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3165 127),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4813 u26 26) u72 72) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1534,Z5918,Z1534,Z1534⟩,⟨(R u113 Z2534 113),Z6764,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z762 15),(R (R Z5053 u76 76) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1831 36),(R Z6196 u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u102 Z2782 102),(R Z7102 u44 44),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1094,(R (R Z5338 u26 26) u90 90),Z1094,Z1094⟩,⟨Z2133,(R Z6439 u116 116),Z2133,Z2133⟩,⟨(R Z3013 u90 90),(R (R Z7491 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4405 u26 26) u90 90) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1411,(R (R (R Z5581 u26 26) u90 90) u112 112),Z1411,Z1411⟩,⟨Z2349,Z6623,Z2349,Z2349⟩,⟨Z3213,(R Z7670 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z659 79),(R Z4880 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5996,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3393⟩,⟨⟨(R Z886 u26 26),(R (R (R Z5111 u26 26) u90 90) u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1951 102),(R (R Z6238 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2815 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3982 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,Z5462,Z1174,Z1174⟩,⟨Z2164,Z6495,Z2164,Z2164⟩,⟨(R u127 Z3062 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4494,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,(R Z5728 u112 112),Z1452,Z1452⟩,⟨(R u102 Z2383 102),Z6659,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3234 63),(R Z7751 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4920 u76 76),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1656 u88 88),Z6112,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2652,(R Z6834 u44 44),Z2652,Z2652⟩,Z3456⟩,⟨⟨Z953,(R Z5189 u112 112),Z953,Z953⟩,⟨(R u102 (R u70 Z1970 70) 102),Z6318,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨Z2880,(R (R (R Z7211 u24 24) u82 82) u88 88),Z2880,Z2880⟩,Z3686⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4122,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1286 u90 90),(R (R (R Z5528 u26 26) u90 90) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2187,(R Z6552 u44 44),Z2187,Z2187⟩,⟨(R Z3119 u116 116),(R (R Z7532 u24 24) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4718 u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1499,Z5844,Z1499,Z1499⟩,⟨(R Z2476 u44 44),Z6695,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3257 127),(R (R Z7824 u44 44) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),Z6156,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2731 113),(R Z6876 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3517⟩,⟨⟨Z985,(R (R (R Z5231 u26 26) u90 90) u112 112),Z985,Z985⟩,⟨Z2025,(R (R Z6363 u24 24) u88 88),Z2025,Z2025⟩,⟨(R u49 Z2926 49),Z7296,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1057,(R Z5307 u112 112),Z1057,Z1057⟩,⟨Z2105,Z6410,Z2105,Z2105⟩,⟨(R Z2988 u26 26),(R Z7395 u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R (R Z4258 u26 26) u90 90),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1388,(R (R (R Z5568 u26 26) u90 90) u112 112),Z1388,Z1388⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6595,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3182,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z618,(R (R (R Z4819 u26 26) u72 72) u90 90),Z618,Z618⟩,⟨Z1541,Z5960,Z1541,Z1541⟩,⟨(R u113 Z2540 113),(R Z6774 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z766 15),Z5068,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z6206 u82 82),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u102 Z2791 102),Z7136,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1122 70),(R Z5414 u112 112),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2141,Z6446,Z2141,Z2141⟩,⟨(R Z3017 u90 90),(R (R Z7500 u24 24) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z4414 u26 26) u90 90),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R Z1418 u26 26),(R (R Z5585 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2355,Z6631,Z2355,Z2355⟩,⟨Z3218,(R Z7692 u44 44),Z3218,Z3218⟩⟩,⟨⟨Z678,(R Z4888 u72 72),Z678,Z678⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6007,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R (R Z6802 u24 24) u88 88),Z2594,Z2594⟩,Z3399⟩,⟨⟨Z917,(R Z5134 u112 112),Z917,Z917⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6256,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u127 Z2840 127),(R Z7184 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3998 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),(R (R Z5509 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2172,Z6527,Z2172,Z2172⟩,⟨Z3086,(R (R Z7518 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),Z4534,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z5750,Z1470,Z1470⟩,⟨Z2393,Z6667,Z2393,Z2393⟩,⟨(R u63 Z3239 63),(R Z7759 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4926 u76 76),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6130,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,(R Z6843 u44 44),Z2658,Z2658⟩,Z3465⟩,⟨⟨Z965,Z5200,Z965,Z965⟩,⟨Z2001,Z6334,Z2001,Z2001⟩,⟨(R Z2885 u24 24),(R Z7228 u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3703⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z4142,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1345,(R (R Z5534 u26 26) u90 90),Z1345,Z1345⟩,⟨(R Z2212 u44 44),Z6562,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3123 u116 116),(R (R Z7537 u24 24) u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z512,(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),Z512,Z512⟩,⟨Z1504,(R Z5853 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2509 49),Z6710,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z7839,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1812 u100 100),Z6163,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2743 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3538⟩,⟨⟨Z1004,Z5236,Z1004,Z1004⟩,⟨Z2030,(R (R Z6368 u24 24) u88 88),Z2030,Z2030⟩,⟨(R u113 Z2940 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1071,(R (R Z5327 u26 26) u90 90),Z1071,Z1071⟩,⟨Z2110,Z6422,Z2110,Z2110⟩,⟨Z2992,(R (R Z7404 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),Z4270,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1393,Z1393⟩,⟨Z2318,Z6607,Z2318,Z2318⟩,⟨Z3196,(R (R Z7562 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4823 u26 26) u72 72) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1548 u90 90),(R (R Z5974 u24 24) u88 88),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2544 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3317⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z5088 u26 26) u90 90),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R Z1893 u38 38),(R (R Z6215 u44 44) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2795 102),Z7159,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R (R Z5424 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2145,Z6460,Z2145,Z2145⟩,⟨(R u63 Z3037 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z4426,(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1438,Z5606,Z1438,Z1438⟩,⟨Z2364,Z6638,Z2364,Z2364⟩,⟨Z3222,(R Z7713 u44 44),Z3222,Z3222⟩⟩,⟨⟨Z694,(R (R Z4898 u72 72) u112 112),Z694,Z694⟩,⟨Z1629,(R Z6019 u116 116),Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z6813 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3420⟩,⟨⟨Z934,Z5173,Z934,Z934⟩,⟨(R u102 Z1961 102),(R Z6283 u116 116),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2849 127),(R (R Z7199 u82 82) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4034 u72 72) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R (R Z5518 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2176,Z6539,Z2176,Z2176⟩,⟨Z3100,(R (R Z7522 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z472,Z4638,Z472,Z472⟩,⟨Z1480,(R Z5824 u112 112),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6675 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z7765,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4935 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6136,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2667 36),(R Z6851 u44 44),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3491⟩,⟨⟨Z970,(R (R Z5208 u26 26) u90 90),Z970,Z970⟩,⟨Z2009,Z6343,Z2009,Z2009⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7236 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4186,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1356,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1356,Z1356⟩,⟨Z2224,Z6570,Z2224,Z2224⟩,⟨(R u63 Z3137 63),(R (R Z7546 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4764 u72 72) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1514,(R Z5864 u112 112),Z1514,Z1514⟩,⟨(R u49 Z2524 49),(R Z6749 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z752 79),(R Z4989 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R Z6171 u82 82),Z1817,Z1817⟩,⟨Z2753,(R (R Z7086 u24 24) u88 88),Z2753,Z2753⟩,Z3553⟩,⟨⟨(R (R Z1020 u82 82) u116 116),Z5265,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2038,(R (R Z6378 u24 24) u88 88),Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z5334 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2116,(R Z6431 u44 44),Z2116,Z2116⟩,⟨Z3003,Z7440,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4314 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1401,Z1401⟩,⟨Z2344,Z6615,Z2344,Z2344⟩,⟨Z3208,(R (R Z7566 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z648 79),(R Z4851 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1552 u90 90),Z5991,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2548 49),(R Z6790 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5107 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),(R (R Z6223 u82 82) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2806,(R Z7166 u44 44),Z2806,Z2806⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),(R (R Z5430 u26 26) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,(R Z6476 u44 44),Z2155,Z2155⟩,⟨(R u127 Z3051 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4470,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5694 u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u102 Z2379 102),Z6650,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3227,(R Z7736 u44 44),Z3227,Z3227⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1645,(R Z6103 u82 82),Z1645,Z1645⟩,⟨(R u113 Z2634 113),(R Z6826 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3437⟩,⟨⟨Z948,Z5185,Z948,Z948⟩,⟨(R u102 (R u70 Z1966 70) 102),Z6298,(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨Z2859,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2859,Z2859⟩,Z3670⟩⟩,⟨⟨⟨Z158,(R (R (R Z4065 u26 26) u76 76) u90 90),Z158,Z158⟩,⟨Z1277,(R (R Z5524 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2182,Z6546,Z2182,Z2182⟩,⟨Z3110,(R (R Z7527 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z492,(R Z4680 u112 112),Z492,Z492⟩,⟨Z1494,(R Z5834 u112 112),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6683 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7788 u44 44) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1755 102),Z6148,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2706 49),(R Z6866 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3498⟩,⟨⟨Z978,(R (R Z5227 u26 26) u90 90),Z978,Z978⟩,⟨Z2016,(R (R Z6356 u24 24) u88 88),Z2016,Z2016⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7255 u82 82),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4199 u26 26) u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1367,(R (R Z5559 u26 26) u90 90),Z1367,Z1367⟩,⟨Z2238,Z6576,Z2238,Z2238⟩,⟨(R u127 Z3153 127),(R (R Z7550 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4783 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1525 u26 26),(R Z5869 u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2529 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z757 79),(R Z5049 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1824 36),(R Z6188 u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2774 u38 38),(R (R Z7091 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3575⟩,⟨⟨Z1025,Z5289,Z1025,Z1025⟩,⟨(R u36 Z2048 36),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2958 113),Z7349,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25427 ok25427)
