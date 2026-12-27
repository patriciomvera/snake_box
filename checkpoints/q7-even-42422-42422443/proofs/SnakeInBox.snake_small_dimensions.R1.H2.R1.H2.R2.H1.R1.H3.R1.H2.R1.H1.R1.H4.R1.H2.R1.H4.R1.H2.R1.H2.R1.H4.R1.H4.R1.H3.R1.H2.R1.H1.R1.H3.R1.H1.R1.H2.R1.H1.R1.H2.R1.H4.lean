import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (node (lf 2214797329) (lf 138546787385416) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 1098955282677268492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753663541480) (lf 846774593728774194) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 40134926016521) (lf 819734300642934800) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234443) (lf 122607492284452) (lf 11611234443) (lf 11611234443)) (node (lf 8929206034056095482002) (lf 8560054943508725055508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 8560235113882099269700) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26940249612297) (lf 138548935098396) (lf 26940249612297) (lf 26940249612297)) (node (lf 31339638579221) (lf 1044946171204288575) (lf 31339638579221) (lf 31339638579221)) (node (lf 16913170588) (lf 882798990016725028) (lf 16913170588) (lf 16913170588)) (lf 8658034785)) (node (node (lf 10330428896601853558792) (lf 12214255668) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393259) (lf 945830694041813000) (lf 138001394393259) (lf 138001394393259)) (node (lf 66528037642343) (lf 8560118003799113007142) (lf 66528037642343) (lf 66528037642343)) (lf 3522871))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 1004403881100640264) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416439435) (lf 6789203536828359393292) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224480056519836713138) (lf 1098976173398786098) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885787659) (lf 837761893560287256) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 134155384815652) (lf 59926403964965) (lf 59926403964965)) (node (lf 2007253) (lf 7748434233061047418900) (lf 2007253) (lf 2007253)) (node (lf 8389615675) (lf 945866979670638666) (lf 8389615675) (lf 8389615675))) (node (node (lf 1812111379) (lf 1080956277062271016) (lf 1812111379) (lf 1812111379)) (node (lf 64325524299797) (lf 630578717843881992) (lf 64325524299797) (lf 64325524299797)) (node (lf 942187) (lf 882803388063301668) (lf 942187) (lf 942187)) (lf 3227913)) (node (node (lf 8043618171440365453450) (lf 138546787188788) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 9002839845076273135624) (lf 68723570860061) (lf 68723570860061)) (node (lf 136905372803241) (lf 828755797172748330) (lf 136905372803241) (lf 136905372803241)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 11543273516) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 801717705861644300) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893197967) (lf 882782500026875916) (lf 13893197967) (lf 13893197967)) (node (lf 9298276040563618513108) (lf 8560199078488010473528) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1946263563) (lf 12482723864) (lf 1946263563) (lf 1946263563)) (node (lf 11611226252) (lf 882806688410271800) (lf 11611226252) (lf 11611226252)) (node (lf 16577650839) (lf 8560136008302017871892) (lf 16577650839) (lf 16577650839)) (lf 14020102025499227619388)) (node (node (lf 46731190542357) (lf 1134999473396187176) (lf 46731190542357) (lf 46731190542357)) (node (lf 828762948696850582) (lf 6936642379230459625480) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1876069) (lf 891816085010481188) (lf 1876069) (lf 1876069)) (lf 3375389)) (node (node (lf 88521223348365) (lf 12482838586) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 8560199052099731406856) (lf 516155) (lf 516155)) (node (lf 1126030764498567338) (lf 945857082320945200) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3293523))) (node (node (node (lf 10134560903) (lf 116553870278691) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 1004400583371014164) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222141603906) (lf 765693303332306964) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 9002902924058358759484) (lf 16577880279) (lf 16577880279))) (node (node (lf 774704907278172292) (lf 7822176177757792567324) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124826914660876304) (lf 1004413780731969604) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569883) (lf 945837292856688660) (lf 14698569883) (lf 14698569883)) (lf 115457138689183988937637950)) (node (node (lf 1237015) (lf 113261241024556) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 909801896485879816) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7986815079) (lf 1098987168514752548) (lf 7986815079) (lf 7986815079)) (lf 3326247)) (node (node (lf 188431) (lf 14227865684) (lf 188431) (lf 188431)) (node (lf 125357547602052) (lf 7453151215494289850380) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943823) (lf 1044943972181000240) (lf 16040943823) (lf 16040943823)) (lf 3539297)))) (node (node (node (node (lf 155655) (lf 3309941) (lf 155655) (lf 155655)) (node (lf 10805805200) (lf 1135023662652194900) (lf 10805805200) (lf 10805805200)) (node (lf 57729259970569) (lf 7305676342096147333132) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986896979) (lf 7748515314347014651954) (lf 7986896979) (lf 7986896979))) (node (node (lf 79791760605869319544422404) (lf 100065222246416) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129204227498123) (lf 107758515421220) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327135158293) (lf 846758097833033748) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283625) (lf 9003056050843736145988) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10035244966473436872712) (lf 94569274638376) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 64325524299827) (lf 1098989367538212938) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 97859890708516) (lf 778319) (lf 778319)) (lf 17249018097)) (node (node (lf 3959660571) (lf 13825065012) (lf 3959660571) (lf 3959660571)) (node (lf 138001260044443) (lf 6789203534629336137736) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642281) (lf 8560199068592405823526) (lf 66528037642281) (lf 66528037642281)) (lf 3277117))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 909801897895477256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 7453313345080875483148) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727329169461) (lf 8560136028093227171896) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033385995) (lf 94561490010136) (lf 5033385995) (lf 5033385995)) (node (lf 26941055082509) (lf 882798991828877354) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416725) (lf 6936804515414115024916) (lf 16443416725) (lf 16443416725)) (node (lf 16980599003) (lf 1098989367538319434) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 11274879016) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 7305541231908302716936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990885) (lf 1044932977064558628) (lf 1990885) (lf 1990885)) (lf 3293453)) (node (node (lf 33537050976269) (lf 1080980466318344244) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 7748479262460251439112) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117020816129425576) (lf 891806191956049962) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490121))) (node (node (node (lf 13221601413) (lf 548916) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 891789698409218060) (lf 57727649128487) (lf 57727649128487)) (node (lf 16174932113) (lf 891789699281633292) (lf 16174932113) (lf 16174932113)) (node (lf 1135041812513980628) (lf 9002956965054864048184) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 80999653353768227677749252) (lf 14362001432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11476983951) (lf 1044936275599810616) (lf 11476983951) (lf 11476983951)) (node (lf 16644751572) (lf 7453367392674450538516) (lf 16644751572) (lf 16644751572)) (lf 139105067245757)) (node (node (lf 83418980840616371656237074) (lf 9298239969427482083368) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1107986125593821334) (lf 7748299118475156291592) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7047258149) (lf 103361341259812) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 10805813389) (lf 136351925076026) (lf 10805813389) (lf 10805813389)) (node (lf 614467) (lf 9002956938666584981512) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 882808885621522480) (lf 8389533805) (lf 8389533805)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 9663873040) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 1004410478975811604) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020456222074355730) (lf 846758097832935444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577650871) (lf 945859283089244220) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 7822194192156302082076) (lf 9731956875) (lf 9731956875)) (node (lf 32439284441139) (lf 1044942872669577284) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407855819) (lf 765703198936973348) (lf 138003407855819) (lf 138003407855819)) (lf 2105567)) (node (node (lf 5838675991) (lf 11543511084) (lf 5838675991) (lf 5838675991)) (node (lf 16644513974) (lf 1098953083654012936) (lf 16644513974) (lf 16644513974)) (node (lf 7986798663) (lf 1098989367538040868) (lf 7986798663) (lf 7986798663)) (lf 3244331)) (node (node (lf 1319063) (lf 14362083414) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 747674506507878412) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958095) (lf 1044946171204288560) (lf 1958095) (lf 1958095)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 666607518017028104) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 846753699786522636) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 7748524321546269409330) (lf 16846332147) (lf 16846332147))) (node (node (lf 92918464454789) (lf 131951059927056) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 111057050353700) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1745107) (lf 945837291111579668) (lf 1745107) (lf 1745107)) (node (lf 16712114361) (lf 909835983628353606) (lf 16712114361) (lf 16712114361))) (node (node (lf 9731956873) (lf 8855211866882985787432) (lf 9731956873) (lf 9731956873)) (node (lf 33538930286629) (lf 127550597431391) (lf 33538930286629) (lf 33538930286629)) (node (lf 193522637217886) (lf 108856349163556) (lf 193522637217886) (lf 193522637217886)) (lf 3195139)) (node (node (lf 10537361547) (lf 786484) (lf 10537361547) (lf 10537361547)) (node (lf 1126003273486385306) (lf 9002812823478508863496) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 108807456308923179341512744) (lf 828755793683021866) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 100616656707719) (lf 74774039224328) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315480589) (lf 7453331359479384997900) (lf 7315480589) (lf 7315480589)) (node (lf 112434528969722038816768052) (lf 7453367412465659838520) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11476770955) (lf 426008) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 115455096930352) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704470204565) (lf 7748461254658811691028) (lf 134704470204565) (lf 134704470204565)) (lf 16846250203)) (node (node (lf 12013723795) (lf 11275075624) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 630578721870413832) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990887) (lf 882806686598234148) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 10478020867438799962124) (lf 116560447045686) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 139100906021021) (lf 7453367386077380771848) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742795) (lf 1098971775352274986) (lf 7315742795) (lf 7315742795)) (lf 3375437))) (node (node (node (lf 1543577607) (lf 13087752250) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061861) (lf 1044912086343999500) (lf 31339370061861) (lf 31339370061861)) (node (lf 16107815056) (lf 909804097791148044) (lf 16107815056) (lf 16107815056)) (node (lf 8121147495) (lf 7453367414664683094076) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321394720901) (lf 16643981336) (lf 86321394720901) (lf 86321394720901)) (node (lf 15973302414) (lf 882808887433527356) (lf 15973302414) (lf 15973302414)) (node (lf 2031830) (lf 9002893894868871446548) (lf 2031830) (lf 2031830)) (lf 17249050813)) (node (node (lf 117108525670547) (lf 954857684640104492) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136309) (lf 747672307484622856) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564549) (lf 945863679390810148) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 12684861589) (lf 14227767368) (lf 12684861589) (lf 12684861589)) (node (lf 1663171) (lf 666609713080860684) (lf 1663171) (lf 1663171)) (node (lf 110016824881924623630630956) (lf 1098981670956531760) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 7822122127965194256400) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127555698237606) (lf 1004413777510744084) (lf 127555698237606) (lf 127555698237606)) (node (lf 133604958691475) (lf 1044916484390027284) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528306077753) (lf 7453376426261984362564) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1171595) (lf 102265050841116) (lf 1171595) (lf 1171595)) (node (lf 133603213631667) (lf 909835982755938374) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698586269) (lf 882796790993436708) (lf 14698586269) (lf 14698586269)) (lf 2023647)) (node (node (lf 14429642887) (lf 94564443029548) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 765686706665242632) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 1099005860212703268) (lf 15638257863) (lf 15638257863)) (lf 3244337)) (node (node (lf 1826971) (lf 16643981408) (lf 1826971) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 828739301008506892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129722695729) (lf 1098993765584617520) (lf 62129722695729) (lf 62129722695729)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 747672311309844488) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107521035) (lf 945832893065068556) (lf 6107521035) (lf 6107521035)) (node (lf 16577880243) (lf 9002920932959310135346) (lf 16577880243) (lf 16577880243))) (node (node (lf 92368171745412) (lf 10469212184) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941055131661) (lf 127550328922148) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916741) (lf 6936777493816350752788) (lf 14295916741) (lf 14295916741)) (node (lf 16712016057) (lf 1044943972449714246) (lf 16712016057) (lf 16712016057))) (node (node (lf 10805715081) (lf 11274715176) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864357) (lf 134155384815724) (lf 64325255864357) (lf 64325255864357)) (node (lf 1585337444088922144) (lf 7248150564) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3326211)) (node (node (lf 14698111123) (lf 113254932742196) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 7453313342881852227592) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904835915945) (lf 1044928579018031146) (lf 136904835915945) (lf 136904835915945)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 13087604776) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 666609717040283660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 9002857861673805905932) (lf 1695823) (lf 1695823)) (node (lf 136905641320661) (lf 9002893914660080746552) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13624369291) (lf 131948911951896) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723149) (lf 1004406082942500914) (lf 59927477723149) (lf 59927477723149)) (node (lf 16577650899) (lf 7231970434992514236436) (lf 16577650899) (lf 16577650899)) (lf 2072701)) (node (node (lf 14161436819) (lf 954855485617012776) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 6272559592575707807752) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925315) (lf 1044936275599491108) (lf 1925315) (lf 1925315)) (lf 3326229)) (node (node (lf 10537361557) (lf 136351656640566) (lf 10537361557) (lf 10537361557)) (node (lf 138551150198940) (lf 9002893888271801679880) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943787) (lf 846777889042399280) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 4764852231) (lf 14631329882) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999397) (lf 1098955282677751820) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 9002956940865608237068) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 9002893916859104002108) (lf 16712130803) (lf 16712130803))) (node (node (lf 6346382602072256233604) (lf 1117024657037197336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 1099000917242314812) (lf 62125695672361) (lf 62125695672361)) (node (lf 12765696389844703002650) (lf 9002902902068126203924) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1056879)) (node (node (lf 116558702747794) (lf 1135001672419278892) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339638497305) (lf 828737101985251336) (lf 31339638497305) (lf 31339638497305)) (node (lf 15638241477) (lf 909835981346619428) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 270359) (lf 16643981384) (lf 270359) (lf 270359)) (node (lf 97926681115941660810297348) (lf 6789068428839538032652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194347) (lf 1044942872669356080) (lf 16175194347) (lf 16175194347)) (lf 3440993))) (node (node (node (lf 22541666164743) (lf 8855193839290336739344) (lf 22541666164743) (lf 22541666164743)) (node (lf 1400875) (lf 81371108728852) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 8560036929110215540756) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259417144) (lf 7748542345840383574084) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1695887) (lf 119857237147676) (lf 1695887) (lf 1695887)) (node (lf 1089973376418857106) (lf 108858899685446) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14631469212) (lf 1098969576328445988) (lf 14631469212) (lf 14631469212)) (lf 8658067577)) (node (node (lf 18143619751945) (lf 954857685445673004) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 846751500763267080) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 1044926379994775590) (lf 16577781959) (lf 16577781959)) (lf 3309875)) (node (node (lf 1318945) (lf 138555109113976) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442498) (lf 909804095509135372) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13577380161132323209264) (lf 6936804531906789441586) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3539313) (lf 90117) (lf 90117)) (node (lf 6509830169) (lf 1135020364117311566) (lf 6509830169) (lf 6509830169)) (node (lf 57729259987013) (lf 9002758782482003574796) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990771) (lf 9002857882564526833714) (lf 1990771) (lf 1990771))) (node (node (lf 40134926082057) (lf 9664102416) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772000427) (lf 101161445556260) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 765693307761541140) (lf 1744981) (lf 1744981)) (node (lf 16712130793) (lf 945863681135755332) (lf 16712130793) (lf 16712130793))) (node (node (lf 10035172900632860393480) (lf 954848889352650780) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 1044946171204460618) (lf 64325255864371) (lf 64325255864371)) (node (lf 794719) (lf 891806189405683748) (lf 794719) (lf 794719)) (lf 8657969249)) (node (node (lf 10330428900450345598984) (lf 1080963973643681844) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 102816351084699) (lf 1044909887320358920) (lf 102816351084699) (lf 102816351084699)) (node (lf 62129454243913) (lf 846767996659007526) (lf 62129454243913) (lf 62129454243913)) (lf 3277113))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 882780300131205128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053962173398212802) (lf 9002812825677532119052) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 7231970454783723536440) (lf 2007157) (lf 2007157))) (node (node (lf 5033271307) (lf 11274616856) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723179) (lf 882796792805621798) (lf 59927477723179) (lf 59927477723179)) (node (lf 1745045) (lf 8560090972305744085012) (lf 1745045) (lf 1745045)) (node (lf 8255135803) (lf 9002956974950468698186) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 100066832859176) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 6789032397843495747592) (lf 64324987297813) (lf 64324987297813)) (node (lf 106994141370981130044981282) (lf 891810587452260388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449)) (node (node (lf 1286173) (lf 981897974504865844) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 7231970428395444469768) (lf 33538661785629) (lf 33538661785629)) (node (lf 1117024664621465828) (lf 846770195682263082) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 13087637548) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 1004403881369075724) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714439) (lf 9002893890470824935436) (lf 16040714439) (lf 16040714439)) (node (lf 1135043461982863588) (lf 909828287046959160) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946296333) (lf 589848) (lf 1946296333) (lf 1946296333)) (node (lf 103365704237196) (lf 1004410481391730744) (lf 103365704237196) (lf 103365704237196)) (node (lf 135804116164807) (lf 846758101054357524) (lf 135804116164807) (lf 135804116164807)) (lf 14020102025499227553852)) (node (node (lf 46732801155093) (lf 1080956277062631464) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986675685277862) (lf 7231790284410349322248) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7315726437) (lf 909830483788398628) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 103914654638229) (lf 116560715481146) (lf 103914654638229) (lf 103914654638229)) (node (lf 516151) (lf 909801898767892488) (lf 516151) (lf 516151)) (node (lf 7584194667) (lf 1044936275599491120) (lf 7584194667) (lf 7584194667)) (lf 3342675))) (node (node (node (lf 11208302727) (lf 702640708586242064) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 1004403881905946644) (lf 57728185999369) (lf 57728185999369)) (node (lf 102157552558725185994768402) (lf 81367081975828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880247) (lf 8560199080687033729084) (lf 16577880247) (lf 16577880247))) (node (node (lf 774704907479523460) (lf 8855193845887406506012) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1369155862660448272) (lf 945863680263340100) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16846119115) (lf 1044916484659019796) (lf 16846119115) (lf 16846119115)) (lf 2105595)) (node (node (lf 1677910035) (lf 116559775957036) (lf 1677910035) (lf 1677910035)) (node (lf 136901614297257) (lf 945830694041714696) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047274567) (lf 945866977925742628) (lf 7047274567) (lf 7047274567)) (lf 3424553)) (node (node (lf 516111) (lf 131955623329876) (lf 516111) (lf 516111)) (node (lf 1026937276495052932) (lf 8559955859918876213260) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958123) (lf 108858899480624) (lf 1958123) (lf 1958123)) (lf 3162467)))) (node (node (node (node (lf 155659) (lf 3342709) (lf 155659) (lf 155659)) (node (lf 303139) (lf 1135024762163822678) (lf 303139) (lf 303139)) (node (lf 1477237857281687620) (lf 765688909715030028) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8255332435) (lf 8560172053591711318066) (lf 8255332435) (lf 8255332435))) (node (node (lf 79791760605869320014209030) (lf 9150404794865009737744) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12550758539) (lf 122608700391460) (lf 12550758539) (lf 12550758539)) (node (lf 64327135043605) (lf 882786895388868628) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018101) (lf 1098986069003436100) (lf 17249018101) (lf 17249018101))) (node (node (lf 10035244966473436856328) (lf 774711499716657192) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 29140480991253) (lf 1044950569250971730) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827035) (lf 101158828245028) (lf 1827035) (lf 1827035)) (lf 141304157634800)) (node (node (lf 6107144219) (lf 14227767348) (lf 6107144219) (lf 6107144219)) (node (lf 846779546229620890) (lf 7231925392399170682888) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 62129453998121) (lf 9002920926362240368678) (lf 62129453998121) (lf 62129453998121)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 12282306727) (lf 945830694914506760) (lf 12282306727) (lf 12282306727)) (node (lf 8634058124478159274122) (lf 828739304498331660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434676557187077582389332) (lf 846777892263657528) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5033517067) (lf 11543085080) (lf 5033517067) (lf 5033517067)) (node (lf 59926672416805) (lf 93465736896554) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443416773) (lf 7231952420594004721684) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 1044950569519480914) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 113260972589096) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 7453115184498247565320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876163) (lf 97863783039012) (lf 1876163) (lf 1876163)) (lf 3375377)) (node (node (lf 85835946946058649289785356) (lf 138546787385396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11658900734476825231388) (lf 8560136001704948105224) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1117024664621465768) (lf 9002902914162754109482) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 1597492) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 909804096918732812) (lf 31338833174537) (lf 31338833174537)) (node (lf 1966286) (lf 9002902897670079692812) (lf 1966286) (lf 1966286)) (node (lf 1135043461982748884) (lf 9003056044246666379320) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 86321394720907) (lf 14630469656) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040419495) (lf 101162318291000) (lf 16040419495) (lf 16040419495)) (node (lf 1753300) (lf 7748515297854340235284) (lf 1753300) (lf 1753300)) (lf 16980598973)) (node (node (lf 83418980840614172431630340) (lf 819749693805723692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 8559955857719852957704) (lf 1515577) (lf 1515577)) (node (lf 7852630117) (lf 1098981670956531748) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 12684894365) (lf 138550948364346) (lf 12684894365) (lf 12684894365)) (node (lf 680003) (lf 1044909887589253128) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 891816085010481200) (lf 68727060930605) (lf 68727060930605)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 954842291477086224) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 891794096455729172) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953392339) (lf 882786895388770324) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 1044938474891575356) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 10469408796) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 107759388057668) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855771) (lf 91262686642212) (lf 138003407855771) (lf 138003407855771)) (lf 2056439)) (node (node (lf 12282159251) (lf 131952938975276) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475176) (lf 747672308155727880) (lf 136351858475176) (lf 136351858475176)) (node (lf 6912794663) (lf 1044950569250865188) (lf 6912794663) (lf 6912794663)) (lf 3309867)) (node (node (lf 1319055) (lf 14630518874) (lf 1319055) (lf 1319055)) (node (lf 56630687899719) (lf 765688905285795852) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974385) (lf 111057922768944) (lf 1974385) (lf 1974385)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 1004384089891045384) (lf 1368227) (lf 1368227)) (node (lf 6107553867) (lf 882782497342357516) (lf 6107553867) (lf 6107553867)) (node (lf 16443662547) (lf 9002902918560800620594) (lf 16443662547) (lf 16443662547))) (node (node (lf 756683911430455428) (lf 136349106503696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1417261) (lf 122609103093796) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 81371108605972) (lf 14295916741) (lf 14295916741)) (node (lf 17249018089) (lf 9002920943954426413126) (lf 17249018089) (lf 17249018089))) (node (node (lf 88520417976457) (lf 9150359772062875484200) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538930286613) (lf 1099005860212703327) (lf 33538930286613) (lf 33538930286613)) (node (lf 193520556818464) (lf 111055640854564) (lf 193520556818464) (lf 193520556818464)) (lf 3219847)) (node (node (lf 12550643867) (lf 16107044916) (lf 12550643867) (lf 12550643867)) (node (lf 1126002723126591642) (lf 6936804508817045258248) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 108807751456828358694338600) (lf 846770192460939306) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260741))) (node (node (node (lf 4630585349) (lf 774698303698001936) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 1098953083654234120) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315431437) (lf 7748479264659274694668) (lf 7315431437) (lf 7315431437)) (node (lf 112434676543674628493180980) (lf 7748515317645549535288) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13624254603) (lf 4832264216) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 7248535600) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 8560117993903508357140) (lf 1761367) (lf 1761367)) (lf 16846250171)) (node (node (lf 14161207443) (lf 131952670539816) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 9002641686692668473352) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892547) (lf 891813885987192868) (lf 1892547) (lf 1892547)) (lf 3178773)) (node (node (lf 10478020865789331144716) (lf 119858981978166) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 139100905906333) (lf 7748515291257270468616) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315742763) (lf 828760191729549360) (lf 7315742763) (lf 7315742763)) (lf 3391821))) (node (node (node (lf 2617319431) (lf 1597512) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 76973062479884) (lf 26940786647049) (lf 26940786647049)) (node (lf 16107815056) (lf 9002920912068589207564) (lf 16107815056) (lf 16107815056)) (node (lf 8121147479) (lf 7748515319844572790844) (lf 8121147479) (lf 8121147479))) (node (node (lf 95117487743109) (lf 16912449560) (lf 95117487743109) (lf 95117487743109)) (node (lf 15973269646) (lf 909830485197799484) (lf 15973269646) (lf 15973269646)) (node (lf 2031828) (lf 7453376399873705295892) (lf 2031828) (lf 2031828)) (lf 16980549821)) (node (node (lf 117108525670533) (lf 981879282806980652) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772715033) (lf 765686706262540296) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564517) (lf 1044942872669356068) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 12684861581) (lf 14630469704) (lf 12684861581) (lf 12684861581)) (node (lf 1728707) (lf 6272559594774731063308) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 891820483057057840) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 1122313) (lf 6346436645261274316816) (lf 1122313) (lf 1122313)) (node (lf 127554691580040) (lf 945837291984273428) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605361377491) (lf 81371108507668) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943288) (lf 8560181070686570725444) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892706443) (lf 10469572636) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 945864779774967878) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16980336797) (lf 909818389160312868) (lf 16980336797) (lf 16980336797)) (lf 1958111)) (node (node (lf 14429905047) (lf 1080958476085690412) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 765686710691774472) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 134148204101668) (lf 15638257831) (lf 15638257831)) (lf 3326257)) (node (node (lf 1237135) (lf 16912449632) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 846753699786424332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577380161132323242088) (lf 127550597431344) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 122604673695752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979607051) (lf 1044912086343614476) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846315731) (lf 8560235103986494619698) (lf 16846315731) (lf 16846315731))) (node (node (lf 92368641532038) (lf 85768349646872) (lf 92368641532038) (lf 92368641532038)) (node (lf 59926672416811) (lf 7248273444) (lf 59926672416811) (lf 59926672416811)) (node (lf 16443416787) (lf 7231925398996240449556) (lf 16443416787) (lf 16443416787)) (node (lf 9445854497302812360888) (lf 9003056051943247773766) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720655664502898824) (lf 92363808997416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325255864341) (lf 5460866824533992112136) (lf 64325255864341) (lf 64325255864341)) (node (lf 942181) (lf 134148203610148) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 12550627467) (lf 116553870278708) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 7748461248061741924360) (lf 68723570860085) (lf 68723570860085)) (node (lf 136905372803301) (lf 93465736511530) (lf 136905372803301) (lf 136905372803301)) (lf 3211591))) (node (node (node (lf 2483200005) (lf 92369916067880) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 1004384090159480844) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339945998) (lf 7305793435686459179020) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028069) (lf 8560181064089500958776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 138546787024920) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059277) (lf 1004410480989077554) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134423) (lf 7305757411287486660628) (lf 14430134423) (lf 14430134423)) (lf 68727329366077)) (node (node (lf 7748434236364146507923) (lf 92365419773992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 666607514862911496) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 101162317971492) (lf 1990851) (lf 1990851)) (lf 3375385)) (node (node (lf 103914386186381) (lf 138550679928886) (lf 103914386186381) (lf 103914386186381)) (node (lf 1135011022429847708) (lf 891787500258377736) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16846250187) (lf 882806686598234160) (lf 16846250187) (lf 16846250187)) (lf 3195219))) (node (node (node (lf 4764917767) (lf 1597536) (lf 4764917767) (lf 4764917767)) (node (lf 57727112224777) (lf 122605478903828) (lf 57727112224777) (lf 57727112224777)) (node (lf 63227757764691) (lf 1044912086612508684) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130791) (lf 7748524327043827548220) (lf 16712130791) (lf 16712130791))) (node (node (lf 702640716170477700) (lf 756690502795198492) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695672337) (lf 891820484734795844) (lf 62125695672337) (lf 62125695672337)) (node (lf 12765696389844702937114) (lf 8560199058696801173524) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1007735)) (node (node (lf 116558232961156) (lf 100067101294636) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279119913) (lf 846751500763168776) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443547845) (lf 945864778902454308) (lf 16443547845) (lf 16443547845)) (lf 3162407)) (node (node (lf 270351) (lf 16912449608) (lf 270351) (lf 270351)) (node (lf 125908377182341) (lf 6936642381429482881036) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175194343) (lf 107759387836464) (lf 16175194343) (lf 16175194343)) (lf 3473761))) (node (node (node (lf 40133852209159) (lf 774698304234946576) (lf 40133852209159) (lf 40133852209159)) (node (lf 10994736873683535806474) (lf 81371108990996) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8043744303020015894674) (lf 747678909252026388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710125199416) (lf 8560199085085080240196) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1187857) (lf 10469769244) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 1098987168514957382) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138553096568988) (lf 93461709930532) (lf 138553096568988) (lf 138553096568988)) (lf 8658067569)) (node (node (lf 31337759285257) (lf 963864884700430380) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 882780298319101960) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781927) (lf 91266713255974) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 2214830105) (lf 116554675683400) (lf 2214830105) (lf 2214830105)) (node (lf 963883583311200390) (lf 945832893064970252) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577380161132188991536) (lf 7231952437086679138354) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3408241))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 155653) (lf 155653)) (node (lf 6509830161) (lf 963886874932985940) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 765688905688498188) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852679251) (lf 7305793456577180106802) (lf 7852679251) (lf 7852679251))) (node (node (lf 79790579942186610048679940) (lf 79169669464080) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102815948431499) (lf 122607894986788) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158341) (lf 801722100888240148) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456441) (lf 9002956971651933814852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10035244958226898321416) (lf 774711498374479912) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 33538661834789) (lf 111057922941002) (lf 33538661834789) (lf 33538661834789)) (node (lf 778331) (lf 1044928579017981988) (lf 778331) (lf 778331)) (lf 17249050873)) (node (node (lf 10330428900450345582600) (lf 12482723892) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001260109995) (lf 74774038839304) (lf 138001260109995) (lf 138001260109995)) (node (lf 66527500754985) (lf 8560172046994641551398) (lf 66527500754985) (lf 66527500754985)) (lf 3359035))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 1004410478170505224) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 7231952416195958210572) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867093) (lf 7305757431078695960632) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885804043) (lf 92363808899096) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 1004410480183771174) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443416773) (lf 801722104780570644) (lf 16443416773) (lf 16443416773)) (node (lf 16980599027) (lf 1044946171472969802) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 819747495990444072) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 6936606350433440595976) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 909824986230177828) (lf 1892581) (lf 1892581)) (lf 3326217)) (node (node (lf 15944730714125) (lf 963886874261880884) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810925) (lf 7305757404690416893960) (lf 68723570810925) (lf 68723570810925)) (node (lf 9150666052579048063144) (lf 8560172049193664806954) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424585))) (node (node (node (lf 13221568645) (lf 426019) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061863) (lf 846753702135431180) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165199) (lf 7748524300655548481548) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982863572) (lf 9002920936257845018680) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3020038157) (lf 13825064984) (lf 3020038157) (lf 3020038157)) (node (lf 103365704237196) (lf 1004411580903374904) (lf 103365704237196) (lf 103365704237196)) (node (lf 9076798001593970114710) (lf 9002857866071852417044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020102025498824900668)) (node (node (lf 46732801187861) (lf 1116985074618466344) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685277846) (lf 7305577260705321746440) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7852597349) (lf 945859281344233508) (lf 7852597349) (lf 7852597349)) (lf 3490077)) (node (node (lf 10805813397) (lf 117660227125306) (lf 10805813397) (lf 10805813397)) (node (lf 565315) (lf 9002920909869565952008) (lf 565315) (lf 565315)) (node (lf 8389501035) (lf 101162317971504) (lf 8389501035) (lf 8389501035)) (lf 3375445))) (node (node (node (lf 13355786375) (lf 774698303697911824) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 1004406080929234964) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 102158438002440724053245970) (lf 801722100888141844) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 909830486070214716) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171471) (lf 774704901304713244) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 1004418178778546244) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698504347) (lf 9003056024455457079316) (lf 14698504347) (lf 14698504347)) (lf 2105591)) (node (node (lf 1677910023) (lf 117659287601196) (lf 1677910023) (lf 1677910023)) (node (lf 12416630952) (lf 1044909887320260616) (lf 12416630952) (lf 12416630952)) (node (lf 7047274535) (lf 1044946171204288548) (lf 7047274535) (lf 7047274535)) (lf 3162411)) (node (node (lf 86441664369572614215221262) (lf 136353669906516) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 666609717912698892) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911055) (lf 1098987168514752560) (lf 16040911055) (lf 16040911055)) (lf 3195235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1135026961187078234) (lf 319523) (lf 319523)) (node (lf 1477237857281687560) (lf 9002776796880513089548) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7718199347) (lf 9002893911361545863218) (lf 7718199347) (lf 7718199347))) (node (node (lf 79791760605869320014209028) (lf 9664266256) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15772115115) (lf 108858027065380) (lf 15772115115) (lf 15772115115)) (node (lf 1531287650685304900) (lf 891794094777827348) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 141303956283577) (lf 7748542346939895201862) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 79724190736521) (lf 7822194198753371848744) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 115455969452114) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827031) (lf 103358119936036) (lf 1827031) (lf 1827031)) (lf 3162371)) (node (node (lf 6107389979) (lf 14362001460) (lf 6107389979) (lf 6107389979)) (node (lf 1126003273486450858) (lf 7453286321284087955464) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 66527500509225) (lf 9003056034351061729318) (lf 66527500509225) (lf 66527500509225)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 1004418174752014344) (lf 11342766215) (lf 11342766215)) (node (lf 7315480645) (lf 9002839847275296391180) (lf 7315480645) (lf 7315480645)) (node (lf 112434676557187077582389300) (lf 9002857885863061717048) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9597722763) (lf 94562832187416) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350157) (lf 1098971775352168490) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295802005) (lf 7305739396888977145876) (lf 14295802005) (lf 14295802005)) (node (lf 16846315739) (lf 1098993765584830546) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 116559507521576) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 7748263089678137262088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 1098976173398310948) (lf 1876131) (lf 1876131)) (lf 3440913)) (node (node (lf 10477894764999764770828) (lf 1135039055815114804) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 103916399599773) (lf 846751503984590856) (lf 103916399599773) (lf 103916399599773)) (node (lf 1117024664621449384) (lf 1044928579286925354) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3195211))) (node (node (node (lf 882786900221427845) (lf 116553870114851) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57728185999399) (lf 1004413776973873164) (lf 57728185999399) (lf 57728185999399)) (node (lf 1687696) (lf 7748542315054057996300) (lf 1687696) (lf 1687696)) (node (lf 2023543) (lf 1098979471933669432) (lf 2023543) (lf 2023543))) (node (node (lf 95117487743115) (lf 786456) (lf 95117487743115) (lf 95117487743115)) (node (lf 11409866894) (lf 122607895412792) (lf 11409866894) (lf 11409866894)) (node (lf 16644751572) (lf 8560172037099036901396) (lf 16644751572) (lf 16644751572)) (lf 17249050869)) (node (node (lf 83418980840616371454885892) (lf 11543150636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772813353) (lf 666607518889443336) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315693637) (lf 891820483057057828) (lf 7315693637) (lf 7315693637)) (lf 3522847)) (node (node (lf 103914386137229) (lf 981886979791339578) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 9003056017858387312648) (lf 1614019) (lf 1614019)) (node (lf 7584194605) (lf 1044938474622779440) (lf 7584194605) (lf 7584194605)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 1116971880478343184) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 1004411578487455764) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605092925651) (lf 891794094777729044) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528440393833) (lf 9003056046445689634876) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1187983) (lf 85768349843484) (lf 1187983) (lf 1187983)) (node (lf 92487031319405306755432466) (lf 1098986069003329604) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956382669815962) (lf 828753594659684388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056431)) (node (node (lf 14429642899) (lf 136350985551916) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475176) (lf 8560036922513145774088) (lf 136351858475176) (lf 136351858475176)) (node (lf 16040927463) (lf 115455969345572) (lf 16040927463) (lf 16040927463)) (lf 3326251)) (node (node (lf 1269911) (lf 131956025983066) (lf 1269911) (lf 1269911)) (node (lf 47833655336967) (lf 76969035464716) (lf 47833655336967) (lf 47833655336967)) (node (lf 62129856946281) (lf 1098989367538040880) (lf 62129856946281) (lf 62129856946281)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 74773166325768) (lf 1400995) (lf 1400995)) (node (lf 7181295691) (lf 891789696731316236) (lf 7181295691) (lf 7181295691)) (node (lf 16443662515) (lf 7748542335944778924082) (lf 16443662515) (lf 16443662515))) (node (node (lf 79174032212100) (lf 138548129792016) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131685) (lf 115455096930340) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443416787) (lf 1098959680723877908) (lf 16443416787) (lf 16443416787)) (node (lf 141303956185273) (lf 945864780647383110) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731940489) (lf 819747494782468136) (lf 9731940489) (lf 9731940489)) (node (lf 64325524332597) (lf 1099005867393450088) (lf 64325524332597) (lf 64325524332597)) (node (lf 1585337444088922144) (lf 115454224236580) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3285391)) (node (node (lf 14698127515) (lf 16643981364) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 7231952413996934955016) (lf 1548349) (lf 1548349)) (node (lf 136905372803303) (lf 882798990016774186) (lf 136905372803303) (lf 136905372803303)) (lf 3293509))) (node (node (node (lf 1409392645) (lf 1597464) (lf 1409392645) (lf 1409392645)) (node (lf 12282290311) (lf 1098953083654496264) (lf 12282290311) (lf 12282290311)) (node (lf 182526178574348) (lf 8560136003903971360780) (lf 182526178574348) (lf 182526178574348)) (node (lf 112434676557187076642734132) (lf 8560172056890246201400) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13624270987) (lf 116553870114840) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723173) (lf 134148203995184) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248573974) (lf 828743702544842772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846119099)) (node (node (lf 12013756563) (lf 136350717116456) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 666607514057605128) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892515) (lf 909828284765110308) (lf 1892515) (lf 1892515)) (lf 3277077)) (node (node (lf 10478020867438799912972) (lf 12214599734) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 103916332482716) (lf 8560172030501967134728) (lf 103916332482716) (lf 103916332482716)) (node (lf 7181262891) (lf 882803388063301680) (lf 7181262891) (lf 7181262891)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 13826023502) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 122604942622732) (lf 57727649128485) (lf 57727649128485)) (node (lf 1966224) (lf 8560235083095773691916) (lf 1966224) (lf 1966224)) (node (lf 8121147447) (lf 8560172059089269456956) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293082253) (lf 116554675683352) (lf 95118293082253) (lf 95118293082253)) (node (lf 130853293572238) (lf 103361341546556) (lf 130853293572238) (lf 130853293572238)) (node (lf 1794139) (lf 8560181044298291658772) (lf 1794139) (lf 1794139)) (lf 1153060609606975676)) (node (node (lf 85771907383428) (lf 94564442865708) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136297) (lf 74770012209160) (lf 66524279136297) (lf 66524279136297)) (node (lf 6778560549) (lf 107759387836452) (lf 6778560549) (lf 6778560549)) (lf 3260709)) (node (node (lf 6936696433977169445004) (lf 786504) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 666609713886167052) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 909834881834975280) (lf 7584211047) (lf 7584211047)) (lf 3375457))) (node (node (node (lf 13745036271623) (lf 756683905725431824) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 1044916484390510612) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410953375891) (lf 1098959680723779604) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515448) (lf 891820485607211076) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1171591) (lf 116558702215196) (lf 1171591) (lf 1171591)) (node (lf 1089973376620322978) (lf 1004418178912763974) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16980287645) (lf 1044926379994693668) (lf 16980287645) (lf 16980287645)) (lf 1153058960071049438)) (node (node (lf 963870385950048390) (lf 1116987273641525292) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487963) (lf 9002776794681489833992) (lf 33539064487963) (lf 33539064487963)) (node (lf 16040911047) (lf 828753594659766310) (lf 16040911047) (lf 16040911047)) (lf 3162419)) (node (node (lf 1826959) (lf 136355548954736) (lf 1826959) (lf 1826959)) (node (lf 98531217821732469624815622) (lf 882782497342259212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13577312605488510992432) (lf 1099005860212703280) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 801715506838388744) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99740291233317385788735498) (lf 76973062094860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315699) (lf 9002956961756329164850) (lf 16846315699) (lf 16846315699))) (node (node (lf 92368641532036) (lf 774711497837576216) (lf 92368641532036) (lf 92368641532036)) (node (lf 33538124898341) (lf 7248535588) (lf 33538124898341) (lf 33538124898341)) (node (lf 14295916693) (lf 7305712375291212873748) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 1098987168515063878) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 954855485616848936) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 630578717038575624) (lf 33538661720085) (lf 33538661720085)) (node (lf 876647) (lf 828760191729549348) (lf 876647) (lf 876647)) (lf 3178761)) (node (node (lf 14698111115) (lf 119852807815220) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 8560117987306438590472) (lf 33539064438813) (lf 33539064438813)) (node (lf 132506789388457) (lf 7231925411090868355114) (lf 132506789388457) (lf 132506789388457)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 11543085091) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 76972189581324) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 7748515293456293724172) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028053) (lf 891813888537444408) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1155085) (lf 12214255640) (lf 1155085) (lf 1155085)) (node (lf 103365704237196) (lf 1099000916571226162) (lf 103365704237196) (lf 103365704237196)) (node (lf 16577650887) (lf 7453331363877431509012) (lf 16577650887) (lf 16577650887)) (lf 14020102025499227619436)) (node (node (lf 1220629) (lf 1080956277062434856) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 6567707497755597504520) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 1098979471933243428) (lf 1990819) (lf 1990819)) (lf 3424537)) (node (node (lf 10537361549) (lf 100062001168438) (lf 10537361549) (lf 10537361549)) (node (lf 1135011022429847708) (lf 9002902895471056437256) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16846250155) (lf 891813885987192880) (lf 16846250155) (lf 16846250155)) (lf 3227987))) (node (node (node (lf 4765048839) (lf 16107724912) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061833) (lf 747678908379611156) (lf 31339370061833) (lf 31339370061833)) (node (lf 63228026200147) (lf 9003056020057410568204) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130775) (lf 8560181066288524214332) (lf 16712130775) (lf 16712130775))) (node (node (lf 774698310208405636) (lf 92369446043676) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695639569) (lf 1004411581708681284) (lf 62125695639569) (lf 62125695639569)) (node (lf 14698569931) (lf 909808495837659156) (lf 14698569931) (lf 14698569931)) (lf 1007727)) (node (node (lf 954848892909928580) (lf 102266124582956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279119897) (lf 882780298319003656) (lf 66524279119897) (lf 66524279119897)) (node (lf 134155989721284) (lf 1044943972181000228) (lf 134155989721284) (lf 134155989721284)) (lf 3211559)) (node (node (lf 221207) (lf 13825212494) (lf 221207) (lf 221207)) (node (lf 125358554259650) (lf 7231790286609372577804) (lf 125358554259650) (lf 125358554259650)) (node (lf 16175194319) (lf 1098986069003108400) (lf 16175194319) (lf 16175194319)) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 94567664025616) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 122605479493652) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929188018558074372242) (lf 9002758786880050085908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554793) (lf 909834884116725828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 26939175854089) (lf 131951865233436) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538930286643) (lf 1099000917913403462) (lf 33538930286643) (lf 33538930286643)) (node (lf 16913219740) (lf 828755793682972708) (lf 16913219740) (lf 16913219740)) (lf 8658067553)) (node (node (lf 10330320810210796666888) (lf 981879283209945132) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399648923) (lf 891787497708060680) (lf 103916399648923) (lf 103916399648923)) (node (lf 15503777959) (lf 7231925408891845099558) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 2214830097) (lf 117654187327560) (lf 2214830097) (lf 2214830097)) (node (lf 1035941177349128326) (lf 1044912086343516172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194345) (lf 828760195219259442) (lf 16175194345) (lf 16175194345)) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 981901273442500692) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 7231889365801174908940) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679219) (lf 7453367409167124955186) (lf 7852679219) (lf 7852679219))) (node (node (lf 79791760605864921497911300) (lf 954842291477315600) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 122608163455012) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734814781461) (lf 828743699055116308) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130745) (lf 1044942872938086468) (lf 16712130745) (lf 16712130745))) (node (node (lf 10035244966473436872716) (lf 6715389554328785485864) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 33538661834773) (lf 122609103372362) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 93465736462372) (lf 778327) (lf 778327)) (lf 17249050865)) (node (node (lf 1269787) (lf 589876) (lf 1269787) (lf 1269787)) (node (lf 138001260109979) (lf 1098953083654111240) (lf 138001260109979) (lf 138001260109979)) (node (lf 66528037642313) (lf 9002902911963730853926) (lf 66528037642313) (lf 66528037642313)) (lf 3506491))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 891787499385962504) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1053955576127045770) (lf 7305739392490930634764) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867061) (lf 7453331383668640809016) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033287691) (lf 1080956277062172696) (lf 5033287691) (lf 5033287691)) (node (lf 33538393350181) (lf 1044926379995160614) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295802005) (lf 9002812830075578630164) (lf 14295802005) (lf 14295802005)) (node (lf 16980599019) (lf 9003056054142271029322) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 102265856147496) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 7231754255613330292744) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 945853783786012708) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 18143888187405) (lf 116554675683380) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810909) (lf 7453331357280361742344) (lf 68723570810909) (lf 68723570810909)) (node (lf 1080992019110461608) (lf 882798992701292586) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457353))) (node (node (node (lf 10000375941) (lf 1335348) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 882782499154460684) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092016033906830) (lf 8560181039900245147660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027414004498644) (lf 8560235107285029503032) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3020136461) (lf 14227767320) (lf 3020136461) (lf 3020136461)) (node (lf 12617883788) (lf 1004418177973239864) (lf 12617883788) (lf 12617883788)) (node (lf 16711868629) (lf 7305793440084505690132) (lf 16711868629) (lf 16711868629)) (lf 16980599029)) (node (node (lf 83417800140907063963435012) (lf 9150666016837537234984) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675685179542) (lf 7453151213295266594824) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7047258181) (lf 1044938474622779428) (lf 7047258181) (lf 7047258181)) (lf 3522845)) (node (node (lf 103914654638221) (lf 12483035194) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 945830695786921992) (lf 581699) (lf 581699)) (node (lf 68726792478765) (lf 1098979471933243440) (lf 68726792478765) (lf 68726792478765)) (lf 3490133))) (node (node (node (lf 11208351879) (lf 79168327057424) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 882786897200971796) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020455122562727954) (lf 828743699055018004) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 8560235109484052758588) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 94568469331996) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 1044942872669356095) (lf 1466419) (lf 1466419)) (node (lf 16846119067) (lf 1098959680724369428) (lf 16846119067) (lf 16846119067)) (lf 2105583)) (node (node (lf 3691192343) (lf 119858310889516) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475176) (lf 74774038741000) (lf 136351858475176) (lf 136351858475176)) (node (lf 7449927751) (lf 111057922768932) (lf 7449927751) (lf 7449927751)) (lf 3195179)) (node (node (lf 1319067) (lf 138552693194836) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 9002677717688710758412) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 945866977925742640) (lf 1958119) (lf 1958119)) (lf 3260771)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 630578720997998600) (lf 352291) (lf 352291)) (node (lf 1477237857281671176) (lf 828739301008605196) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16577896691) (lf 7453376416366379712562) (lf 16577896691) (lf 16577896691))) (node (node (lf 92918464454791) (lf 9664462864) (lf 92918464454791) (lf 92918464454791)) (node (lf 15771984011) (lf 122608834625572) (lf 15771984011) (lf 15771984011)) (node (lf 1531287650685190164) (lf 909808493555744788) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712114409) (lf 8560199086184591867974) (lf 16712114409) (lf 16712114409))) (node (node (lf 9731956877) (lf 774711501327269928) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412501) (lf 1098993765584724050) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827023) (lf 107756703318052) (lf 1827023) (lf 1827023)) (lf 3187075)) (node (node (lf 10537361555) (lf 14630469684) (lf 10537361555) (lf 10537361555)) (node (lf 1126003273486450842) (lf 7748434226463977652232) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 108807751488355205487820840) (lf 1098969576329019430) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 15503532199) (lf 1044909887320743944) (lf 15503532199) (lf 15503532199)) (node (lf 5033730061) (lf 7231970430594467725324) (lf 5033730061) (lf 5033730061)) (node (lf 112434676557187077582258228) (lf 7305793459875714990136) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10403029131) (lf 954857684640038936) (lf 10403029131) (lf 10403029131)) (node (lf 59927477755949) (lf 107758515421232) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443416725) (lf 7453313349478921994260) (lf 16443416725) (lf 16443416725)) (node (lf 16846315707) (lf 1099005860212736104) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 117659019165736) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 8559919828922833928200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 846777889042399268) (lf 1925351) (lf 1925351)) (lf 3457297)) (node (node (lf 10478020867438799962132) (lf 12214403126) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 139100906021037) (lf 9002857859474782650376) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925227) (lf 9003056036550084984874) (lf 1925227) (lf 1925227)) (lf 3244363))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 945832893937762316) (lf 57727112241161) (lf 57727112241161)) (node (lf 16107815056) (lf 8560199054298754662412) (lf 16107815056) (lf 16107815056)) (node (lf 8121147507) (lf 7305793462074738245692) (lf 8121147507) (lf 8121147507))) (node (node (lf 95118293049483) (lf 16107044888) (lf 95118293049483) (lf 95118293049483)) (node (lf 15973302438) (lf 1099000916973879352) (lf 15973302438) (lf 15973302438)) (node (lf 16644751572) (lf 882786898073387028) (lf 16644751572) (lf 16644751572)) (lf 141304224719037)) (node (node (lf 83418980840616371656237060) (lf 94562832252972) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772813337) (lf 9002677715489687502856) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315693605) (lf 909834881834975268) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 10537312397) (lf 13825065032) (lf 10537312397) (lf 10537312397)) (node (lf 1630403) (lf 1098953083654602760) (lf 1630403) (lf 1630403)) (node (lf 8389500973) (lf 103361341259824) (lf 8389500973) (lf 8389500973)) (lf 3440987))) (node (node (node (lf 13356032135) (lf 702640710196887568) (lf 13356032135) (lf 13356032135)) (node (lf 101166412513416) (lf 909808494965243924) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 909808493555646484) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926621122665) (lf 1098981670956924988) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892722831) (lf 100066027552796) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 1099000917779185732) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980336853) (lf 846767993437601828) (lf 16980336853) (lf 16980336853)) (lf 2023663)) (node (node (lf 12282159239) (lf 138550008840236) (lf 12282159239) (lf 12282159239)) (node (lf 16644513960) (lf 9002758780282980319240) (lf 16644513960) (lf 16644513960)) (node (lf 16577798375) (lf 127550597431332) (lf 16577798375) (lf 16577798375)) (lf 3211569)) (node (node (lf 1269903) (lf 16107044960) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 801717702841630732) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 70926084186217) (lf 115455969345584) (lf 70926084186217) (lf 70926084186217)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 122604673597448) (lf 1466531) (lf 1466531)) (node (lf 7181393995) (lf 909804095509233676) (lf 7181393995) (lf 7181393995)) (node (lf 16577880275) (lf 8560199075189475590194) (lf 16577880275) (lf 16577880275))) (node (node (lf 756683911430455428) (lf 9298113855443775946768) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538393350187) (lf 122609640030244) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916693) (lf 6789203541226405904404) (lf 14295916693) (lf 14295916693)) (node (lf 17249018041) (lf 9002956972751445442630) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805715085) (lf 837761893560385576) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 134148204101727) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585337444088922144) (lf 127550328537124) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3293443)) (node (node (lf 12550627475) (lf 16912449588) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 7305739390291907379208) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789404841) (lf 891806189405732906) (lf 132506789404841) (lf 132506789404841)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 13087506460) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 1099000913752653832) (lf 15503646887) (lf 15503646887)) (node (lf 182526178525196) (lf 846753703007846412) (lf 182526178525196) (lf 182526178525196)) (node (lf 139104933028083) (lf 882806689282687032) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476885643) (lf 6442876952) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 1004403883919212594) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134471) (lf 9002839851673342902292) (lf 14430134471) (lf 14430134471)) (lf 9298289549712696230074)) (node (node (lf 14161240211) (lf 138549740404776) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 6124985639985762959368) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990891) (lf 945857082320945188) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 86322065875085) (lf 131953610063926) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150198956) (lf 882780301003620360) (lf 138551150198956) (lf 138551150198956)) (node (lf 16040943819) (lf 1098976173398310960) (lf 16040943819) (lf 16040943819)) (lf 3490127))) (node (node (node (lf 2617368583) (lf 14228676692) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 1098955282677489676) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 945832894810177548) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 882808888305942588) (lf 7986667575) (lf 7986667575))) (node (node (lf 95118293049477) (lf 1135023662652096536) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055115281) (lf 1098981670956818492) (lf 26941055115281) (lf 26941055115281)) (node (lf 67626072694859) (lf 891794097328144404) (lf 67626072694859) (lf 67626072694859)) (lf 1056887)) (node (node (lf 954848892909928580) (lf 1080958476085526572) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136281) (lf 801715503818375176) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443580645) (lf 1098986069003108388) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 270363) (lf 16107044936) (lf 270363) (lf 270363)) (node (lf 5704851525) (lf 6567707499954620760076) (lf 5704851525) (lf 5704851525)) (node (lf 7584211023) (lf 945863679390810160) (lf 7584211023) (lf 7584211023)) (lf 3408225))) (node (node (node (lf 40133315338247) (lf 92368640737296) (lf 40133315338247) (lf 40133315338247)) (node (lf 127555698237576) (lf 1044957719029415956) (lf 127555698237576) (lf 127555698237576)) (node (lf 133605092909203) (lf 6936723450620822208532) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872496543863466164280) (lf 9002902928456405270596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13892706439) (lf 117658213859356) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177395601554) (lf 1044943972181205062) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16913219796) (lf 91266713174052) (lf 16913219796) (lf 16913219796)) (lf 2105473)) (node (node (lf 13745439023113) (lf 1135001672419442732) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 828737101985349640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 882796790993518630) (lf 16040911015) (lf 16040911015)) (lf 3227955)) (node (node (lf 999887088542466190) (lf 138554572243056) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98531217821735768159698950) (lf 891789696731217932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380161132323242032) (lf 134148204101680) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 828737104602660872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 1098955282677366796) (lf 129207314800843) (lf 129207314800843)) (node (lf 16309182643) (lf 9003056040948131495986) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 92362466721816) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 134148203995172) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745093) (lf 7453286327881157722132) (lf 1745093) (lf 1745093)) (node (lf 8389615707) (lf 8560235117180634153034) (lf 8389615707) (lf 8389615707))) (node (node (lf 1543675923) (lf 92365419610152) (lf 1543675923) (lf 1543675923)) (node (lf 64325524299813) (lf 6272523563778688778248) (lf 64325524299813) (lf 64325524299813)) (node (lf 942183) (lf 846774590507466788) (lf 942183) (lf 942183)) (lf 3211529)) (node (node (lf 14698373275) (lf 131948912115764) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 828737105475076104) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904835899561) (lf 9002812842170206535722) (lf 136904835899561) (lf 136904835899561)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 11544059948) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 765688908842614796) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040714443) (lf 8560172032700990390284) (lf 16040714443) (lf 16040714443)) (node (lf 136905641205973) (lf 9002902921859335503928) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140957195) (lf 1080963973643681816) (lf 1140957195) (lf 1140957195)) (node (lf 12617883818) (lf 1004406083345154104) (lf 12617883818) (lf 12617883818)) (node (lf 14430036119) (lf 7748479269057321205780) (lf 14430036119) (lf 14430036119)) (lf 114852675792889672658419772)) (node (node (lf 29139004497941) (lf 1116985074618269736) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 6789068426640514777096) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929278100447367282850) (lf 882808885621522468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490073)) (node (node (lf 12684861595) (lf 9150666024534118629430) (lf 12684861595) (lf 12684861595)) (node (lf 138551150084252) (lf 7748542312855034740744) (lf 138551150084252) (lf 138551150084252)) (node (lf 15772246187) (lf 909828284765110320) (lf 15772246187) (lf 15772246187)) (lf 3277139))) (node (node (node (lf 9597689991) (lf 16913031292) (lf 9597689991) (lf 9597689991)) (node (lf 57728186064937) (lf 81370236190740) (lf 57728186064937) (lf 57728186064937)) (node (lf 50033483997203) (lf 1098955282677858316) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130743) (lf 891816087560699964) (lf 16712130743) (lf 16712130743))) (node (node (lf 774704907479523466) (lf 756690504137375772) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1369121227708629008) (lf 909834883244310596) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16846119123) (lf 9002920916466635718676) (lf 16846119123) (lf 16846119123)) (lf 974959)) (node (node (lf 116558702747780) (lf 11543314476) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279021593) (lf 891787497707962376) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449944167) (lf 108858899480612) (lf 7449944167) (lf 7449944167)) (lf 3309863)) (node (node (lf 221199) (lf 117661971955796) (lf 221199) (lf 221199)) (node (lf 116561454579844) (lf 7305577262904345001996) (lf 116561454579844) (lf 116561454579844)) (node (lf 1974511) (lf 945864778902454320) (lf 1974511) (lf 1974511)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 774698305577123856) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550774955) (lf 1099000914557960212) (lf 12550774955) (lf 12550774955)) (node (lf 8929206032956583854226) (lf 6936741465019331723284) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130805) (lf 9002920942854914785348) (lf 16712130805) (lf 16712130805))) (node (node (lf 26939175837705) (lf 136349911810076) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579237) (lf 945866978798223434) (lf 31339638579237) (lf 31339638579237)) (node (lf 138553096568988) (lf 846770192460890148) (lf 138553096568988) (lf 138553096568988)) (lf 8658034801)) (node (node (lf 10330428900450345598996) (lf 1135001672419639340) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399583387) (lf 909801896485978120) (lf 103916399583387) (lf 103916399583387)) (node (lf 1908841) (lf 9002812839971183280166) (lf 1908841) (lf 1908841)) (lf 3506487)) (node (node (lf 6509830173) (lf 119853210615880) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575395639430) (lf 76973061996556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17248952553) (lf 9002839868166017318962) (lf 17248952553) (lf 17248952553)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p27780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b43c2830f06ed3c16105854b1e090dde1e0837686f30f041bc44d98a0a136225ac5070969119e1e584668a23140c28845138a06144a7b8c2131ee10f961e683e49ef708547bd4f7987a63de2797c57d1e5d3d3e2da8f4e9e5b0f447964f318c3e3cc2790c3d11e413bee2a78efa9e370f0478d4f2587a23c92787c3c71e1d3ebe02487769d971564765475d80961d72223c50f088d0f7e1e683de87bb0f341ee442b87a210aa212c3d10849108e1e884229d7b085c75e447987a611e211cc21304710a4610a829085e7085c17942f7842e0bda240c3d3090111ee1e9847a87ff0f3c1ff44c58a1a131217dc21705f50bd610b82f485f3085c17c43fd879e0ff21fcc3cf07f10fee1e783fa884f0f44213442987a210a223fc3d308fd13b628584ec9c870f447214401879e10027b7c3d31edd3d7e10a8f5e9e2b085c78a4fad80920f8276ac2131da90f8e02583e29f5705fc7d4c7d90e7b205439e4fa7847215dc1684fa5807a0f627a3c14d1e8e0f623b1c8150ec51df640a877c9f47177c3004fa1832607527cfc63107b21e544044f9d894605627cdc73710111006037857d08013e6607a80f100510f661e283d89f2f0b5c16c88909f2b230c4d78353125111f61e9847c9f2703b476e4f91891612247404f8f833a03a40fb4f8d9f0e1d1e0ff87e1035e1e343a34459831a1a8c22c84d88a33140c28c4f8b8ae616a22edc5db0bb214fa7c4c7d9102720544094f878a0607fc28a4f859f0a228c1ab89229f0b0d7c1aa88bc9f0715cc2d24f81885a10cc6294f7f878a00f40a58f4707b111f630f847c937326e44684f7d8e0e1b526f8cddd192a121c6f8447d827211f27bdc3d10b7e14fa049c06301251db63c5876c937324d41a989b89ef304bc23f4f779eda3dc27bac01b01253dce28684cc9ee3018c11c4f6f8a16143423c4f6d8af615dc37a42eb84220baa5f6c2af05722fb27b5c6ab071d3c5e3838f169ed30f4c23e47f18fe21c8e3e987229ecf010c04c4f65879e15c41fe4f638a4608a438d87ea9ec31aac1c84f5f8b7e02ec1484f5d8df2189c3604f5b8a8e164a7acc2cf1eaf179c2f1853e84fb083c050827c9eab10242a383d89ea73ae47a9898106ae26527a9ceb911613d4637d86c09e9f083c055827c8f2b1f4c3ca4f4d9dce052a39bc7d30e6d1efe2a9820b0f7e1ee43fc881d0eaa2014110835f0c613d2e3698f49894219127a3c7970e731e2c39c4f458a5e14c435b48218afa20827a1c145035d3d0637d869f0b921b0c2fb8f3f904620943fd4f3d8a061c0c28b4f078a9600c47834f3b8eca1d3a79cc0e30e0a1bd279bc6850d2a1bd279ac0ab04f51dd640e87749e673ccc2a9854f1d153cce6aa854b1aad3cc609c8480865b0f0c196471f8e3e1e42797c33110413cb605984249e5714340b88029031e07da0d6c5030a2e06b4794c7d71e4f20943a140e38d4e1a9429f40df81be00440714f258166109a410c21310413c8e2dd84270846008c356853e9e4302cc2144f1f8e0a1bd435285bb0a7d1f763ef87dc9e3b011c3d580289e371a8c0c683769e331acc78bc5d90de93c5630f813905ed3c4e187848b02460532788c54904413c3e2b5805d07e93c3610f8f0b810e3c263a8871f903e1c7a783c20b1e0b0c7c15a82229e07045406d44ff834613fa780c6ab0de93bfe12d821e9dfb1c3c3c7452b8a5614941fe4efb841600dc15b82229df303640db81c103ed1fde40687f69def071c08980d89deb0c7c779c6bb0c653bc6334817306893bbe08a80949ddb1224092814c9dd7154c19182229dd30534773c7550e6b1fe439a4ee58cfa1a2437a4ee382d2194c0c186791dc31cfc3ef88189dbf07ac0f482d30dde0d1a76ec5df05a53b6e1e181670caa0cbc33c815f8ef620b4407415982be004c0ac409d813a0aac1548b30813b2c741588b6681370274007809a9db3168c76bc6830d261bd2767c3d11d9d3b562b98269066e01ac11c4ed38f560552767c5bf0176109a3d5c12b025207da3adcecf0eb51d8628785e9088d1c6e38d87608f431f4c3d04799903a1eaa387c70f0f313b463cc8ecf903a1fb21f1c3cd07c51d9640e87648f5b1e6c3d647158e2a1efa3f7c56307e51c4e38987ee8f371c4c3cd475d879a129c1ef44b1903e1d721f1c55b07c50f861e6855907c10f8e25883e29d9b1bfc33a4ecb894e3b261e683e29d8f2fd42ac8bfc9d8b20743ad4777879a0f823b4c777101a1da2761c10b1d831f6c397c7ff0e5d05c60b6817100513afe0b7816b00512086037823883c7078c0ef86a106f21b0c3c2882d10413af609682f68c97023c04880288c8b192c29486449d773aec4dc834d12693aee1a8835b12453ae675c835d06a222f275cc9b9069e2342602cc0b180a0adc6cd4c0b85560aa414a8c0a99f72fb468c82a519f53ade6b98d1b0562300260fc2b70556307a721c191032a10a2718ceb71c8610cc7184eb7886210bc71b4e51886639426fcc33106d1087e105821e85fb0bf46fc8eb91a960bfc70142fd9d6e0c5417e83111a593ad675a83150622346a75cc3030632347a6fccdf91d6f3adc184831f1a393ade69e83051bfd3ad6685831f1b8d37e66978df9061a38b21f2c04907c93ace023815c9d633ac4759802d00622f42759ceb1166a00dc58d4eb1805e00d401d8b1c85470a8c15782b519f5) (ReplayFast.packedGroup 6 0x12c765509f8fee174284ec4af039e056284dc02102b542268448220a133155c3234eb3839e3aca84bc14b1dce1f4284ac4070ac601541fa50938076052c77382209eb7100c2b18f5aa12312dc847c57107fd4236097815aa117088c844c631210f1fa43aa5085808a1dda841c91906a622c2840c987073627027eacfd5043d11de29883fd08ed41fe10a8213059d11de23b84c4a0fb1c242d086008c33187430c507b8d421b0a808c0291f32404283cc03b043507f606181fd036141de2ad8faea0eb0b441698283045e14fa839c6e50dde180225ac65302d212d2838c7dd0f5214640eb84daa0df00c412b8553063241b60448f090441407637e901ca0d7080c03f8ff2a0d303a40758028a0cf199c1a45065840a1462831cd49175a094c6e74de19bc210146ec506184ae345a82fc55507b1417682e905f1a72094c6e1505f84c2096c685505d96ee2e7412a8b588fc31f643ed88130ff21f8433c505b8d423c7a3f0c6df0be51e0628c8c1b0f021f8278ec0b1042a3c7281fc357207d306e1ab81670caa0cba5fecbfd056e0ac468b4bfd98360aac5fe4c0fa0b6303c1558bf0a0b70adc1588d0aa0b330ac1548d3aa0af35bc6f982a918b541563be8328a0a7172c362505182e61312827c69f1e3d41361018182a097194c33a503f82ce40fa09bc137026607da824c6a11f69411e23584d0a08b011404c5043888e112a820c0110032026281fc7011fb7080c7ed503d801e0064070503b832607da16ac22b05a9070e0e187aaa03f407c17e4f6187623d827dfc6a31f7d40e60c98f6a8b5b185432345ab8b5614942d6503781ea08d41694fd3840a04267e98108a06b014c1145033889e40662f49018a0633e14227502f83e60d22816c07f030540ae2de8290a05304fc0fd81aea04f07fc77550258d3e1b0a811c043012940860b58340a03f04b4179501d8a321b0678b86c08dc31e043704f1f8dfa3c7a80dcf9905a5406607c82d2a02f006c0aa5015833207da809c04701b1404614082d0a01b08ac16782cd0dde4032807c22b05a640360f983469f0b03e47c2500b8e2e1daa804c34f1fb9401e03982250afe09d2802c7ab02b5400e02188030051400678b85189fff01141ef4ff183fe05047f88f869ff706540fb4285850a3fea083c10708751f363e687d69ffb3f541ec473181ce1cc27fdc2ef005106463ee8518831f063c0c8864a9ff303447954ff7831e06440144ff587ce111a7b0c1931ec13fce28c8ff19f5206127f7c42f1bb53fb633086f49fd71abc1c786198c321bd27f2c7130ea11cae0c98fe4820f1cac0834fe98e5e1f6c2894fe784fe1b8c373839103de3f027f2c27f1f821bb41c84fe38ab63b223d3c7a70fb53f8603f81089fbf1b0c41487dd0a213f76102807f1fb714647d481829fb301241ef45e3859a0b4c2f182909faf3c9c3eb85129fab1d643cb4ec380fe3b0a7e9cec10a313f46351841309b53f3e14185c09f9b3afc1a34fcb8d6a13b27e4c0d3019a00a27e3c52905ed3f1602380da9f8703b47e0c27f05a10de60c686a306f13efe0c684da9f6b1bf42e78f1e8db315f41ff45fb9f6a17da2fac5fb0db217d27dec0ed05a13eee0768f8e9f73155c2d44fb7816603827dacfa70a313ece1f4840c9f4f1f74400472b8f6a1caa7cfc0ed04fe3e3e2ef82d09f0b17a41684f778ae63dc27aac5710b513cd62ac83dc9e471c543c94f1f8a321b0c78bc7eb0fad3c4e1278d169e231db43a54ef99b8a36ec2198c0e9d873b0c28c480380be01840fb47498e2e1d22398c1070bee1cc44014ef78aa23e7a77ac7e90a453bae37e85189db712146454bed966a12245b449b98bbe0b3a418c1390c3e0be2417c00f00360572416c3d11e3d20ae0238ef8904b084c7d3482384263dda3dfc3190f7d06b60ff81ac8a2b1c0428a481f8aa63bd240ec3571db520562858f8e88b3141422c480d80663d52403c6a71e2d1ffe15a8bec8ffb3e144dc47ef8b6a3cd23efc3c70fdd1f4e01d8eea8fa3082c788478d80823bda20ec3d11e4509ee01e8f128437082c10d420f841e09ea1e4c3c908390fbe1e383ee87eb0f1c1fa432f87860cba114c20d0451089e106822686570f0c195432987860ca2110c20b04410876105821c8447082c11142ed84220bb2232c3cb08c90fc61e383f087e70f1c1f943f7878e0fda230c3cb08c111a61e5846888c70f2c23144db8a0a136a21dc50908751d0e3c687428f031e343c047318f1a1cc20f2c7df03c91f1e3ef87c68e8b1f7c3a247b78fbe1eda3d4c7df0fa11e2e3ef87a88e7f1f7c39f400d8f1600323b9c78b0ee51d663c587588e4b1e2c39247178fa61c5a394c7d30e511f063e987c08ff31ffc3fe47a78ffe1e9a3d2c8150f491fae41288228f9b20943e647b3904a1eca3f2c82d0fc91c6641687188f9720b43e547c9905a1f223dac82d0f691e1641687848ef720b43bd47e98ff2201a3c4c7f90f111e0e3fc87828f5f20343d74771901a1dc23b7c81f0edd1d3640e874c8e1b207438647b9903a1ee2370c8310dc11f9e41786e08fcb20ac37045238fce148a3f1c7e50a451d363f185228e971fac29147498fd2148a0f2c74b03c91d0e3a681e48e331d240f2400d8e32003238bc71700191c46388800c8e1b1c34006451783fe140c28b87d7104a1d0c0c481af10461a8436087d51f63)) (q (ReplayFast.packedGroup 6 0x158c203805507e6164443084130e96170c6b3471b9abe10c46ac427d86e20c943b6871b201603041988d3b1a5e01ec1bd8cfc81830dc467b807b19de0dec674407b8b660a9413e400d824a0f2c03d880910161cdc006407b8a82181409283cb0c6219ac81a87c30e720036776814b133601ec42680c1001940d6302812521c611927b1c605024a36be191903497d3181409283cb1b5e3d8c5f4903584b644d41104be9879618147b19097206a08ec131824f17e22fa4859c3310471425e30281250f86119425983ff17ee101c4cd5035879618147b181250e721c6c0a5817b17e20bdc192833117d2402e2b290349ec70c8c190831b05ee0be45ff8bf317e20c94198837b17d22fac1068565049e014c2d98f629b5f36bc187832317dd36be30281251b0e1ee44028631180719ac2694711824a14a42a085250056004c007871118022ccc12d8c031846183418582210e9e1d443dc871308ca12cc1ff84cf189619ac6d5c563080e164a601c1251802096c84b8c2d18be2dd417b891d06c6134a5bac25b063a0bdc17c8c39064a0cc41bd8c03181a159402982a10452447c10f4711824a14a42a0802b00260f2c5ba8d73179e082c12d90971c9a36ac7108daf063a0bdc17c8e6f064a0cc41bd8d8f1b62159402980a1045212c43884daf9ae6082c5e78daf044136ae12d81250056183418582210e9e1ee46c3d13b08c92dd629485270a8200ac00980111b0e2da45b78efb0e9e1ee45ba8b91222613542148d8b88622f125bac12516d23bec3ab8737029a06a45d782b70346254417c83af0a012dbe15b830b063a2e445d78d8b05f22dbc1b8837b048644dc5ba4d8b862e0bdc1988ba09b0f049429485270a8214940088d87086235a421484272256135421c8d610ac6101c02a83f30f3e1c5489d84629b0f049401580130022003c1e5820b056e096c10f90970e9e1d5c3dc87231b5e0c2c18e8dab00a601546c383ff0966118c26a84290862362a6c3ce3f1c2639846c34d8b9c8a38646c58e6186620bda6d5c7b91d8a1c3c01580130022003c1e5870d0142028c80582f705f20c9485984071b560ffc259846508c6147c26a82290852362c1988e449b5736ac1bd8e60a16702fc043500b8022003c70c8429084e135421c846309660ffc70984070fbd36be3ab87370296266c03d90b680f314a429385410056004c1e59131024a01e47578d7118ba2f3415b8d8d1df642d48054d8d841600ac009830b063a0c5c8968e1f1cda392c19882f91b1a0dec12080531b5e42cc10f500b824a004426584b308c61354214841988623a9a03cc5270a82149401580130022003c03c8d6f1796316c1058323083232063e187390eb23bb406387d288331814092802b0022003c2328467096613541ff84291d323a9402a80a3190101e630281250a52149c2a0852520163b1c597832300f232048a1846709aa10a420c8c4ea2870c8c8a0c20b0f861ee43ac88050fa6173c3194079824a015462383ff096611943e187390eb2052c03c822099030c8c1058605024a0f2c386800d100a1f0c640500b824a0f2c89c8b6522820c3c190831b1a52351c69c82f705f20cc41b8837b19ea341410680530b660a94050900b04f945063028125227f44ec23287c30f721ce4402913d9dda18cc0d186b90a0144ee25984caa2731814092820b056e0c8c3e991358e9e1d543dc87e9190311946408630a263338c6728c7116962f8c3028c791df61d543f48631226a320633590e298f30adc186831f063244c46518cc119660be4198837106f631e46408241226f16cc10f8f3b04f944d63028efb0e9e1d543dc87e908c218cc26a91338d7213da898c30d05ee328a897cf4d1df544b618582f71c3d41463349050a257149c292843d07fa44a600c8426a24f00fc1115119824e0c1417691190445449601080e0a24708f410f5121a232088288fc4b10ea13de626e8f78a23b008406e511b8aa6181c11082eb22331dd43a751178d223d2a88ac5570c261a3c3235113824e183423351118d221912052c1cd1f39015e10680a500ae0032887c5270a6e1902399c70d0e6544360d18eeca2173b14113510980320372858c0412161441e009802101b544160e980de9de712243028ef2a207068c880c6b909aa13f287fc6710c613bbe0208eeea1fb0adc10f50fb810e1fc42c850f98ac6164287bc063204543d63098f68a1e71a3c2d150f18d1e43be25084d2a1db128c0ae471f80660f6438f8086a1d71a3c26950e9892a3da2873c0c10e1943961ab895aa09705a48258ee19dc205fa871c4b3099d11e626e8478a107420c48a50e180aa022286fc03b02f6095c83650dd8a6e190a859c0a12165436e007801b02b54366338821d1fca163a86bc7510e263d6a86acffd0441434e2e1874ca1a301540bd8088a19f045422a50cd89ba10a2083c563080e01543a787570ea21c3c39187130fbe022404385910402039c2f885ed020d432e33584cca19317c42c850c7a16a1192862c031061a1f42861c49f07bd43060098ec8a17f14bc21350bd893e0f7285dc7150f3d42e6784821ea16f1d3c3ab870d0e6e03040a650b58f821d5a859c7170ead425e01d831702f6425a858c095215f006406d50ad887a3b3a855c56307dd42a626e8f20a14f01941ff50a58ab60f72851c6f9103942862ac90849d97) (ReplayFast.packedGroup 6 0x1504292821118de109c2c2858109ad16161308c628b0310e43f6870f04fa10f463644d78a8244ac6368c031b55084612d82b7043e1d3c3ab87530ea21c8c3fb871304221c3c22f8cd307fa0ffc22284bf09ae17c4647452389aa1aa4060c4690dea002c060419589ee065428044d788ae135c29185d10d72158627b85010abf065427644d789ae1744291c51d09ff300c2c744d794e21ae435d84f70a0232f427381cb03ed117e203805504fa021c21c80fb08990846214842704b60adc10f874f09aa1ee43028211082b44ec234421184b60adc10f874f0e1e10e413e850b0eae1ca4005843d09c610fc27f80c10dea041e269865d0995030606481a30a021c14269407b99ce31cc66e807b084e1d3c21c870f04fa10f466b40518796028c2188ce718e61814105807b0e9e1ee4028851d0b6a320c0608ca5024e1c3402a8cd707fe12cc20b84688183339c639807b0ea21c4c3aa87e90e9e3b1412d86050182402c19282f68183339c060825b14fa31ec10881071b56163c66b85eb07fa0ffc25f844509ee115428082071ff5041e0838c7a8423339c35c862d020f19c431540c1863e0be41bd8cc280a301ec3aa87890fd21d3c3cc87750416181453d8a7901460f2c3a685610abe158c2b28cd707fa10e41e484d508be135c386805109ee13e435c81a3018232942e38cc3063e0acc1d540c1861a0bac31686710cde1b84197407b84b616148628ca480f314a42a0852507962f945e88be70416096c30282110e9e1d543a987e90fee01e45ef85630e9a16c40834079882a0ff41ff84b3097e01e421e8be080f310e43dc87990c0a082c1e585b10e9a01e426a83c9001611a203cca3b088a13dc27c86b90ba217ac2c084550c5a081c186903b05f22f5a006c5290a4e1504292802b0026004400783cb00f2003403d80c117ca2f445f3820b0c0a08443a787550e1e1ee43f4881f17b6148c5f085b10e9a158c5ef83ff09661b0c230866d17ad148e214842709aa10e4230827d09660ffc5ef441585562f52108c25b0a52150478290c5043e2f6c5eb82a10a462f4a060c5290a4e150429283cb0422339c63986050416096c0608cd7080e015420a871d0e9e021c062821e882b158c387874d04fa105421c842719b9030612d860507fe12cc3618ca50b0a17143a78cdd0f72030421446c384b6181409390c72189171612d820b0c0a0f2c2c2874f0eaa1ee43f48461082e13543a6856518f6171418c862b85ee0cc465a45c5a26618ca2c2c21f05660a7c6618c830a470dec17c42118a52149c2a085250422148c63a858518da44ac2188c6e8b0b18141e58563080e21842188c6f0852109c26a843904fa1e7c3cd87e90e2a1f8c23085c50966432c315452384b60adc10f874f0e1e148c2188cdf084e10f421c827d19b1148e12d82b7043e1d44389874f04160f2c302852308621614302825b056e087c3aa87e9103e1d3c3dc8cbd19a60ffc25984610cdb13542e3c4f709f20ec417c45238c0a096c15b821f0e9e1ee421484d52276118227fc0ff19190846293854104221d3c27f825b21f913fe632843118de10a4213843d09aa10e463691130ac6101c02a87bb0f360fca108c5270a4a0f2c3dc84ff18ea31943028211024e444c23284d5096610a41ff8c6f18da028c02a870c89ff1ee429384ff194e444c21884d50852337a27fc2b70a82096c10f87510e26082c1e5860509fe0c342918c9d0b0b158c203874d0b861642291d12b0862327a27fc605056e096c10f87550fd21ee431986310d7219ac26484f70966030626a846080f714a429383cb169a2cd45a78b1b0c0a015c77d874f0eaa1d943dc87e9103e2d0403d8b3d222613542148431168d01ee17c837106f601ec59c4057841614a42a0830d063e0c6459e8b41167e0bdc17c833106e20dec59b8b390aca16cc788807a801b14a429385410a4a00ac0098011001e04943888605001a015c5b38b1d0e362d6c27f87c30f721ce43b6880501820c3c5ab82f906e20dec03d8b5289ff119c26a842903c710c45b040578c0a04941e5820b0646015c59881e308ca119c25984d507fe10a45948b2b0ac616c429187e90e6a18cc77686b909fd078e191820b0f861c543dc8759100a1f443e986330c6216142e3852280af0c8c1058c8122720c8c1058605024a0f2c2328467096613541ff842917762f0c2b184170a461cd488684f8801b181409285290a8214945f4800d1b5e1814092854100ae078c187913e83c7149c0f187bb0f3610c46928427087a10e4691827d8ac6101c02a83f283c7119c26a842908623492060c6052279015e302812507962a7454d8d2b061e030417582ed04fa202431986310df21a84335866d206a1f0c39c8eed029606a40d381a502ee1b0c41388290efa07940f180570ce20cba13ec605024a1f046c340c18c0a1de43ba87c1100a18c43359034801b15042928f63001a08ec131824f018234ec8598cf68183181409285290a4e1504292871b1f8e0be4127826304fa030238dc3211de606a440487371dd90306060876b0f82119423384b309aa0ffc214871a81830304198905c84fb101c02a843104fa10a421384d50872119c85d87de84fb34d41988cf2801b14942a08f630c0a0494294852707960034190831b05ee0be413e87a30f861fcc2328467096613541ff84290e36))) (q (q (ReplayFast.packedGroup 6 0x3bc0fb4f019e023c444c5813f118d3c460a2814111613c0644c88eb028623d277fc5bf017613cc2144efb8bc214fa774c5cb0df617da6fac0b909ca10a26d8c0b1052136be28590149b1b062c0d84d8783fe06ba0d8c1ff036133ce30382ea99df0c8c1878a8099d3100c7d24ce38c2a3982646c03b1dd208823e4c7c9101d320618b822098f71e843ab4c79805e43422adcf3b1e9d1006286850f08010f962ad83e497d33b9c5f44c5d839a404a413c50f104d314e02080b11e0530e624486309477011451d4c0d84b60882601c6910c112fb6843822097d300ec0a54be384ce3dc238ecec50e392f5e01f90d496df1a445b74bd38e4a1e8a5bac05320d92dbe28684a909912d5e19882f4967b142c59cc4a309f12cde0e881588b8b126c2e24b19825a055258ac0370a920aa412a821e954b128c3ef4a9b83a213e253ec56500a6093c1134a798a923bfa53bc549043d161624e858494e319ac7ad4a578a8e102412d859281cf039c7e94401954a100456e4a3b84ce28ce031809893373e9c2fb4953825a0be2430c555224d0fce02e856b07e5213630285f91dd9209e08a844c8fe71bcc374850f0c02112a3f7c50d0fc7127c26547df8a1a132a3c8c2030ef31c043b6c5190e973e2433c47319f56146238dc35f1dc51c460e986d48dc314a486046d98a1a143c26b46c38a16143c05d85bf085519be36984fa8cdb185417c462b86f60eda2c0c50d0a161602305c4a702b5182628684d08bf33e6c31945ef9f5e046a2f6cfa70bf1171e07d845289ff1e5c39284ff21c11616286850b0b0917163098f6e8b0b04bc23d458187a63cc2291c323044113fe3c887130f2e1c943c7870f0ac609f402a8591010e175c16d82010e61135e03283fa88bf1bf4362445d8d6a067c1c8445b8cea3e2428c4415842609c21edc06f0db108463838f0083cb04dc87441a784c243220d2c05d044d05e615b87d281830a7c5b940a7814e0c341878b34814f2cf41918b5680f7127c02c40779dd23bea02dc37b0521016602883dc80af16fc214405180920114025802b0026004400783d50a82149c294855b07b6156400680510912015c03a8bcf17da28d451b8b3314662dbc15b8efb0e9e1d5c3a9870f0e521fdc03b85210a3e182422d860b08622f14214842709c610f421f8439177a0fdc003805b00b201ec0d181a7034a14040f286b9042101ee06480fb00f2115203bcefb0e9e1ee40928431178a10a426a841480eb003c0088013005601442448057024a149c2a0852500ea317c600825b00ee087c3a787570e1e1ee4391845f18960ff41ff8439096601ec053846909aa13dc27c80a987660b1a053c4890a82096c10f874f0e1e1d5c39187510e26117c62587530fee1cdc3cc8a5714b2049429485210a3e182422e860b0c1a308c8958c530792001c05380a909fe135c0bb817909a6079433580c10b1d135e0a38085034603ec28084550d7217ac2e8407b88ae12242a08c0104b6149c03b821f0e9e1c3c3ab872308be312c29283fd0f3214a403d852108ba183461184d709ff0c5c5ba8c2c89af10e4293912b18a60f240558c0d05220e141c184ed12a501ee12d8077043e1d3c38787570e46117c62583ff09661d543c487b9024a11a426a807b1846171c27b84f918721ae40d1831d075501ee105812506161ee43ba876507960bb41b88291181a16cc3a6856318960ffc25984690fde13542148c5280ef049414982a1056a303461c829106e20dec03b8c2280eb003c008801300560144244805700ea35cc29384311ad2109c21c807b04c2346a03dc541225635842b1840700aa09f43d1870f0e4a1fb4043859101f6106203ac00f0022004c01580510912015c29385410a4a096c03d80751d52109c21c84d7043e1d3c387827d087a3a7226bc1250056004414982b3053e39bc6d8829106e20dec71080778c1a0c2c89082ec80eb122403a82a91bed01d6051848904b6082c092802b001e0f2c10f874f0eae1e643dc870d0e461ca402a8e9d07fa0ffc25984bd00ea01dc04680ff1bed01de21c80551d3a028c58c80770192110c0d184f90a0213542918521079101d60a08075019101ee0078011002600ac028848900ae096c2a082b7043e1d3c3ab87530e1e1ee439487710fee01ea20cc5eb08a908462e880c18bde17b43f3407b8912149c0608427087209f429384270852084428585412256110421f8de50be2138c03c84550236081c2658107096601ea108c0ff22563792060c0c101fe10c46f640c1886237b42f8843105c237b203dc50109f21ae429185210ba1015e09285290a820f2c7578d7118ba2f3415b8d8d1df61d5c39180571bea03fc20c8b150a4e00ac0088429084e138c895843f1d360154042817b09a6041c72586970de9015e1298df480a314a4293854100a2338c6728c7116962f8c63c82b71df61d3c3ab87290862336c214842709c613545f1843119b61ee43028a77087e015c03cc4d3020e1c2437a405794ee115421f80fb0996041c25980c080a30f2c0288b4d166a2d3c58d820b0c0a015c77d874f0ea21c4c1088079086201ec5a34079886201e45a3421184aa2cea03dc54122562d142b190d280f315048958b450ac613fa028c5290a4e1504292807900a201ec1088c7519be096c15b8427043e10e43a7870f04fa10f466c42118a4e) (ReplayFast.packedGroup 6 0x123e1eb81430c521b1424787c710511b1631486c4a0e3104c34f9025a04a41c441451c9892213b2235c4d108d6134a8e3c45720a12db612a823d16d946b637e8fdaa03b124c2624cf58df2080c80e86db08b511ae2359050848f0984123825319e9302e14a8b728533302c14c518380c60252813c0c7074646b2800cee10ce93fa62ee844c82073fa40814fab9f56144a794c13f04020e9c79480ff1b0d3f5e09f835d0e0206b43984f6382e60d226c3c13f074e409c3ec87d70e7a3c9c0be81dd1b0d06d61d1813f018e3f5c0da4f5b84a631c222fd00108bd25466948d23080e029a474c95111d223924a8c13f028225423a3c7470a3135c61158270928f1c044a34d299eb63d8c6948d7097a7015484a8bd3010d029e05391829a530c3c1918d28a2d745ac0d251c58e7e206489f51c3840e3c42615c203185506b60ee81aca383354c1298bb4a37f0d7448c51bd8e021e02408c7eb10211e061018780a3771c0c2884f639eb631c2691cf631a4546e677a8632a36f09cc11591b586d209da8d9c587103946c61d188fca35f10242038d4ca35b04fc0d947f180aa1fc487c512f870607da615c703225e1462614ce31185630942168c2897972f2c5e08431165d411e82384d297632c9c5db8431176146ae8ca83f6a35315ac1fb51a7833e065c23f51a5806229e420380551e15468e3f68ec5034946860b98346a33f128c59b481d8dfe20728cec03f0441442e885874e98b7316c598840718913a665e58e87080a3a6284fd09f0ea545fe1028ec18a323b0408141a58ad606928b4cea518b610bc7435139826a45fa0ebc69922d1029e0538b4f06162e420d9c1b303ae06d20ecc03b043d061633d88190e7e06060c281d9030106be0ee81ae9e53409c79481b49f2f3e5c89c896a8a2f1bf428b519b87fa03d4166519980de465e2f48fd2a32b12cc2684cfd89a6134424884c4910322fc16d8881185b0b6c44949bf853633f24c1c8a312460d3c48c488b84be091467a486d90da2206434835706ba2202436c88b132a0d3c43648d9985a0ac472648bf917e26544c18357117122fe46c835d06a222fa46cc9bf069e23628c9c06b047146466b78b67081235525f5c1d3077d0a665f5829885c71dc41714d239ac231b41878d22a31f275c16d888ca2df02bc8b7518d816603728c5d1871aa946266aa8bff085e359a8c3c2b117e944ee1588d5e9f2f44ec7cb82db10ed458e4eb82d912512d465a8824916c934168c39163053634142038d028533341c14c8bfea2a3037407891508eb7159453e875b0b21461e5b3918585362d4a5f5c2b105362faa8c1c0a716d14566313845a979b07bc8ac82cc977b2ef45e684031771460603684bf07fd45fe1be82f88efb080c3be500982ce40223bec65502ce1c043be513ba2763e5c43c477d8a321f6439e877d10260cb40bf830f0ce945f637c86270ce945ee76a81f6a2f30dec1a451778e0245d61018518a2e7020c484515f9a62457c5ac5171921225341ac88aaa2df06ec06c516d82ce3f6a8b2c00f22c945ae3af87a11e1d45a6348855ca2cf127c7ec5165815e06ec0705155a2aa22aa8b1cd6f22a62d9a88dc011223545865b484051ac1457e2028d32a2bb124c82847a78f4e14628adc02f16b945661bf80b70bc5455e1bf8290a2ab2424041895ea2a7101c6af49598b9225623b6c1ff0ed9454605882cca25b04fc39841ab82fe07740d54817a25a205a8a7c1f30235453620384091ce91fc63f88086a29708ac1a3514992da25341ae88aa91d3050c4745147887e3b3a8a2c0ed0235450e34884d2a27f195433c513d80ca3d9289dc2d7126544e643e82dd121144de4b585c912dd44d64b6890906be22aa899c5e9089544c607682cca25f1f6c896c7f90be5449e34c85aa986327d44c9835d119d26b62e789ac985f30c42168c2e97f32fe46a7843117e92fe6219842d17f143fe87f8e56a24302c406e511f893e3ffa399c7330299446e00c8094a233079c0f7811aa2273a2c754842f18bd443609882f6a1ff30dc2178e648e3b00cc204805314fa1c7404350fd96ce43a608a804101b9252610381d4922324442e789489e4b10fc79250e382d23f6a86fc06507f92fce5f982af055a2ffa5f9cbf30562352286ac93707522372869c0ed21a3081c08d4cf3824633ca426c4891099432e306911880ef00dc03b50c9806e44ba0f2c5c503c9404683f9010a0eb3d5c83a4ff384063fca761c2011d85431e2a290fe9de70c8477950c5861a446a0d3c543034d415e18b90de97fb2ff482b50538df6414a28bc39b0a2d3cee09a8f3a981b152460650c1806e43f2640c03b190133a62a38ce882f3082c0bc472b875a1caa7e8c18d1fa114562818514a16f0a9485b50b384d642ca53cc03114f120361e2880c8fa7082c3e950bba0ba094412f8b64a16f02842d9820ea16b1eac0ae415b8086056a859c5570d1e3e2a84bc56d0ade1bd2196c655065941b613f845ca0c302c405682d0a09b008400981170392036a81ac0450129405618b831b16d1402e041835320993fee03683fa88ef006c0b684769fa715d41fe4fc780d207da7d3c25d04c641827cdc20701d607da7b7c2db12bd089e2b282269ec73d8c186830b19b13d8e64e83231c253d6e7ad8e1f0646328a7adc30d0616339279dc1f11e63186417c4f118a1e)) (q (ReplayFast.packedGroup 6 0x276a71fd21f1c7d49e62028ddca4ef0f6c16985e9229d3e6683f80291f32018c1694d81847a09446c0518f8736270a408c8110d7d3b9e01d82211dce051a7b7c5310b4525ce8c7887f1ede25ca616c96d185a27d293ac95f130e49ce1d289daa4e3264c16d8882a4df14c46824f099b863c24685526d80960f7a935c5bb084549a637686e30c0117b637f85eca4cf167c2cc80e2a4cb166c2ca80e2a4c7165c2ce80e28437155424381252125053e07f82a9043602120a4c14f000a0522930c5710b4d449e1349126a1f7094c86047b780aa17c42a182610ac6101c87d47a98826175c37d85c90d3e17cc40087a90f6e136c0ef843aa4bf04940918e088adb15b487952578e061bf44fb525389163ff28ffc58b0be93bce2a58ef2980b0a6460251d78aaa495a8ddc6ff23fd468632f91d688ef198423b4c0d80623032860c54f2181412e33491a09e4b16dc7925039876240e203ac48300e913fe20384fe88b71be422d4d799af208fc68b4f09848635d20bec20302f933ee009801b0131301667d8f09180a0a7c60e4fab822a0b1a603cc07056e0a946804c07980e0a845fa4df1802a007404c4c91a4a632446f84b838dfe412a4cdc703133646ea123c24717053c2e2a4840700aa3c2a784ccfb054230125a9c1ff02823eaa58fcb1f054a0adc5a94e9b84063eaa5b6cdc31b7610245bb4b2f8106060a594cb2908062cba5a8c409080a3a6a123c24716da2d4210dcf0904353ff64308555007e3ff292eccab196e1214658525b86aa256a5b5c25716d549662a98df6a4af15342a38d6e9d0f15242a785551d0d3c4e0198ef68e3b093c38e4e499e26122c2438e489e2738e42448e3296933c4c5a18b49090a2d3a789cf130916121c5e44f13977212245d94de18c0e18ca5c1cf13170637845aa4f13a4ae3c4c675525784b609046bc5255970609645aa52539be212242458dd6a24b004c8924de184b6090c5b54dd38c0a18ca5b8cb5505422dc25becdd317062df42018b7a9ba7378420384091ba52c7e58f82a11639030659880c116cd3c2e0188f0b0441494601e848b1ded493e5fa840517ed488630f9220a49b00ec5a1524b8a9e0882924c54d1e65491e0ff85fa9b3736ec6de840516ed364e6ed8de3080a2e1214ec29d1b25366668b8d99054237ca6cacd950542343a6cbcd110542365a151c8f312be0e744e0429d8546366c14e8d189b27364c6e782a11a19401e80388aaa03b134c80e84d09f130d5c7c445fb8e0617ea8f8d1fb23e111ee09b847a9db7005401180e08bf717342fd45ed9e7a161c2f6432b8caa0caa648cedb1921311e2028c46a48b1c0c2fd524385020334160446f89a611bc268524184fe064c1d68390a47f09fc1d782be8f171e2c3c351598caa0d44380c70122b148f62db843f08450cb619681dd06ed48ee7a98c289ebb3c5c7ae41fda0ca1f5c79381fca47312ec0ba52379062414291ac05d045148ce25184d2a463172483d522f87320e6c480522d8082036a915c277066e09ca914c0b1057d45f6407917c8a2b081428a46bd8fd61af2913c271230701048c1474b8e021d2a912d10723b9488e0e38208a437276490d88c2a44304e423f521f9742101471c48939106224c1ae8868a43b0d7485c51a980ba46a28bfc041012906ae0fd813f035542e6380807f1fba07848bf4089a172022290dc35d130d42be00790aea433128c0ea5217880643e290ac4031a45484e2018caaa4230e644e0520f9c5617c4714520d89de232a3d3c17309a110363d3840ca417085c09a864aa41323ec4e383a113e50ca60b38328a40f10bc66752058b92413a901c5c91e3d34ae639830f1a55480630a82f6a3ff1c044f74ca5861a32928fec563034d3c360188f0c8ceb0d7433a51fb83fe080c44c51f99bf209ca8fbc20701aa046a8fac02105f106be38181aea29f15d41fc40eb83d2453a038c0eb02de01c28f9c9f113220d744664e279c4e38ac2168e22a3e323340fd88faa3df085416044718dda1bbc29d862108e200a28f6c5b7084d36b605780ad03ed341603483fc9817302c5b34b739a0a0a541558dad1b52101c5b948b7836e038244dc89b028a22da8f5c4f509a53b861d4899698c3318414d8c728ca7194c0b48ee10cf147a60308174a3cf0aac1548be4a3cb050448e4cff853633fa82ccc0f20b1320e15582951905478e27781a08f030d5c3c0474b8a2a194c3a551e190ba0b6441c513f82ce256a398c6fd0e61057e0af913ea3bf084c13751c588e61882800c173099d3e260b3865520011e0610185151f121c043c046758df219d240bc6ff0c4e172440b86728ceb07fc33a4f4383120e647a147318406050c398417fa38a05fa8eec04702a9476e109821706853ea67c486769df71bb437386d48ceb0e9c33a41af83f614643ec87d70e7a3c9c0d7817e8ceb189c33a85188bcb179477d417d9f5205f28ecc3a711cd44b60b38203069e44b28ebc22b06c646828eac22b04e543961a7894ca00f43944b647818f0240fc803913ea3a7010404c51d18d46063426c4d5d9aba10146a9467b842a084c89846778cf61b5c33b50bb8ca619e212ed0bb04ba41728e7c6fd0a2147361d291cb8e02189c8e5476d8e021db28e5c5110ceb1f643eb88130fd619d436d8f5ca017177c89948e182862382414c16720151f1e10181671f55) (ReplayFast.packedGroup 6 0x185e00684330862381c21e876e85cb10cc0068e0b05ca185a416c0b50882109230bc00d086635f455d84311c0e185c27187271dae48ca3b7c433001a10c47038ecf089611346ce85eb01f60a946da90b70ece1dbc170823d1a411c9e2fe843f08951ab629885290b45185e91984a309f2074427b87050c2e1bac33e86d48c2f10cc00684311c0e2aec251923d09ee1c1430b8e090796015c6ce85b301420a9427c81a3041a0f4437a85bb0d8e49ac2148e0d087a0064011854b0c0a381495792670ad611543a680fb1ece1c9c5c5802d0191185e9428f7885cb10cc0068e0b09462aec2188e07042615cc1728e0909ba3de491e8529250a185c2ff85a3105a13da172c433001a382c70882e48c5b13940dc84f885cb003421984311c0e2aec5c68b8b0ae6128c17284d30d5a19ac219800d157610c4703854125d6166c69081d70d261a0c2258dfb087e095c18c86f52182138c3aa84f70fd21ae431642e589460b942cf84d285cb10c4219800d1c0e402c2b9821309460f441728e1501c64aac27b4e1595763b62172c23b0866003469090c10ea61dc45c68b8b1b6a03fc15b85eb05c93846219800d1c1615cc10984a3027a10c470383d1157602f4290851b0c0618149748e0d0a7e3dec2db85bb180e348477285a90b46190411d85eb0d72427c86046ad8b4e17fc2fe86ad0b7616fc9478c9f8472019c16846ad8bfa17fc2b9821307a217e429f92af0dea1ab427b4b8d8086018c1358098801b1d740068b8d1c1e328a5c6c431193e127c5c64c9f8a86003464f84070eba319415b825b234a4a6c07d827d0872113264fc00d0862327c693875d1939327e3ae8c9e9a4f44ac21e8777001e004485f83fc9a4b10f41fe400d893e003203bc125079600d4105832302f201dc873874e801b003400983de80eb0c8c864400da5664bbc039813d086210cc05e80751c1e34941ee90a507be00346938e1480eb4acc97784311a4a4bbc09e8431017a383c03a83dd1a4f149c89583df002201442138e1b1c2210e42038d2680eb01cc70a83dd214a01d41ef4d259ed212dc6928b8f1c2e383e2ac90bc9a4b34942038b8f1c1d34967b484b3171e150c6928e0f04b64a6c84a4d278a86349c708825b253609f2978c70f04f94bbe2188b8ca5db184c5c7c4dd08fd2e361ee8fff07be149c5c6801100a243345c752e9a5d24bac70f83e31c154bae2ab85591c194ba66518557194d3266186831f06463262701d2e906160c7470152e9998a0c1465352e784560b4a91bd2371de14abe38285fd255d469612d91a4a5cb41dc0ea52e391d648bc47852e18fe649ea7f6c50d1fd93f8e29885290b5112ae2248ece85f7186417d41db82e619a4778834904560dba085c4ab1fc5041608281db02151d0e1e181670e851f3628c87cd09b54b7e1878d1aa4631bec9184d758a4a14c432442e987360ba20c8c703032108fe11f824116ed2dae5b58d74a4bb392492e52dda4424142175c36f068d049e09382eaa5b716642cf853ea5b32394706830b19a14b5e2a685470aa23aba96ac52f0a4e168a969c65f06893d562ac8f54a5a33fdc0ea4da78bb61802603cc071b4e355414f8c40a59f10f489e45918aca1642966c11518393ee63478fb8a5971eac0ad4f3b870e3cea964c0ff0f6d45f6286850f256136ae05890e897db154c5f68dd288bf1bf422f4ca1824a1224490c60508cd238e4718ca7090a3282471c48b090e38720ccc1990275229e2a4825b14f23f946d54351a216087a196c8a711c604fc49042e986a20ba432a86a122fa1dec3c2832c8c7f03e45b246398c7e18e429f52c78bce1bd2958c57107f106760ce92b0a58b155c2d152c3827e269a960c4a1140d3d3683c803b02463d32267c483099d4afe0cf86b5071d4af6586848715d54aee2b890a6a573120c26952b78aae190295ac1b902ad4ace29483dca563066401452afa4ca1bd2956c1ef09d93f2e0cf8fcaa5571ab4358853e9e47154479148098a0627ea2b7c56f0cc214fa04ac0fb01291f063e088088b6b142428280ab0b6a0f22954c4b715fd4a9e1918c0c9e4712141ec8f23254b1414283860508c14a8e0e78f9ca157142428390aaa5433c8c94fc5050a0e0494231529d80aa0fc2175c60d05d5448e2aa9122a5371e8c38787590fda29e42e690f8a5331aec2a585d0a52f18dc31d85e4a51f197c37a471b840201f438d40578176015a8d7c44901da3b745b2c06f16c944762cd85950a7d357632e869a96bf004c88e48e5a51e0c8c1868c9a818b031443d80c710dd031606180c511c922ce5af91af1ab921d643a807f113d2216459807d11092d962be83fc96bf2d945ae840316bd4a56041808110cd4a4e4bb894f0c4e25d2948c38120554a3e635830f1a4149fe2ef8edd24fe0b3a946c52f0a4e16a2945c61905e9422e2a9908aa2f745ec76e5289803203c411c8edca5033b3c9408426a50f0aec06f52858c36185c37a52838cc21bd430d84c4a50303c4168527f81e20a42682cf650ae234140378edca4fb15cc11c527b8c22183c37a502d84ce026a5f7c2691f151b061ee85591f45196e35583928a231bf431486a10d8214422fcc65b0cb214fa046c2012059022e5e8830f17dd00060468001011509ee2a8827b0c0e17e2784c5591d9135e6784824d9af209641268ceaa43f15e437a5081a102)))) (q (q (q (ReplayFast.packedGroup 6 0x35ea00fce15003e009429c8fbb052214ec01382f72071007e70188431c0e215442e801f0b9a0ab61e884f310b2210c2098deb1cca0f441538d66803f381c70a885510ba380c427884307a20f4c42f85cb003e0ab46e78deb073e3cba156ce151c0e215442185cb04761bec2eb83c30a1203ec01283cd079e0f441e982b3055a0e7c4288fcb10b21a7c20987a91d2239f421a8c51080643a43d88bc30fca00cc32b8bd2856738547038855004a14e41e883d31cca14cc1488fbd0dda157c15945339c0e21541e883d30a6535ee42180250a720f441e98f111e6e352473282951af6368a79bc3d107a60a9c1cf8d671e5f14cc4284f119086009429c83d107a60a746f58d7b852214ce7e582b38826216200fc84310ba217c2e5801f0a6620e411c91e11af634646e7824105664b345c24e03872a210c7038855004a14e41e883d31c060a447e583b110b2217c34f885b0b9e104c37e90249c07210c0e98c04993332647014ed9867208e2752c703031604fc7c64e878b9641ea723c5d72489386e13f82bc9c2b1134703c5e9079e0f4407c84469c0b03e43b04da78a4a14c42ca8da69ad717249224bf997f2462269bc63f05a1222e4458d6b04be34da445c25504a2391a0ebc1d7235e026a26bc3db2032135a0ebc1d70b5615c489e92611116429c80c80f90bd214a47bb81731c0a3f0467d82f9224e0d12702cf9703ae49842d58571214e44f480c8f77111603e47c285e92082149c14886d902e604647888d2107123cdc1a241d780ca381404d83db1042381c79781d703b538466618d49064639ba704ce09063e380a704ce0918ea0c246324e09860e0c846964e0796ca0f6c41081731c0e04647884e0787b620847788b6500ca1b648cc8f8523a633ec820838305f23cc429b82911b3a1b441634d9d9f5606fc1dc4d5da0323f4c16946178dea13a46da41d78136019404c804502320f6c5b2882102e636748cc857d0c7e084c36c83cf03ee131c0ca8f3903ae1c1430b8d5c9c0b40647e982d301da026a6dad28508fd0eb61d68fa09b3b15e433490a691cb1c1434d863d0995222e2bc865d214d1dae73d84331d491d9e3b3888b0ed50836472820c9b030d3c49149cb8aaa272a6becf970c53402c34a445f8c52117a69cc99311060b7448c4d21867644ba678c6e30c412f5e80c91ed17ad33b629390dc97af3b3c1674b8d936e233c1a789929717184c23f45439d0e475c6aa85431aa52cde31b863b0a7d272e01f8fd507b121ce1d389ca871f12c41c7429b853616cc1138007041d219626a89208fff137427e47bf895e2cda3d0c7a119e209246a947a184aa08f46c2476f81de03a4213476b8ece33b41248d388ecf09546c04727a4520b1a38bc55517ad1a5607682d280b301641ef4617a52e18ec79c458f8e0e3e8a272c39509ca0a9c5f944e58ffe34641598c1c88f711ec272887301062192272c08100fe227223dc90b10fe01f445643f78cd23d8a172cdb706163252106d2d91aad066626e922080ef04dc26e849108f62e3c25d853700ed01d624d92ec801b00342198db5033235f403a820d162a3482106c075049217c42b28543086600342188e070e9e1d443b2870f0e2642dc2c78d9d0cd63b3c85684391c0a01748d5419980ea150c2188433001a381c2408e051b6a0ac42f8814f171634846da8b1504aa36d42408e050ac61d4c3a887710e26163c0cc902d01f60b820ccc66b1bf619c48778e0c829f00b496440779bea07da03ac00d086610c4703820d1afa0b941fb80750176402c16840758866003470582e5193608346be84311c0e12047028db5029e2aec03a80770e4e066476b84b18b76138c2144199a51a16ac224842680eb10cc0068e0b05ca326c1068d7d0862381c2408e051b6a053c1fb857304260f4455d80bd0472108c26e84e309ca01d482884b11daa06640fb802902320132258cabb096204640fb833f20161bd42ff8ed70b5512c607592d309a1053e01a823b04d609a45c58d211bf601540a74481887a2d9203bc00d086636d41068d7d05ca326c01a8e0b009e018c5c58077047609a46908dfb029f0c5c0bd814e80ef0034219820d1afa013c2188e071c160b942b9821319360f4455d842309ba138c2268e09087e107c22a85ff0dea10942d492eb1a42122403b44258b3617e2211c0571f0a109203ac433001a10c47038e0b05ca08346be8573193600d455d84d509ba138c92f8e09089a10fc22a85ff0dea0ce49478dfb0b524bac69084890c0a24843df807487ef084c1e880bd03de07cc03380b5088220b426e813b00521134088804c841b10cc0068e0b0c2e381402e8423041a36742188e0700ae138c21f84390ad62aec6da8d21047a43043a7870f07ee12cc76b84d0841b10cc00684311c0e108c21f84390c2e381402e856b078e08341728c9b006a382c55d80a1090217fc85b876b0f421c5c1fb811d24be12cc26e876e89030284219800d0862381c211843f0872185c702805d0ad60f1c10682e5193600d47058abb1b6a42dc3b587670f421c5c25883f7023a497c0d284b309ba08ec12284810b5637ec34a92848edf4a1424044238866003430b8e050896003421984311c0e3b3c6ce80a100ba0f1c10682e5193600d47058abb0bfa36d485b876b0ece1c5c258925f034a137411d8245084649ac6fd8f372519) (ReplayFast.packedGroup 6 0x2b3c0258abf063e2a12025ca7f1ee62b3c1828ab7150a0c8c531812d03a2290c56184ad00960572521ca7f159a290c53f8a85060a2adc7b98acf0646298c09684a31d6529860108290948710cc521430594c20c1453f83091542300c5424a6194fe29941878a61157e300c56c4a6194ca298453f830f1e962b3a530ca65027a0b9c5304b3d83a613f2532c2e714fe299459e8a6314c3445c5304ab984a6272a543c00f202d29965328ab9150d29965328a7f16de2afa57eca3715de101457e415b8946056a53fc50b1ee629fc7fc8aa1062a2a1c0e88b389ff33dcc53f831906222b6459ec1d116793dce3f984a11ee53d2e7a5868f0fe529fe53f8aa10636296a53fc317063229fa1aac35706aa43827fbc34f13692af6494835911850556021815495732ae456c830515793f7e2b985a69fbb10ac5704ab9861a0c7c55c4de18a1a1a642684a818aa60c346f045818c0a181c54b8581150109ee187827a9ee71a3c7b94cef8d320dba530ccef14fe296c1868a6099df33bc55e830b15413f5e0079108957718143038ae50b022aea295c3df07ba003c2954fd584b2095c5e54fd38dfa3f72695cfd10f961f548e74ca59a560c8c6524fcd890e122472b90771cdd3f26092848708c9325e1918c969f8f371c685830d1b653e862788428990b3254642830d18c53e660368fc69a3f352c1878d1e81ef03dc0144f8981ae033c0b847cd831607fc3e6421d8aa60c6412c90c7210e08727c0c12508cd3de62cd8b971e8606827bbcf43071206827b3c6a90da922de477889911f61e0447f40af815e22da7b1d23716ca412a373c6ef0dce1a6a344c5730426155c3448ee524f62cde2de853e8aeb15d490f4017802e2cda6d3c0171b4d3d6600b901a884b005c2124f57802e4b6a31cc0170c713d0e00b92aa8adf005c2b7419d802e067279cc01725a13cde00b8f989e5f005c7fc4f2b802e3fda78ec01724c53c4600b92648bf3005c2fc4f0b802e3f32781c01722390a1600b8284831f005c0c74ef7802e482a2f2c0170bc93b0600b90109d7f005c8344eb7802e41d2748c0171e393a1e00b8f569cfb005c8014e65802e3f222edc0170bb538ee00b8f589c5f005c79c4e15802e3caa071c01701c5382600b8ebe82e3005c0b8464b802e192a014c017005114fe00b853e9803382475b408b81163002620c2a905563102704c2a90556317a703d2df1a112dae3038b6a9c0707fc7a14533808214ca6f5c3951c11375601f91228adb155c2b64393832e0e4a1e7c03f079d361e2ef92e69af71294852484f8162213a238c53d08e1359e0ff8d8697a7080c7eb445b8406116a3bec40717a5079630981e48a5b096c785424b86ba1df211fc23b0a5a084c29a8d67022a091c2d48699047e33ac685824b16a9359e6bd8d67107d364637e8fde9b1b0fdc268465b8cb60ed2227c67b0426406410a89b9089d35ee10a8c0499ff33fc6a44d79827e01f40c04d6781aa47ba1c9c2ef072533f62b9826b1ee11f2625b83da896b42ec3e484b498a319fc34586f4982f073c5cec0b31f892e5e00b86af0d6644725b5c30d21150e861d08996963f07fc0618ec0952713b4354850090bf05cc3348cfc90bb305c6ea84331bd5216e42d8ba3080e395242dc40508062eaa42cc4071c5d215e10692151a512156103921890a71c247d148518e121802427c2bb2521212e5cb84031739210e20284091c7520e638485a11f4508fe11f8b6a81832c7c06048378cbe0d1a41ac6ab075e3df23f2d1131f0239fc2188c428f9f08047c447b18e0e18023d4c20701aa45123b4cd911a160a846e24767a42632b23a3c35906be265235ec0ed25cd1a7e35e87d6832306444004657889611542ebc0ef088d07c60f886f48abf15548ce455b8cbe0d0a29dc37305da1da47a74539824a3b9a299c1d31e05145e283850508d1040e1028102881f17ac21c845287a7156c10f43d1861a3bda1e7c555043d0f362a8871e878715ac91a439f8d36009e37586d4804b1d9c6bc401f9f9613f200bc84b003e005c41b83d307a200947e588590316217c42d86fd074e07fc3a3813f1069009600f801710a2217c41b851710b5005e1e88025002e007c01380e1106e210c063885b1c0e07fc70a853907a6112c7dd851305221f5c7e58f2710b213946c642ad8996041c262402790b6007c41b81ff247e214470388550a261f5c79387d50f963f4442c84ef10ae3d0c425401f9c2a007c076872b10a20ab427988591c0e215406a8fd10f9e1e9427a8857040e4514039885308960f5c3838026855b217c1568e0708950ab670a801f01da1cac428820701aa45140398e0710aa0f441e9885b10a6473c3ec87d50f4a1f2c7e888590abe13c4371885707ae009e207857f1f45007e7038e1510aa009429c83d107a6210c013885f003e3eec148885b1f96173c6bd86fd10b20e54838401f9c2a007c15682b3845618a2156c843004e217c42e85cb1c0e21541e883d323c20ab47e58859082637aa156c84323c2217c42e86fb0bae21441cf8ee90ff61fac74340279c2a03b41e884f310b2007c4218e0710aa081c01285390826009c2ef8f931f764b9c14888392072212c69082191525009e7038e1510aa0f4427988590826007c42180ed004a21742e682ad1bd60ec48f0822b0bc5007e4218e0710aa380c00f885f0b9e)) (q (ReplayFast.packedGroup 6 0x3eb472b803f12e6177c6828e5f034a45ac57e875f096641f43ca84cf20bd036616482cb0ae6024c8318fad1cae036438b848301be2d7c0e08cc3144a121c34485570c1e39a42d1870709e620aa06cc0b101b207046618a250eb70c5c296c6890aae2fbc7154093808209ac0494193832618a4296471da0160b4a296c2a7055639ac14a8da3055230dc05882930a5a2b3c5618e568a5b0aac15381931b0639ac14a8da3055230dc1498acf1cae2dbc5d681e58eb60b6c38e4193854e0aac73582951b460aa461b80b105260b240f281930a5a395c0248115022e3ebc5d680e10a4a149c2038db11cbe460436c452d881204545d6419383ca0aac15382951b460b24735854904aa0aa461b80b1089e0a4c2968e570092045c07081a31f5e3f6483b8527090636c40c98a3b0c2200a46618e11023a3232296ca4d175a03ec1648e6b04aa045c29680af808e02ba296ccc3144a14b418b830b1c563804198861505ea0bdc1c18a688a5b1c5c29684871cbe1f2473440af8c2202bc51d4a4d85960b24735854904aa02c4227804100c63cdc089811d0d8604dc6618e690fa2395c07081a31e564b947088fcd19191f46243871714420c5c71541e585560a9c14a8da31cd60aa461b8293159e395c0f284030812397c5d6806f22fd079615582a705260aa461b82951b462b3c72b82c91cd609545b78bad1cd6037c5af81c1198628945ba80310fa21c5c3a784870e1e39a40e48a4d03c928965128cc2838302c42c081c100d61b0a06cc0d92026004c6618e1116eb0c5c1858e2b19c638025b7c29305560a9c14a8da3055236ac61b4b0782ea07da57ec92915eb0b5c4464aef9cba10245d24ae59c5a0c8c6544ae1a0820a4256ec0f522fd2b662fc850a959f01248904297852e0abc68343a98752276a566c4bf07f52b1e6a3840916b51d6e13085470eb52b167d68e56958710248748bac957f1b6481e4abb9f5a2ade2168d3e90e30104890486f8636352a435c7df01b9219e096802885cb0b94703414590d621bc433814510c521be0a0814310dd21ae4358887027e21c2552c3170636346a550cd1b183e37da54bcbe920f12a3e2638a84951702dc77b4a85826205d245bc34b116d0b9619182e494ff365c6f14a6da0b229b2291c5530076148a536cc0f1b8929a609881f6854b186417b401d8036007400c85951ef10a7e1528a6918920a7c6d44a6985420adc60444eb89d607c2532cb9707d9296e18e831f19290a965fb8d5f054a340a0cdc19b032e00a252acc991a3e31a2358c41f0d624ab422344c38986137c27083ed0096465a526c4b3096e425472f4a3b80d6019c0fb4a378c0a3f22510cd49146e0c2c7008331144128de01e83d90f1e1dd451083250662049c7004a2d870607da512ce6f1c22122c38b4a2199fa39ac13388211cbe018c51d8e570806352404d91d31f5630dc6e782a904aa242a50dc5511f49285e1878cf28de7466469b41b78de606dc0fb49a380861002320c32324a5184608b86c28c1f19044d1860f0c2217f4509c5ff07d9268e7b78640933b3aec48c404b80963e62344c04b0d1115d602585749333012c628498d80964a2a30bc04b0c2d20ae0258db4904f012c690482380964012405c04b1dad0bee02582fa80ef012c03b480780964b1a401c04b25951fce02592828fdf012c79847e3809645ea3efc04b1b591eae02592848e9b012c93d46f580964a3a379c04b21691bc60258f9a8dd3012c84b42118096084203cc04b00f1186602586188387012c0e146d9809640ea361c04b1d2104de02581368c13012c73e45c580963faa2c2c04b10051606025882a8abf012c403450f80963db2286c04b1045142e0258e2e8837012c772441380963c62200c04b1da50ff602587aa87db012c37a41f7809607da1e2c34b1f4e097492a4305809606dc76941f580963e641fe404b8de607d4182804b078a2c1a025c04b08020c1421986f303ea29341e2c6c305a10c16025842d0802012c2178a5480971fbc182804b08020f1457086c3180e0b044a743c5860a012c28789990a16104c4ce43058a1a132c2518a6909222b94092848309a219ac18286d915ba0f147b98aef1576012c285850f0abe2a2c1f583e907da082c2a9803b134618c4402874d0e1a16bc04f841b1fb9157e286804b131912b629885290b4d100641383059ee614343f18aa5080228942c08a370aa60c14025850d1426132c26885c5092219ac51686050c62202c3ac855f04a2286a200c581060a0d2c02586e90a1a1bc401882571ee610043ef8483093e1244268866b0d3645f457e855321122aec302840515e910063ef8f73060a160412b804b0906128c24f871714d22bbc0bd83050b02095c02584830e2e154c8378a650012015484987f3080245f42568a6c8b03285c30485850fde19ac0258a8b0fe645f43478a8f154210142c092508b0b18243358a170096296c2c287f322fa1a3c7658a8f15422a2c2c08485080a3c4a2e2c48b090e28dc2e28a2c860b0c145104a638ea21c4c87c418b83163e322d2c5290b49161654b858514b52886510850d099612845314a65806209045ba4a63959e012c374850d0de2124425184d1158e298c24f866b0d361814561917d24a2101456243c78aa23dfa1e2c3c5078e2b72521c49f00b1012e02583059bc21fca025ca7f1ee6) (ReplayFast.packedGroup 6 0xa4c04642db84e608ac13b819300020a4c4b9888305961502046c08d12e5064e0c985810122430a0bec17d22e9070e71e82ab1a65064e2c0808f01da113c5128a4d04e208ac0c98207031e07dc0e18021017605d425f8738838722240c982070b02113c49e8a25149a09c4165822b20b2023c04880ed00020a4c32592911c2a070c54584d7156e266442b84cb171a13d427882da956f133c82c4193927a28945268271059608bc000829303260a2c1da4193889e4a444cc855d077e064c1da4a8b951629a2549cc41231529362c082670c5128968058fbc94430c2c6fe493d8b02402c34a822f04562f8c44488919ea64162444c1150b01220e7c28b6516e51fc65fe809d081231048c391908ebf22cc15582ae8e7f3fb47bd47398ec2112a2c0d13304ee09cc11580ed00020a4c2c090d1077e0ed41b486ab09fd1c868f38bd1056231ca346c6810d1a0fb216dc001072a263c4c888b1132e080c9024193851a2b62046c293185a064c44082db2366306c0b388910efe1cfc04642db91120b6c4db45c5898213422c0c273045609dc0008fbd0a83213c1b484ff8d0e1a5c1f644cf930e26bc1a788c2884b3bc426843a986ae23321c7cb23184a101461342e3a0961342157ce99229a2edc2018bba854f216c5778e4e85471b9c83e4297838241f47a941e58af63b620e0cb8d03260b6c444834f1105064e43482db119d036627e85011e864722057ca9309f1024e38286d480030a4c06c82a7052e02c40c982af000243a45ad40018526036415382970162000404980af03260abc5678d3f0382406420285811a8107068748ac683270a4c15382970162036487e829301b20a9c14b80b100022b3c04980af0326355480c84050b02357a0c9d0e9232102be049901905260a9c14b8001159e036405782af1a7e10b47678d42815f00041498093203225cc57e82a7052e02c4874826f069609cc68285df20fa2bd456780d919ee35545b3803300a607946af916b034a1d7c3918087020227643a589d481270a4c153829700022b3c06c80af0326352469f81c1012628845ad41c181b20a4c153829700022b3c0c98d3f015e460c5634193815e0a4c1538001052e0b241658acf01b20abc6aa81930ae6024c5b384051abe46041ed84bd08aa17fc1f680df0b7a36c40e486d88327036414982a7052e000456780af23064642057c0d903260a4c153829700020b2c0e080af0bfe15cc6a48acf1a7e2bf42ce80df085a350c2df8f5f1c8617147bd41c1815e03640c98d491f461c1c2e789da83270abc06c8293054e0a5c1648001159e070426780af03262bf4134893d1a75064e1578fa30dee1c243838af524e60ea48c181a30a8635bc6aa80bd16ce4ae401e880d0f2e13fc39c8d5f029a1f240928d6c815f0a4c4b9800181da1c74153811501da0a5c05880d9089e0a4c00091af015e0a8c1578b5b032635047d684051a7d0a8e08a8b67071e357c7d684051aa902be14982a701da0a5c00080af099e112476791af022a03ec06c82a316b635246a08d43005e1edc55d8d4685470a4c15380ed052e000405784cf235e17ac1658117022a03ec05880d9089e0abc5b38d5f005e01542a085730bfe0b8c39080d107520a8c108828d0d56109436a85571f151c8607086c3037a28ea361c2391e5638240fb42e38476021c17187208a8335bc13087f10a823ebc2a14001854e045407682970162036414980010d862d6c6a481931f5a34fc510c4051a8212042168d42832704545ad8117089e351c56384071a7e350402481928d8700041538117022a03b414b80b101b2113c14982af16ce0e3c7d68d55080a357c893806f1a761b0c267817b062622c21c7c11516ce045c6b79191080e01246af819381c20f6c0378f2e80030a9c08b811501da03ec14b80d9071e3eb48b1823b045a09a436184cf032634bc5ad8d491a7e05ec017854d00021c9421687971a860f642df90a9090e351249ec313130d0e3e1538117022a03b407d829701620364227829303262d6c6a48d4704c217c449e822d0d86133c01787b71a8212041ed8d431e5e03840248ab683270a9c08b82970526458c225838f01a2064a1c7c0ed045a08ac16580b1089e03847958f2f03ee0f6c5428447071e3d7a438c01b1e6d1f4694682908eb7131c1ed461183b646d411c460f8dd61b8c34d43a9875223ca296c1c9037a07da14bc0d9052e33fa057c117015d133e06c8c73055e31a20e0c0b10382404a153c0d917e506de20387f0832723cc1d18986822701945b28d5c81b30364076871d01b2064c15582a7052a368c1548c3702262b140768555022a2eb483184051cbe46bc03787c9224e18447348e2b198604940bd8487062e424a089c0d903260aac15382951b460aa461b8ac5059603b407d855502262eb48318117099e397c02a871f090614b4023861100d606da296c5551986289482b852c899f15cc16580ed235e01bc3088a250d124b12089c555059603b4058804100c6044c79b86c3026e330c73487d1090e09445108e2a81b3064c15582a7052a368c1548c37052603642678ac5203221c45d684051cbe16066828452899f0b241658093175a418c5628573016215542028e5f0f92460473485811986121c09280df034632343ad8e1081b3064c15582a7052a368c1548c370526036480c8d83047a))) (q (q (ReplayFast.packedGroup 6 0x70404e823b00020e54805869504d208ac82c88b7117e3ae41d48f3d09a6031c2e687d717fe3c9c3d98491036610dc62b817b043513060e0808b000213044da844a9467213c165880a936b3e142f48891909e202a260c0010526402c7de8695045a022c07681c1089e045c96a84d11b620dfc04b85c5038626d214ac2cb04dd064e260829502f6064a359ccd7080a2d32357c59f0d061664285880b0776170635786b31ead0706000889103a6022c2d084d101161684149900b09a622448928edb0b3a165c00083b50bfe112408b810f0382104c37585c50ade170404b819f1e59104e1f684131515070642780b103820fb2510c5c10add224604585a101da3e4c6c3826911211d7e54984050ebe2a4c202924f055631224dfce37173e101471e42a5808245bc88d82a522fd26d61df895181963cba3c6ce0906d10a963c68584826307dc09882a4852b25446d082951a75254615589be92233fa430048958c021c1c1df488380960ffa438c46f0fbf025c3ef81a08ebf0aa489d46678672070a260cc0b055646120e1c6cb0ccd025e08b810f03ed022e045875f10e2070c7dd85df0982025c020829890e3022c0e18293144a3e5a3afc1c3011621c40e1808b0526458c7cb875f226121c67dd8afd038626e43afc1c31105190e03382388c2314bc7b844c1803221c2175cd3d1a3a0c3c63342d995862ca42048c46839b034436141c3839a070c7d187090dca177c0458b2705d6022c16c809b0592022c16c81c31f461c240e68b270e0e0004149811909a205cc26081f685b31d7c0e18fa30e121b942ef808b05b20bae16981f305d50cde28084fd09223f2a16cc75f046e022c0e18fa30e0e0b6432185cf0bbe40dc0e6870900022ff404e826115fa0cdc56383db06f618423afc1cd03863e8c384808b164d190e49b82d7112913061bf83b6866f2ff45a2809c85b307340e18fa30e0e000414980ed21a20efa0e6c2930002070c7d18707098202c437285df011643a416c81cd250e071c19b82d3048e26d40f99178866f070c7d18709059209763d381f6839b0a4c04590e9089e03b47c991af022e07dc19b8e0904ba01240e642d98116070c7d1870906da09745678930839b1d7c49441c38562190c04582931f2e03b40e181cd21a2075c103844f00020b2c03190450ec207b419d816b1222458c82092910c122ff4549899908060b62488c2930002022c7cb80ed0386081c3b087a70c851d860df81f68c870ac404581cd05263e5c07681c321a22c9c0eb80010596018c7b890450a5e2ff45499163208228cc20192910522010c4cc837b05b3348c16c41cd8526022c7cb81c3040e00040dd80d1039a161404c41cd8526022c7cb80ed0e3a190c149808b1f2e070c06880b1089e081c0768001037607dc704884f14762b1438280b10526022c7cb81c301a2113c10380ed000206ec0fb81711c12073451d8a8505b20d9412e89830ec2173448847619a76288465a46438526022c7cb81c301620344227820701da00040dd81f702e238240e68d7d104228ec8c98a850a4a14bc29882910762190c16c895122c5070e045829300022dbc0e18b730e0a410494882b10b030b2c37a850c8563406422541c383862dbc04582931f2e03b4227800101d62dcc3828b7522c6112c80c88210ec20ac405d8f5f0b7e316c948837b0b9a2b1428782d906ca2e3454380170b012dd6382865f076a0dec1c0834905960fb25b9c2930116070c0008b27076a0dbc1bd842483872dbc14980010162213c89280e1207a00ac020804703862dcc8058b1e96e72dbc1499125207a02c4070802b0082011c0e18001076a1df61bd86cf83b613420e1c001109e02c4149808b1f2e03b408b81c30e0a2b1438e41c38526022c7cb80ed01f600046be836d0ffa208411c8ac504ba070c29786cf05220dec1bf81f705b205d40538d2909661df25b7c293077e00025a2c2b1080e316c1558bf6964f0db43fe905885630aa41588bfd22a6027258fc7050de92bd689291dc85b3246416c899295df177c22787090bf20fb2567c8a3126a24641258922958f24dc0008395126221dc493820520b526d60008395126e24c443b89b5124d2b162878238958730ec61f8407164d2aee7c2844c956f26447fb88cc95171abc29f4871801e21c2332cfed0cca14fa0efc1df163d022e545808b149b4064226408b9516293404585df045e08ac1168be322fe0a5e14b90589517293404585df01da3e4c6c3822f17c641f408a889088bf080c22f49b5840a41221d4c9b5075227c2526c27304ee08ac045893d90720da246cc20310d111b6310813708da05d2444c0170dcd1fc66258c43080a2cca3d5cf432389160646c8581061e37f41588c208e731eac390c1371ed1199e36883ec8cc7481c66e460b97ba2f942168be08b032f641588cb489af072c10444c186fe06ec1dd43bd877a33345a5840519a90ef61de840908062d121decb43080e331a16dc6670cc614fa0e0c4c103ee0dfc8f183bc8327320c630408b8326022c16d827120b208ac0e0408b8116064c26b92268a8316ec1f644d78526064c045804104ce454216dc1930116099c819408b83260004149827304ee08ac16d82992016135c93889730fe21a5c34884ff18020e04948898d002200843058721194a0c8c158808a89af09cc11582250326) (ReplayFast.packedGroup 6 0x3c443478f7c8e8f1aac7be47319c5234bc12d8b928e3b1bac510465b8cb60efa36cd25b12d91b3e268866920391a1633484c88cf3138c27b45e3a2e622aa0fac1f51185169e5d18e2302f632e2272c2db11d50e761ce88ea886f382401481f7026a0d22215c8a51282249448d893b1272059c39843c5926e0d4c4dd435b8b0a2c1a155c3c520b90aa63a382a906b62342154c99506be22c214bc44f002e1b5211fc85f09a102e605c819d085507d61af89d8836716f41f6409989ca06cc154865f08920a5c00082930bfa165404c8c05022a045c7d6829d0cf207d406580d103760aac04b8e09047e20ea04cc2a903661c242fe86f5052e0a4c10a85bd172e36c493f8291046a004404c85a705ad0aa60d987091f460a5c21b8293022e04540d9844900023eb42ca85e3053a07d415586991f2a0aa233cc59b0e123b6c33c45e3852606cc21b85fd0bc507d67b2916503e9178e3418709042a299440585bd1b610dfe1bf8c2e886f301421b84e482630e0c09844e590a606ca21bc29703661c2410a8da705260b5c21b9289252110de2fe880a8097012c56681f685c70dbc171437f886239421a1cf670a0107360b98a2d1de106de2048b8483673eec367868509ca0a5c00085eb01f646bc38e836f20e60a4c8d780b1042a043c08b8297000217ac07d81b7078a06cc21b81cd0b1e43540688e090db107360588215052e0a4c6d885e3046e08d42af81cd21a906ce058821520e606cc1bf837b012e0d0c70482cb01a222520d9c1b31b611c761b381b7078a26720dbcd0b1b8a2ddc6de8dc320ba153c0db46cf8d0a112414b86cf0e3a000414e84d106de05cc7788f630ebf0df404b46cf852e4a340878117052636c47c9875f104e1b3a3afc57324fa464c55f42ab800229fc6c982ab080a2dc238ec7fd06da0aa2342c4e5052e13441498c0505ae0dbc2d38a6d06f63bc47a945a7a1a60ed2272c1190222045414b82d7180a13941bf81f706de169c53644e5822a301416b8297052613942c783b68b4f1e9c3fe44e5a51a2b82229cc890646374221bcd0d1b9a2de46e58549036f00c40db433f96aa34442028d0e85b70e8c1d2890085af00042728d0d18220adc6e742d3939e276c4ea89c11a56274a14bc839052d0aae0008d94852f0a5c7dd42a980021da2152cebf21a10a6601e8c62852f0a5c0768d8706d10a5e14b811504ee03b46c3859d052e00047a98dc508923ebc7678dbb085a36fa14bc0ed1b0e0da40768d871ea629b20d9c55f076d064e2a79258814f0b6c1a2409d8d324b4a046c1891f19022e2cd87090b2a1a142858a65076d016e05b91568003016c0d9844f011600041498f970bbe02342cd85950e121a0c2858436811b023402d836e811b029c02d808d0366026c04e905915fa01fc44940a78116029c34c80a70526022c02d81b300023e5c04685df0136418462e8891032508368178edc814f016c1b780010366022c02d809b0526402c8308c5d011a064c9468afd1b620dec212805b011a06cc3fe82ab00fe020c43b408d811a0b5c451408d836621a202dc08b00b61a6415481b308a6016c0458683011a06cc2f4900f052d0236000808b00b60aa44da85a680b70004149808d0532402c045805b04d20b4c07880f520323d940f9826d055206cc22792d512e60a44152820c80b7023414c829320160aa40d9808b00024164440822b04de0b4c88d81f325aa016c1a0408d80020a4c805808b011a09a416782d303e60aa496a8db1014e113c152c559067e0da2053c2932016022c0468269059e000415492d51b620dec0d9897305a603d480c8f6503e60a948308c5d089e49c41b480a70aae0cfa046c2a903660a4c00082a504de0894115808c8b4f06cc229433f851a0dec16d83488553022c154826b203206cc22642ab96b20aac5cf42a9811606cc154826914990aa604585a1201613441548669201d0aa6154900b03660a5a154c08b0b420aa413489b90002213c805808b14261344334836885530aa404585a104de06cc55d8001037606cc911900b0116213c16481f70b8a284a154c29301be06ce38e81b30552022c149900b067e0a6400090412522202a154c33f01da434438e82a90366022c000916320160b4c2b985a70ab2083493b880b098e1b2c280471d81160aa40d985aa85530aa4384808b1f2615cc2ef8fbb03660004149871d1ee2410494886f48e3b0aa48d782930366022c384859b0bbe3e4c33d80ed067e000486886790d0a197c93e809d20b2003c7ca87770ebd0aa60458fbb067e06cc0008293251a0aa459390410efa0a42154c33f01163e4c2b981b30b52134c241855915264a342ef80ed21a2027422491af0ebe4a045fc82a904a61c5c452893b11be2f4c49f46af9f16419a19fc0ed0366113c0458001067e081c06581bb01a21c742b98a3b0d850cfe07681b30526022c000833f0b56402c1698a331f790cfe7dd8f930bbe213c0588573207a08e42ff83ed0dea0cfc9469157012d19e62ca8a650a160eea24bc4970c41154637f8678898315442aa92491ae508363af809c814f348c1068405014d10de20983b68383231446588c90382230210dc9eb13ba27a44e381c19f661e2c1bc41b38382022c0d9826b056106ce260829301160704076844f000243440d9844b0bd21aba0d9c4c101da046c0fc90d10116)) (q (ReplayFast.packedGroup 6 0x32da04ecd0f1bb60adc60940998002318c64982b717a900761188709003a3e8a038c18920510076118809904de197c00e809d0462166c2ca809900e209bc32f85fd23de142a10dc8cd13220d6449841c186b2234a038c07110a608c2038c23104de197c00e809900e2027606980cd0d320bba038c26f013a05cc118870908923fec0b581f303d207b42ca859b0bfa1bd420e857f0cbe0074038809923de03ac2098f4300e64284820860905820b1c13c83951f261f8c3448c2905a6086c1a08d2303820d6449783e912550d064c48997131e34ac4c2409d846209bc00e809c85df0d148ed8e0884630074038826f06de1092053c0a704260d0205bc6af0b51007611880b70e1209bc32f809901aa043c066821701a6382408b81f7026a39947d187090bfa00741f642a3918604fc4794231816e1c247d1826f016e197c38482171b4e02642fe859b07da186429f85bd058102de224826f054602dc08a83930132033410b80d31c122254177833d012e17f42ff8230872709bc05b907301320a8c066821701a6382404b8347026a08d473242a384de026405b82a3050b0b041bd82c684633cec1f640b786de01c6224826f050a0d8c03880b704d2363205bc26f050a0d8c03880b70132034c066844f1c1241cc1a4823116ca11bc732425d8c3e469c418407184de0a1404c80b701a603541b18df9022a033412e844f1c1213441c985970b3a0afc03890511eca006c04b8f7711bd01c625b813900e239921c9c26f050a0d8c05b8df9022a09ca12ec285016e026408a82bb04de0d8c268825d07ee084c11882691cca49a41c9887084bb09bc05b828506c613443348115042e37e4139859d04ba1c1c2af8f1d0bfa199212ec0b701320a14137836309a205cc06a875f077102de137828506c602648f785d920e619ec133808f0122046408882c1086e02dc12e467b8bb209bc142836323f219ea36bc43319a119ee137828506c61764839844901d61b5c1a4446f89a211bc82845d9813247bc137828506c6165c2ce82690bfa0b042ff8d8d066a186459b83ec85473d8c2684285850a045415144aba3b63c2a151c28504de12ac2d082a28957026406980cd23be382413a9073012e08c41a281351cc90bbe04c80d3019a382403883411cca04d404b42a3a3be09bc04c828509a23bc482582311cca0bbc2248f62850b09bc04c91ef0956023c048867b0b421c2483e8da70546176431c8285099519ee2558091011e09bc2688285813247bc77882c108920a147b144ab8956168413b456f86ba2792255c26f089213448258669046602648f78f6304ee17f42ce85ff082509be2b784ab0cf6134404c876d019a034c45f87df23be05c42ce826f089217fc2fe810f16ca1fcc75b47df822a1db62b784ab0cf613443b685ff089203ac2fe88bf23be16742cb826f16ca1fcc49e853e8edb19ec2b788bf01320b0422490a11d9e48ea33dc4ab117e09dc83984ab117e10542b78099023204447dd8281235e22dc268456f907212ae255856f0ff912ae462856f0eda12ac04c80d50e0e3eec7cf8f930576045c93e857323263e2c00d85571ece1f7a2b7c8c50eda16542cd867b0bbe24f456c44ab918a244c491928d01d602648f784d1095615647aa856f2039248e46285fd01321db48f7877c922724e4462c58f0edb23143fe89231f2649f400d857319fa24ec04c8fbb05763e7c2ef88c501aa15fc45f85ff0b520bec2ab82fd132a1db449f89128edb4824971876d0caa260249fcd2f1b72094c5c948c5813224ec06a89230b2a166c7c9893d24fa464c4628aee9277248c49d893f0ab23e2c7c9493f92761ff4255493b8132248c49d91ef0bfe11242fe85950b361a0c405841d0f52232249ec09905063eea49dc92319fa3e4a49cd0a1095722fc04c82c1095630a2491c9231f3e0262492c7090d35248e45f8853124a04544918853117e24961558912924722fc429809908921ff41608ecf122600947b88525210a30a2489c9351246249c49b82e91231243e5ca8433173d0f161e288d2920f23ec4c88399138d237e2fe8449256212f45094197832e399223bc2f308ee0bd2464c0d909ce07c2339c6f90c4e19ca462c01d012d139e27384fc87430e844c24873a45e21ca438c4d10132034c06680d5089241cc139811704262d940b884c5208e21c245fc93d06c922de048864b02e204dc26248a5914a2cac2168b30914b10cc2178bc2910304dc415478b9fde307234fc6fd0d3e14623c0cf1d07d90b8e2d084150e0e41cc6d382a30abe005a04ccf9305c6026445b88811f2608943c582e3013222ac3c088a4916f08ac48448a5913a244c48791bd120d22565b2857120960fe23c0c96912b61e044b64891823204440fb46658cca0fb23c5c78b01da361c1b4888190721e2a434c7091b4d0b9609e82e4907747644b7478b85c60264484477d9e22202a36bcb65047d0b8e171844916ca1df411f86d685c708ec3be82e30dad1df642985fd0dae197c3be855f10a616542cd844f15b11df642985950b361b5c32f87090bfa1bd43be8f9304263d0c2098fbb01da16f46d890d109f91df636b870910a617f437a85950b36197c11d90411be2104c8158fba8e772df44af46d784760264455895b12be25a41a981670bc620a47ed873b0dae1dec19782251f251dde3a690988ed3) (ReplayFast.packedGroup 6 0x14bc89447178e2e210c42546178972185a42bc0011155209e22081f68fc7120c7b4925c8c930e1432447df8e12113c2f087ee8f1712dc8a74767803a29323b0c1cf1f890df61be89868ebf10b45cc41b3836636c238dc90f16450d5e477889906ae23fa38bce3510b22e520ffc20503fe218a379c07f11451b665d08323167d1ade2ef875e8d5f2e5407f8c248d17003c1ff435386a6260a33dd09f043d068600d81a08cc71b6448446498b7a1ada1a3cb65068d18d600e844c8a1b15c4441442b9d6a10ac2868dd08c5f1ba429f45798ab23e0a1a3d04b07f23fec2bc83468bf715cc64f415b82b636ea0d0c019034228ea2e3c4390b8d17d631a851b0c5d0f3602a83cc8bcf17346e24191832217d21a9c99d11620d4c4c04581860634222bbcae51a5d143618c8d0c89d704d417c442b9d6a36e21e2c4a325690e9e2508500870707dc09b887086fb276c1d388f286b70ccc1be81f6856337ac52a429183da17ea137c1cb0ec1009601281150135097e0ce84ec84bb1bfc38d41c7863a21820ddc1c7037607da126c135204108de4958c6283af00f47a341cd826a00a20adc7171a15016e76e8f96804b056c0128fff093e009633d8025046e075c04d81cd099609b402d8cfd0561016e1268ef0804b0734269809b00b61a442658cfb07061a2c8208df1046e075c357825d04fe0a0c12f80250d2a179c444891905220d6c3ef8931078a198c13788a086b71bcc496814311450a46489842a84bf0d6c7d5425d8d5e1a2c805874d0d2a26647b885bd0a4a2504148424d82e60934828405b839a134c67d81070996026c11b81d70cf601cc12e83650d5e1a6c37386f70e0a1a547b8853105ee143402d8fc304be215c48987e284bf0d94039825f122a247c44f908322d9097e7d583b9037e224425d825f24b9016e0e683650996026c11b80010fe6016c25d925c84bb073426981070996026c08c8111046e075c33d817320a2224412e8ef10d2e44cc275450d9316215c4e8435b9ee215dc9708f710a1a149432441cd89421d9c4e78767039a1e2c67d84c723d21b9c307809b02320444357869506b616047b887050a620bdc02d8fc31b39016e11b800100b6209617e894c8ecf128433d823703ae0734820844b104a1a4c3b39018904b19ec22590190136073432f878b0cf608dc820844b0222075c3738447084613c408c84c711ca0b444128fc307723eaa412c83b104e4afc27883be8f1741040e68697046e19ec225901903ae1d9e7c28e050962160215ec8950c71073611b81d70cf6112c15e81cc8de71d9c65942bd9f0a38142778056839b0dbc33d823703ae026c379844b09a2073438590191c0a248c271850c839b04640888ef102e641440e6861f112244e415e46f386de1bcc04d41cd839a48da379c67b046e402c7de8d7d09a2046408881d70896111c41d8057039a1ad428684ef0e15198e1ac8d808c17182c331843108663322364cb1504aa435a229c2c108a60b1a11bd041046e056e67d815a846f447c11b46498d92192211bc237137219ec345867f0eda112c258843f07d90e0e0b9904b1de22244336825d07061bcc828423799f608dc3c58825110232443b689d3a19a14dc5c748818fbe3be2412c3650f1708dc4dc809b11021db43c5882509952206265817311221db449e8df48d5f1abc89844eb89d62202126c25d112108de2508237049a273e67e867b0561093611b89b9098e4aec349809b022219ec4e7844a846f26e433d844b19f6131c04d8119022208dc4e983650dce24bc223835b1df237d4841852f049908de4dc867b089637c404d81190222274c4f486e7088e124411b8a13083e108a509cdf503ee0cec34a42378c1e197c2ae855b0c42108c1f4823693d3112c34b89cf8eda10fc4e749d38f161db24e7d04309621bd24dcc9b909a504d609a8a689373127c4dc836b05523be2497c92f1a16321c1918dc693731db43c5823e936b1504214485d980a0dec16b476d8eda21724cec359069a22f22dbc7050d3515062db854092b30fcc67549418d56192249fc13f030124f62db85bb09fd24ee26e8c9092731a447a4492f954a318c18c8c9492570c8468d43ad840e0eb2491cf710d5e143413f8f4492272af44c3424d9ee20932154c2a9114646fc49a48df963e0d92462c6f51589114e13f83b882ab114c686412f825e055245fc63b0a1522562de85b90d190b961728c84911711ac1b6478b887a42fc86f476d8f1610b42188c1284bf094412f876d111521c6270847e8c230a0c11b405b9122016c3088bcc90773e147af8e048fe71fcc48448259de2066482847f392b60d4c45547e393ae276c4ea89af11861bec8b647e19ba232242458dc88b4b14c42d247df925a26c41a988c68edb31c42438d528487090c6ec41f583ea24a23afd0371d811ac67c2844a848735dc1218d0e8d5f018c0768824846f08dc29f468980263dd233dc01d013517ee0f481d48bc31c2453245d998022a822afc44f1e71144600085fa88df00046cc44498b9a2562136c26d19dd0b6e16d883a886f00049234425a0fe3d6213dc48b04f50a76000829c883b00047744413889e3ada1fbc44f1c750b7e00082de85c3000417043e98bc21ac21cdc0011ba90e4e26e84990a4e10a4010852908fd0d0637f87e085a70074225426f87361442118c31d063e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e227808a8de3084c45f41e584d20792367c169165d199e3338703128d199e4a186ff1289196e602885d14c20bca31ac01d13dd185e2a985551c71125e012826b0c51112e2fe83fd88361dda1c4c01d10ed0e062b88d24868700dc10f408980620222152c6350895079e519896912b640fc4554131904224ac30b84c481d7173c1c440e981d21a640758207228a03ac1038131008e043c0f380cb07fa113c0148a3b04e50a1e3728cf084670d0c4c841b7836e376a0bfc16703f61bfc0bf40e98d9e04c4074878d21a60562074c0e9089e1e3415280eb9f3a04c2074c78d01d644640988273042608cc37880e921a108ce1398381050e1e34119827322320da4198865a87030efc119c78d058e04c411987a902b108ce3c691ef01d6446409882330de247dc074c0e911d108ce3c682c104e608cc143c3690596199a119c1310f1a0b048f7875d0aba04c4543827306d237e414383b9067208cc1c084970a7d1e362278131008e043c08b887303ce07dc065878c8ee700044b4413182621b3e13486288b771b7c3bc457798ae3a0c2178ea0874316ec2748f20871317344fb4343840622c20fcc995003a252c4ab88a92366253a098c34303f209cc3b981310afa46041fd91990712025a098c7730d2e0d8c1a183a103f2045c0878273003a112c7c2883b059604c43e3434383f203541d082730ee61a1c34b857707b6131c1a14577857e0334139801d0896381416584b107d90e860fc8117021e09cc1098577074201bc8cc83db12a20efc25e81c2874315dc0fc83a10d9e13fc2f482d28d9f1bb44278fbc874309cc1b48df924561b3c54283a08aef07e41c2c2bb144907e60fc82d704e60b1c88c894911b20d8c117834b0d0e1a5c4af8a6507f646641ed8385098e0ac42bb4a65954a0a7c53282a6954b2a94532c49f068523661398df90eff0ac44a64329987639c42188e74850b17c417041f984e608941a588d905ce0cc414280ed228a43440fc83b510ba22ac4ad83290efe1f744dcc51312d10a161398df905821ea414283b916ae1c144dc861891b344641398a6511b203b486883b50cb60e0416584fe91b32994139801d150a23644ca894d17fa2afc4c34a85800212ac55e8d290be22a1255fc587132529963d482c10ee626e413f83b9003a299407a865d03852996225891f0d5213fa3b9d1d506d10e763b982e0872f0e5c532839c8e4312ec39046498c3219241f64abd803a25aa1a1c34309f126864d085c9133d15d62ba83fe95772fe412988a485b70b6c4c34aa5889e157407149238d5a4262452c8a517612456491891495433a2c5e784051d392a4e2c3867695174b7477841f18d9a1b1c0f843898d0e1a5c27f838903652a166528e211ae60c2c67344c189823cca1a6c34d12b529fe07a891e89cb0c747fe42dba42223ca14fc2db09ca2532060c0c1180e101414f48b38e2e22cc18c888094d303dc1bf4a6592ba0e64473437f86fe43fa431d16910c61dae218876a872f0e5c1ce43a196fa0e8252ace6501d529362378904911f399408d4289949a0804447428785120a1c47483b8949b190c466492392464702519c00112d921ae06f81c910d528b680592e6944308ac80c49cf9676273c5c344e59dc2139246ccdf905c9190e10288d889bf00044b142cf89be21c20fecf8f0c860b3a0efc1df03f9201e00b85f9100d21a612a826116690276000809c8537092414d4861a03e08c21e2c68f10c104ae09583c4875b03541d648678a6a21a23b4c21710cd11b60f9846c8d87084c361410d821a2b7238ec6ef0e390c16227876883cf079c18242978e0a0a5a509c23116320bf24aac2311d7a0bf20ffc1ff0a310e5e1d1839711e10b568a581f305a923a60a98151005121be8d8896a8f8f247c95f883a870b0e141f64577915225544a588e90f8d07fe10181fe873b26141ce894c895700044a643158456412a188d037046a1bbc255423184620c4418a886f18d10c5618a831318e908c62bb82311a7a0c8463346658dca19924f4ca1313d10c4618b831106323312509ca13192a0c4c6e84a13862a0c6c64449e99b72371c1908c86939f0c8c5aa401f803e0ee24dcc2cb04e524ae4108e04900708b44954545845a3b021c6c38d25ae355c2a28d5283ab200c0ea499d9bca49e45c34085806202121fdcf85133903d693b80f501f20fea4cec38716ca14948cd4983821e410a4a0cbb901fe310a495c2cb1d81248e130825516b90b7649482dd1119247e7c280571c090a9688c82a5129124566878dd904b62dea0dcc1b9105d228e06780d7005121ce8ee8129a44a04a4095809687ef0ce41b443a185ca261a16ec2dd13ad0e1e7c28b6507ee49bc16641eb83de07ac0ea42a582a2054c152433586660cd41c381f103ed03de07b887325c503de1d092e281e703cc07b48279bea209a0dcc1c5037207da30dc011213511761008b82870f07dc1c384ea869338241a4438da5ae154c2a48e888717463c4f3410588ba48841c6838b0c36469a061c0c302090fce67c83f31ac1199637586ef0cc9228609a82f6910709bc2804881977a2d4473b84071d110e162de838514c20bea276cf4309d921c625c83ec8cc700043314863989e10b461f48618952426242cc40517bd212e60a84051641038e07186d4908700044af412d825a1fba1fcc3f907f6) (ReplayFast.packedGroup 6 0x87c3aa87e9003a3a9c19a8323113e0ac419684910b92374c74f467d9bd2000408a8bc115723592332c1cf025243b2330c1c90e4214b2056c0dd10d602b439046438646152c3028489228232822e3c547242d14f629e85c680b718a402d42898c860a22308c20712a1090e3d082428bf30d646bc45c78a6219822c8c2150c210f1e18d83c68ad70a8c4c340a981aa02a22b2c18f223115261018eea8a1b0b1c14f445da3aa0dba1c0c0e906c90d564c29231132d093e25e80f4845319942fc405da152137429b882d08fe413409b405380ba3344673854d00a610cc2168be719be3c9405990cf09622d3c0dd8cd900aa08a42028ce5101611542d580fb04764ae438f422999ce01746688053029e32520ddc43d0549053e01985f10f6e171c1304089887a437a02ece0f00ba447c5a7405d992a01748b38be680bb3394673814f01123362029c05d169e339c64a805317ce06ec672814f045233620ddcce700a62f9c70786d680a731d4127805d169e339c00e842d19be014c204840519ca33642b88381215a46040348fd7215e06ec15f4053992a0004673805d169e094c2168cdf016612c479289cb00a633942ff83ed0906041a029cc95000201745a785eb0d36014c2408cd880bb447c668801d07aa017466c806506aa45fc5f343558866339a02ecc7519a2017467285eb192a095601f85490002095453b8fe5242d09862a3826104fa3b4490b40878476009202ec49700ba09ac04d405d992a4284668808719b231f4286856b00ba000411d8c7522160f3a043cce7259e10b466f405398fa213c0298be7010e093e8b38cd080a731f4427805319ce08a636b80899a4e10c466f4053849e1594029803114ee1d3c76282290eae1c8c387807319b2022420388a70d360fd48d2835508b9021e127856500a600c453b874f1d8a08a43a887130eae1c8c2a4840914ae021c2c8867d0dfe1f3a46dc2ff0089213e0008c949057177403c47aba2fe42c402f80610a59019e857806700d614b22fcc5f909a1198633087aa8f17168426947358952450a31fc6130e4118c63478644896b19c449a4477a2fe018c45f4469942e36ca225c49109a502265a7808919b10fe6024918c879b272c5ac8d33079a34f21a8c0e906dd0cd60748276842f186419a41cd842e02ec0e642b18562238446d42b1827e4792053c5bd2302142c7a18649014d0a163028c38847b025451b42278916286a107c00104a63c320a5c55721e5025630281250e6a1fa46e9814b0c621be40bd84b480df25142d540459b6e01146bf8d2d000208f4710854f012a1d3c1cd81d900de383204ac0951c3234b4710854f008a35fc11e80010eca3b143dc81a51c26349c856843d1c1a367c01f85b3216e083c611800700163cb41a884d507f2147c2598469096e387204acd2d1c4201146bf823d0562308c2168e0d1f5a012470f844b0e9e1d4c7628771044e29f4142804f012a2e42225ce21085a3834696854f008a35fc11e800103b201be3ae8ca6808b01bc70f8db7008a17c471040459c4218fc696806f1c3e36dc00084771c261a6c5c8804500c6025422544778c7e349c23b8e188c7f34b46db806f1c3e09542a480011c1a0f3c3a88713085a485c70c84811c25112e710844b1722018c0068eef184511de21891671845112e696806f1c3e36dc0008a790ea61dc412a82851c4101be037844a856310c4710406f90560ac46db847700de384c02a8e211a5a094c000854f1e1a03ec7d68e0d139610b42418e1903a6305c88388e3171e14dc854406f80de11dc6968db704a60ac42b9800116ca0ffc31f82690f1518fe485863f23320aec168478b9bfe0fec2f4884f05763bc4405900685630ac44038b9108ef11dc709806f1f5a0e047108e0d085a386223bc4050f150d860bd8360856311dc158898690572e44403c26b004911de23b8e208f173eb4706469b8a92096c53c840714c502262a4825b080e0154044450d892e026a23bc00d2546308a225ce21001a308a211c4dd00ad0e7e1338024868f1c1c7cb42379062414423b415582aa296c11b42c38aae1a3c250850d256d0a0e4da8021105503c653283b301e20a0c6148eff05890a0e06a844b08a903c622683b3068e3d4c38280f1073d09d64c28fbf131d043606a845481e30d1c7a983530c761c141d9844f01e20b0c3638283100d03c631b863b082603c42278e8709e61134211869b0a7e08bc08682748d371a9c7e7434789ea134c22687050cbe1a6c363844d0e0a197c34d86370c7613cc22783ed0bca2394545878b068d15be463856f131529961d982c709ea3f62530cefb0f611666702858f08a1038e22787050b32167c0714947892e47da317cfa922ed009e3728026889b02a406a844d08a9143636686c70e9a18ba226c01d089a0ecc16384f50bba1c1c1d9850d07fa3df2378cd35085a34ea286c1c9037a033c2ee844f096203e40fb84471f12143233ec05304820222225c5df0e0e0ecc227867d0c023c7427a844b1ef919f61d9844f0f6213d44a389451e22165404987670cfa1bc24a3c59b09a525167c5876692873c44934467b8a9e19ea482c5591f151a2e1ee83df0a4a1a2a474c5591fbd236639081f6917f09c40124347868e4142439c23b004a0aaa3e3c87b129e0204482478d92d2031c47d4777831e009219ac3351141)) (q (ReplayFast.packedGroup 6 0x2be25084cb054a110c0dd84a1096e12fc25e8121015e43bc34791c3133249a422a412183e2065208fc17b078d0436268885f06d5032607f80c882070e2443c41018922017204ac09508c903f626e923d050503963ee8f8681c330a4452817b0c1502b60e9817681570e4c24c8ec90022004c4e940858a9e1f0c3dc8759100a0e0c111404f81ca10b42188009187e127c85e90c300b20a94294801318aa075c7b4400984f6153c072842d22ce0024009802b008e01046668085015a3a2402782230eaa1fa405580d301a20cd448a88e7113a05040e4890c81570024015827b0a9e039421691670026011c6668085009e088c3a987f7015a3a242d880ab1caa106494c40ab81ca459c21681d3250e36940558009005609ec2a78013008e3334042804f04461d4c3fb87550fd21d3c3cc80ad1d12043424181c8815b0394216827b22ce0024009802b008e33340428041176a02b40698dd9000222a42508100815b459c13d80e5085a02b414982b5220a3952056c0e5085a09ec8b38009002600ac0238ccd010a01045da854f04461d3c3ab87530eca1dd43cc87370fee02b4705812301c212840808147034603f46d280ab021903f62a782231c1612843a78775250e03f40818e548203188c0bd8e350d2205344ca862f134d03f672a8e0b06ea37645da8145020203f408f8e81024e22c43118ae902f61d0c71a881b0d2219dc4ca411f922a2ed4458817b056238d413987c90b324442081c915122e432c1398e810596126c5c590f502060b3a070ce0b06e20bb47a7860d1b4a3a0424d8b8b257e074c94340ad801200ac13d854f01ca10b48b38013008e333404282230eaa1e0c0208bb50c2a480419280ad1c6a095c1b040ada2ce03942168009005609ec0098047199a02140208bb51cc236141208273123102162a78323063a0c2c18b8e891caa382c71a86150cda480489c837b0666369404b82a101090026072842d22ce09ec2a780ad1d12013c004909d199a00ec18e830b062e39547058e35087618546d28085022e043c275835b1141021630a81d3220e19b4730837104860f4a004c0e5085a459c027844b0011013e0008dd8801303942169167015a3a24004804f199a12bc0948156809f002413d854f01ca10b48b38bb50062088c3a987f70eae1c8c3a78799015a3a2425083a709f2040c22786c7010a12845da8149009d021606d809f0219013e5da80fb022e2454042804f00aa097c73984c30995002613d854f01ca10b48b38bb50062088c05681cf199a37647448bb500621d5c39b80e10346094c3ab87231d122ba4573814d1dce14e4004811f0242123404287c5020203f438c414d890605260bd91431c6903860d1814d02920494091817b1d02382c71a832d127102b6072842d22ce09ec3328ccd0646112c5da80ad0346074c72a82b51e0e1aec3aa8789075502b6072842d04f6459c332844b199a0c8c31180ad01c2037c0588335122a2932056c0e5085a09ec8b38665199a112c05683230c460a4c3e987550fd206f419a8915123a072613d832301ca10b42a781c8837b039421691670cca333413d82930fa61d543f4844b015a0c8c2a781bd0393124474086432202374a0dec7d30e9e036c04f87530fee1e642a7810d8b62140427c86b909aa174420783c8815b188c2a785b109063e44056850109f21ae426a84e1021a0a4c3e9874f0ea61e643fb85d10bd606f422880db0872027c1e441bd812e12ec265410d81c2037c0588335122a11bc44e814111cd02b67c88bb50c4616c40de81c903a6113c72a82b51e0e1d4c3fb92990bd60434056810f066a032c04b8dd9026e016c0358028815b3e442419121015a369430f82891c15112e08a87aa887702c40e982bb01c10fd618b825721250e0e2e78dd284f70394216827b1aa50cb627a84f324410a2619081230c0e14ea13dc0e5086210b48b38ec7217903960728c4f0ed6290c74f8499054a132c0ebc4b71c09040e366850081cb0cb407281031d4e12841d386c7054a20ac22a4103a2ce39ec19680e501be0a4c9518cdb03ae398c0818d6483af0cb407292a319b63594152845520e617740e1871f09fa124426a86431d3d05de36983a68207071c3aa87e9063a122c35d8ef30bea3a7c335844a81cb459c73d81d31cc607240d1832d2546336c01e81031d4e12843d58bc102ee0f5c24383831d3e184c0eb8d65056a071c3a787570e1e1cdc07284cd1ed21a4408e8e4102f6051a072c7ab178203940e984b3096e3a3c02a83f507e23c3c2b3843b1b121ed416487d5057e0a244dc41d7863a35920bbc7ab17821284463867d09a5040e8b38e7b03a6398c0d1832d2546336c01e854d017a2c04581848b06421aec426827b1d3e385c24881390c3e11fc23e866109e612dc072889711ae282474782010a26040c20287d502ee075c0908718865b459c73d92a319b600f42a68115022e043c5e08de900020e0c19681a301aa032c0e980d10a5a113c73181710e423a9c19086bb109a09ec74f8e170922187c3304721894222bc266867d82f61a4472043838906122c2438ea71d3e184c31f8382865b04545e091671cf619f420282a51d1e110c36b832c8e3f1b5c28084f909a6041c38281c31ecd1b5e25083a70d9a1b1c08383ec865b459c73d854d254604546f4800119b62f046b28253007a) (ReplayFast.packedGroup 6 0x2bc49788a28825f00e400584830eba141c0978489152a3cd40bc90c3223e2c2c218874f06d62bfc3878d2706874254579412f80b229ca095c43114dd00e601c8aeb0256120c54e800b0a1242f43ae8f352186447c02c852914f62c440098a31161a3da495384b70e9e4bc457c412b80722bac283850302562be424f8a0500b212dc586412b82562c4401c8aeb0a06127c88f89fb080e28c2095c0391c1e2baa01cc03915f210bc0dd8b048073002c1c98b1100721014518826d159604ac5868485254a1f0c3ac8ab300020d0c54e412b87262c4401c84051462125c00584910722122c53d812f2046010c09581c50b090e462828503085e281c26e8b04807300e4005842f1e462c1458685050a060e421c9c039001614142818403085e3c8c5828b0d072313744ff438b81562bc21c4ca9101562a521c1c4e111b10dde574840714450dd628385031e464aa44fe43718a0a140c4be436b80f628aa1b0c493149d0d0e2a982510685096677e90aa84af095c50a82631531095e12c8257145d0d6e20190aa80172c5c54f800b15690a86284850700aa10141f8400b80162bb42168b090542153c19981bb15f50d660008253043d002e15080310a9e0d8452c8fad1626096c005874f06b2087a005cfad1626142428285070e1e1e643dc827d15f6349c5848fd90b620f24241800b08c60d6a1b0c36b16263cd4765848300a60d8415090fb15690dae15b82a10a1229e43a7870f04fa10c457d8d2716110a8651a82a114b2447c2198aec85430a848b38aec86c31d3c3dc929f06b7126458742a180820454150842d161202cc299876102022b5c0298b0f038e121c3a787b9253d0a8614982a122422ab21acc00115690cce000803f0a12141c1298055080a087c63d83f0865b17c412a432b889226b44ab431586e6003217acd31086634ea126c4ef04990bce24b914485a745846ab4249977e2f1c2188b2c848b0bcc37082f482bf0cac37c815e830701fc10087d90fb61cf4397818303c20b3210cc8d52586240a0f8c61121a10756103818f022a07520edc691070106164448ad882ff05c4265414994762b12093c8230086011c08d4113803a125c07485aa8153113c0a480a911ea0564780801d13c6279437f856f118e274408985870c46248c0bf8185196626c4039845c8227091446381fb0432258c00e89e313ca1bfc2b789d10b0e194c0bf89df1362076c089892d06de00940f8411381da049c5108315046e044c074424593ca262c32289e70c4e014a054c1490432258c4f2856f01da00744f1898b23ee009424b89d1049202a42c3864513ce189c725421993ca15bc00e89e3118e00044f08203050627420a4c98b048a258c10c88f502b23c041d18149077e0ed400e89e313c21c0c35588c705a62c7c89689b085a700744f185d3086d08664f0824512c6262c00e89e30e06000446389d122ea1f643b182d3125a162c041835904320992169c01d13c627444638703040e0004076832d066601cc16990d10bd2406483080d1045e08b42e68e1507fe3f646c94333a1c645b44ef91a113610cb6463834f13624684265424581da00744f1898b118e278438189d122ea1f5c3f5824511ea47dc103872b00e61ddc4e180a903ee279c1c581610d4246b47a8831b02f90916463801d13c61c0c8ba87d90e7a44b44d8832d125a08ac1b18244865b020c1ac893e80e30e64038430d8002172c92243098b8646e2183c30b1e990bae175830700a60c2c0224307861a325a176c18906ed0b4617f83171946326c2018c9c859f0c6402942cd84023f82158c26b0d120be43f785df09590a6e5c2817b19250a56183830900a50a260008d17056a37ca141c5ed0b0e16ea13dc0ed128d090e00880210485093648f82a48493113c07691f70122063c1b4889124863822122cedf0489091e51082a4824f0ebc076844f024d0916076844f201a08ac12682810d2a192c14a42438a8a1092120cf850549083e2638a8a83e3020c59f41d78b0e18ba0e4d073037b1c1c3c08600834b3c5c35f41978d5606ca0bbcf5b1695053611d8025048d051e0f7844109d904a60948cb9028e383c66041479986051c661814d197a05dc2188bda82ef04a48b38cb8829b05345a08c69025232e40a48cc31a4e32ec34d8293056e0fe45ed414d8252447c65c41478be23222094cc69191205dc6608129028e2d0466185f104aa32ec2be8089029905de0a38b41100e04a663b8cc3191205dc6608129197631a41cd842d0e9e32f43b28ec5053642b463f4129998617c4124812882ef051c5a0826d191231dc0a38b4119520914634839b0e9e3b140bb41958b3e3d4a0bbcc772032069489e8cba828f051c63441578e8e1f420a3c157198632240008253079e1d3c3878147085a32f4644900b000206ec1528cbb0872101402a83f1121612cc83e84d0828f0524661829319121c9c15f8253028e32ec20289cb085a120c65e8ecf08aa12c44154157829211520a6c42d19790526644814d16820524634414d804a0244661811517b610cc8618cb8829303ec0188cc30a9e051c65d80550f6e083c66084051c1e32e20a3ccc3028e32e46938cbd0862459c5ed4147998610b40dd8cbc8243131c0904145887e0a92094d1a30b8d049e13f82d1059a08b43768e1b032e0e42090c4b7037602bc30785b70ac1))) (q (q (ReplayFast.packedGroup 6 0x2b44097844b020a288c3d1879f005e1d6438a85170a362a240b8c171044505e62a78aea82e3002c01b80ad15a20ad4575412f863a2a22082c0370016141c2258a23212a43c45744077806e002c1f28a66800b0014243848300ee041409582a10e1e158c3f6840514f6069c52f412ba54600da082c0372546002c8758a7480ef01e401b92a314210016002878f0f2e1c3c3dc8759253e0412002c00b0a0a141c03b929f08c61184002851b0c060f64201840500f228441e28a2e80ef1f0c3dd87590f3601dc082c35b06d6002c082812b0d1e42cc52e84a909a504ae01b8a75154e045487b410586d60a8450c8a11020a28bc2018038820b002c25485570d1e3e2c39a85ad1462285411d8a1f143a00fc17f924a80ef1eec3cd836b05421f0c3ac800b00ee01e45178a190aae1a3c7c58bef146208ec50f854d1902285203cc44b006f0a9401b800b020a10fc36b4037854a04ac27884f3006d01d62018b10806f01d403c83d5006e002c281842f08662c1453d843d09ba2be495e89fb080618c4588412b80f2002c282850313fe0f5c960407580ea041601b8079085e10cc58240c9a21e109a03ac00b054a12bc3df843f00f2140c163807505ae0f5c4bc4079801635ec03c402d800200b4064407980f22baa067c5570bfe106c37485a880f30a9401b812f001610fc25090ef13321b1c33c4039a156008c5174037801600e451c803707c6291a03ac00b0a0a140c4ff923309c6266201bc00b14a610b45258039147212a4281803707ae275201cc0390942002a01cc00b007235ec52340398072121c527800b0c26294c2168a4b00ea137423c802109ee12e436689b480730034523803914a501de201825919d100e62168a4b006f002c2828503054a281c27190ef087e266200cc0af001500366bd800b8a121414005800d003200e401b8a3900ee3cd47ff8a3d14a2283c953874f0e1e1ee413e8a4907be0f74007852507fe328425b8a4e80ef003401c801906c2003401c80371472002c529850500ed00e68b38018806f1d7400c40238a12141c94e4019801600e457580370032074c56886bb089e4a8c53385090a0a141c2818aaf0002008c06780d700f2280c5068a0b09e205c4504852d091203cc23a8ae280f3141428184f313d5008e282850312fa13cc4bf4019807200dc9518a6700162bac2a585050032003c0208a231512008c28086b900f21d3c3a987b90fee3284571805d15be16c455780010ba217c45749091010b381415240798072002c2918253155d008e01c80372546299c0058a8915d61414248864315c5006601c80372546299c575800b0a0a00642488ae319421f0c3de87b90eb21ebc4028ef315a210ec55485b515be3edc14987d31511006627c85010d521ae401c803700162bac2a585090a0a01e456f85b1010a027c00c80230792097c3cc87f5020a037c14984190ba104162838503022e20540668aaf097600044bd408589f200e401b92a314ce002c28180db022e043c4f0848915c6138446c8473099501e601b8f250e3d00e601b92a3006e01e42258105037600e4508840514d500e60058505091600e40428405146228ac3218a14810b06ec005850515f202143218a8c820b00dc225807900161414082842d145229bc202848b15e204ac57f8643152104ae2838503092212dc5024105889601e4152800b0a0a29ec518840508122be45888445088615c48c0852d0e3e2acc2488001161a32843e187590fa62a7203cc44b0016141c28180791e46041404281bb13fa0dd425b842d1619041600580791e460414095810114e504ae2458227007204ac3c74105801601e479181050916089c404878f092204ae38782a11455041653d842d14dd02160058a6b15e62be42458039085a2bc203cc033007a284201bc00d148e00dc51c800d14a6002c245842d1496141401c8a4f00ef190c51e40398a0a140c24884dd140d00de0068a53147a00dc5278039085a292a01cc49d09ba2a6c01c4037807e0034529800b090a4a94042831f006d00e60068a45093a141428184dd0846066451f810514820dcc4e64037a33e2912006c0390866003401b80770072002c22b85090eba02ac24c838914de3cd41ee8fff07be05e458185291452004c3a78f690e1e09f425b838a801b00dc03b800d0072002c03c8aff254a1f0c3ac875d14de05e45484079806e01dc00680390016349c03c849f0a0e3cd47ff805916160d0c51540798f461e7c3ac8715254a0e240bc875d14e500de0058a890072003403b8adf006e2b8c15b80bd09ba108c1608370806f00dc28292a50c860214533831f233e2b4203bc43100710036241800b007204ac03c82a507220034571848914ce00e4152800d0a0604bc0dd843f0c5a132c91981070e3e13140e2816d089e01dc05d8eff0c1212c450089ab09fe202c459407783a22b4415c9051017a140c5548077058a25fa03bc5050a061c142798f6105f60c544e6400d8a0a140c09784dd0332108c22084f709f2003481c8aa900ee27340e5837315a10e46219803886d7142428391a880f300e435c8483054a13dc1b5843f09c6140c03c84550b9218d21b5c12b007204be218843315bd04ae241800b007204bc22b875d217a3cd405590c3223e14a40098f69096e0e441b5812a872310c41c4436b8a1205e4218874f1606) (ReplayFast.packedGroup 6 0x139c0fb41718f16128c63984911ada04942508d73054a120c4908a3709aa12cc53f414da3021114003908e829300c492640958c0a049404a412b96862ecc0958bb8825f00fc191823c81af035c026412b824a18148ca8464820f09ac02d4105862e0b3a079cd5f1aaa10145b340e38d1e15b496a86ad0585037631d86371d0e2c7a06dc91911ba0e6449340b78da60b1a058c33d0af608e400d82fa8117318c64982b50251000e00187e6807325b4141895e8047402c01186c70d9a13d41fe87b1007101de13b82730d1a0fda024c0490532343a024c03f0076322a020cc8b191e10b4649402380461154024804105c647aa03ac76905dd0126011845500820124839826900b7406415240498092177c0e1404980ea01240f5805b00ee010203ac075007101de516836880eb1c1c020844f00ea3c74388407583a6298202dc6990e0a008c48884548093010401191eb0092074403a404983a2038a020c04903a201041b78023089e024c4a18454808301240e780410046016c16b8efb004e01dc1f686a50d56254c4124077868e10ac4a6405b83a20126020807700b6000402483b103a613d46028f5f1e6a1db203bc0490da201da03cc2c90d8501de045807700b6008c000858f1232114403c90188117022c02d814d01620b2c60240b180ee0534058833910e502c60e180488117074c024407985ca0cc4497407780ee1bb402d80490082072c0e981bf0292053448c800105ca30142dc865a80ef180403b86a700b601e41b2835314d901e602080490762008c6d8903080ef01241d8805b000226341f681cb037e01dc2bd8a3b047101de0a682e51231016e020802300ee0d1c8058f9700920ec41ca844f12d221f44ae805b05ce263427989671e361e1c3ee807912861bd203cc51512d9016e020890900ee008c7cb8347129a402c02483b11f4601e4045805b24fe08340f985270cbe02da045c0410092008c03b8f97201625341a389091f4601e42278235011644d41b782ea8117250c4624079869a0bac045836680ef01dc172807700920ec4020883100f2120c648892f048a0cc44848f35029901e602084f512c501de020894c8093012416b84f50082008c03b8f9714c20c14269404989e63bec27a8041004641845af804900f21b541a3807680f31a9435582f90efd012606e804916be009c77d829d00f21c140cb809280f30a7403c815714c101e60008155132a24644c9898b0b1232443f082890b4a11fa03bc155129901d6530845480830ecc2268a6100731154011c02309ea034422780cb021e05fc2964023840e451401181d1089e13d4012811103a900de000883e804713d41039145004a0244047855f0033402c08381c2801b167c341850a8017000443e801d10ae05040fd800d069600043b985130fb21f5c4b5800b0e7a3c9c0d780bd030201cc88c81a3072a000414f84ab1c0625747b583310c5100361a5800110ae1dcc89f8b5280170d2c4b48703035a2d4a004cf43230214b427e40078a5a42ba002c5570e9a14fa001c00321e2002a001c003006e002c00c800520ee2b6a002c003003200dc00292a314d50016001801915ee00240028af3000600640058495000e00da004c07900060064513400780ba2bc42168af8800b121c950880c8007000c0058005092a18c434785570016125430982a50d8e1b34264844f00ed000e0038003001a00e2001c037000e01d408a8023001a002456f81050f461e743ac87af0005002601b80070046100c0044023800a001c011804100eb01d42018405145d01d600683768083002c24a9114807301d45754023806e02cc5eb8037022a460a002c007001a001401b8ae3080a008a003c037000e001454a800d15c62ac42aa83330047112c5154003806e002c28485050b620f2400180ad25462b445338a89063a05e40b84007801a001c01c8a2300461e743d78aeb0e1e1fb400584950c26141c2818aaf23fa2ba42ab863100822b7c2da8aa9054a1b1c366821513fa01de2f28870808300dc1d0800b092a003400380391446008c01b8f250e1e1fb45758aaf23fa2ba43098999213100e601b8041022a446c06d844f0a0a141c28189fd054a27fc25d847501e614b2003c00b092a00dc01c8041022a446c87480db0526001c2268630800f04ac01c80871532002c24a85090a0a141c1e7874f0e1e1e641f883ef000e14741e480b0807304ac03b800b092a184c01b86470d221a3c5648039145e1e8c392825718f229d4023908c825701dc00584950c2615fc2a3856306b61c3c3f6812b0c8e19ac348859304ae2a0c52b8a1e82570d6c38787ed006e045404384190b8d02c601b805d160501de005849501620d6c3d680768163002c2ab803716220174004407786b61e8c3ac812b153a02c403b8b04816300dc00585b5155602b495180b115aa29ec0e3831d052630348748a3082570d6c3d18759001600dc2168077152202b49518ad314de0ad40e340778016149c24a80371e4a3c84274899909a5001601b80050092042c0054005800a01dc0958a6680ef01dc00280370a12049494f87bb0f360dac551812f03322ba408a827d144506661b58aa3020a04be00585570d1e42cc5f78a2315d62b040bd8a890a9e0fd2082c36b154600dc2848ae904fa288c816847680ef001401b800b090604ac03b8125015a)) (q (ReplayFast.packedGroup 6 0x152003c853054a001c2fe859b10ce113c4058f43123d01b62cd8595089e202c2638f4314fd001e951800680d31c2434c8600800f001c26383db0ecd001e00e80070036441c8cb8709003602541f6844f00263cac43380230c0246042cd90911e8604ec3248386800f001c384844f232e02541f68069001216542cd8f650d32423c8c087670262029c1c340698e12001c8cb8600800f00740368069000d0256375865d0ae9022e0e882c680ab0fb47a189b480931bc469840338046037a004ce0f020e08ec00e85eb0f16128c25084c1006601240048c8b1686022c018821f0ea61dc402a80f317b901560048e0f0f16128c02480330942014c6678491199618142418107168600c411d84c1003a022c10f87550fd2207c65c81790549002611d81071c1e1e2c2418491094200cc024801d00120a4c000809d220a376c6ee8b7b012a3c1c6e44009806600ec2f5823b1c1e1e2c24184910942012415285fd098216742cb844f01323a2c742812500aa1f9473f80090b62111c33d81470d7213f40d181d3191a0c7472c40558092383c3c5849109420264742812507963a2c11d8483006617ac2d08107094600ec260821f012a1d3c3dc812b0ea61dc4152820b0bfa17fc2ce8597089e06ec2208e7700aa1c3404f84b107da028408f84d5083e053423340a18bd6250417040998476383c3c584830922128401980490bd6168408384a30076130410f80950e9e1ee409587530ee21d5c39b80a1013230f4079c0ff05c102662f5823b0b42383c3c58483092212840198049054a00ec260821f0eae1cdc3a787b9014203cc2208e830bfa17fc2ce844f013103ce70780490f16124474184a1006608ec260821f0ea61fdc2f582a50bfa16742cb844f1cf216c4218867b253230f435c8e530012074c22381ef01b102563ab87370e9e1ee401d8ddd0142375a024c033047600743c584a30092022c24189cb020e02540dd86b301e610cc42c8b1a81e7041c3c584a3009208ec0198483003a022c4e5809503761acc1528441007e17f42ff859d0b42113c2f58099816612c41f68181023d02563c58483047600cc00e8e0f094601240458107012a0024305408b8526000404c9105011502564e58095085a1aca04acb47080a334a024c0330f16128424884a30906383c083823b003a15fc02480011396025407987e500122a842168e93080a2f12079c1070f16120c24884a1006600fc11d857f003a383c25180490002272c15283cf012a03cc3a787b90bfa17fc2ce85a10b2e113c2f581bb08822a8421987f1016612c41f6811f09aa107c7c0814d8c0614fa08fc0b3047610a42d7867b0d7213f42e2852c81e72f247568405085a3a5c21e8ea2812b00cc11d857f003a041c707878b0906128c24884a1009200041e787570e6e1d3c3dc82a5007e17f42ff859d0142025421e80090aee10b42198c4c80130a9422285970bfa17fc2ce801d089e00240a64095807e0f3c3a787b90eae1cdc05089cb012a03cc2028bbf085a2f1a079ce95085a3a3204ac03f079e1d3c3dc87570e6e02843a987f71396113c2f58095080a3a542198c45016612c41f681811e4216bc33d92990d722cf472d4095807e0f3c3a787b90eae1cdc05087530fee113c2f58bc708662cb405984b107da08a42d783e90cf64a6435c8b3d1751012601f84c100921d3c3ab87550f721cdc3ca83d9054a025421e899d0142377c2028b8081430c8c3028f8117da440c7764095807e0f64050832301e610b46c98b851bde0f9c04a40f396fe379c2028094814337dc2168dec809300fc1e782210a460a4c0aa91050bb100ce707878b0942130424884a30906041c01980491a1e34646318d1b1a2a0494050842d1a2502865aa8d0f03760a9419f8d1108720f6408f878f1a161c3c1348958806717f42ff8e0f0f16128426084a30906041c2ce85a10b2e05c40dd82a5087202840798c6d166a0154019817e81e7165c2d0859d020e383c3c585ff0bfa05c405082a5087206ec25084c10922120c11d803d032e03cc6ad8b6300aa05fe20283d90f1e1c3c8ca83f081e70004079817e832f00f41698b691ac20f643c787970e1e1c941f98c7917de34f20bfd195146d03ce01e82a50376130400e844f0bd61ef438a87b90fee1e4c40283d905a603cc779843302fe35045fb91050576074c0598d03096216cc1f685d10d7213f40c0c41f045105fe00e8405163a2d6c0bcd10505763e12050c1bb0002128426084910946120c11d801d16ba31ac6a88d571a9a00bc092805502f22fd407f80a102fe1f0a050cbf50c0a0f2c6aa892108ca135402b82c11a0221fc41985b301420fac3a4417f8bd60e720bcc2a509a202cc258873f1f0905c600085fd0bfe383c3c584a10982124425184830b3a16842cb801d089e17ac5fc817118d635446ab8d551a9e181409285b109a212cc23287bd0fee174494c86b91a7e441415d81d30e3a23220b8c2a51c1e2fe42fe85ff0f16128426084910946120c083859d0b2e00740b8842d16c2358c6b48c6f02f238140a6c14d054905e601782a5089e12cc51b87150f260f642028d59088a002625e83ed037a00220b8c2a51c1e2fe43c584a10982128c24181070b2e31cc01e81710e2a1e4c1ec80f32302111429682a5088a165c8c085fd0bfe168400e844f09a212f410483ed037a) (ReplayFast.packedGroup 6 0x1df42cd8e0f002215cc10980d700aa036204ac161044a052c04a822b132a260432a832f0ef6203c004857f132619542a840958b3e00244038147007601ac0f981e90ae6084c11584130cb22a3c23686e30dda090c8c08455023602544c1402f96ee36cc6858dc7005e2daa01dc8070ae601ac08f800904720cec1928005003a05940a58ed516ee00dc6d981231a1600ec0368dc700b22214862411f900e15cc8c08ed502ca01ac0368171047200142d588e9095a05cc0b5833b0cd61f8c6858dc71b3636ec08f8db282e305c43d38573100e05c407085592302052c76a82250afe26540ba80011b8a366c2e6899e82eb22a44ab881d129505c611d857300da3b540b28037029619ac255806b1a16371c01d819304421d3c3aa87750fd20a146e084bb026605d4192833b08d105962b9806b02ca08e40b984a3099505960f481f304d6058c951811a82c7002422a415d84d615cc16080e110061564026414b82960cec2b981e903e604d417b861d0a5203840a6d00b1015052e2b9806d1daa0bac8cf82fc828f15cc036413b807a00ec8ad41138a5e149c07040558d261a0c02a40ff82261152051c69900120dba02cd29510e900b623587fc802b459c09d875d028e03fc6bd90c3093e447c00783dd00b214ac2928c571d5a35b46708eab178e46041ff92a7097a1d5c39480150bba349c222815d1d4239a405181a9005a37ba00ac49f223e430c00780150a560f7429283ff01f217a422a81f10e3d04ee09d8f34828f12dc249868a81ff447c6bd849f1fb20f741ef805924da3cd47588525001e0ffc25b814d02c6052c16b80ff186631545968c190d76349c12d85f10cf616c462640ffa4da3f6402c814b029a051c2188d27058e0b5c6f3824901fe001419a887a82c7127c29583dd0a4a0f7c00783ff097a4604222844302bb070c441414d98b2349c2188ea282972fec69384311ac5051e191831f197d04ee2ac857107c2038400784c7211d04c646f836e820b0c6446d40f582d62952070c5a90012168a067c5c1101503260008b76817f068411c40a19172172445d4037996a00dc65580a122ce2f62050c037195610c465780ab148632c201bccb5017e2cfc01b842d195e321c633800104a602844e540bf8866112c5ec40a1880a06ec656406d829600247dc4037806e120c029806d195610cc2168bd9195e02cc2588f25015e26642258cad167e113c0508cb3190e17c40a782610f6210e406440a181c6020600480ce80db429402940378906188c01b806d196202ac65784311fb22f62036c48300b100de2418cab24ba10cc2168bd900ba32ba01ac69f0db6116a002c001000a00744b5800112d2000448488572016080c3818f3d0fb21cf4036808112b640dc01a80050152215c3148a250592009401b80011086132c04181f11fe2239a01ac001121200d442b84c712ca1b3c42140818002242442b8829108501b6000917080d300044b54035800a00742d5836f000221cc4844005a01600dc7cb8035068e01b4034928d0102001406785730d5649fa040c06d010201a401a83470046000415290191f0a24ac410927d00ae3d7c126800f00363d9c1bd815d129a0d9c050408180da01a401a83470046402c02d8905004a037c1528081017e1aa4277868507d902fe7c280011672015c0708abb1139020601a802301be402c1a3903700b601b40f283ed0d5201a44828001054a247c21e8abb121101b601a83471f463e5a034c035068e3e5c01b900b0efa180201ac08109be3e5c01a900b0002009423d806d094a129c0348105129901b601a808109be210c26380f5004a3e5c384900b00020a9448f883b0d6a01b437a84ff0fe61c5a040c035000225bc484887d12d21bf410285190fb21cf4421808112b620a44554081800221f44848081040a1bf428c87d50f963e5c384803720161bd434e80bf0afe166c2ca8b97081a3d0c4ae83e712ce11640c684d9238e259205fd00b10a23e5a01ac001115600044b6803512de1894484835f12d218bc2c68842806b000401a88e712de22ac000887d12d23ca44a6403580022424000847b1086068c89a8a330b1a04ac37c8841107a21f445589691fb63fcc31790b902c605943138035017e1cca095c00112dd047e303803f07a1041608f81050db1047e5ac9015166903ce434817680eb0d2c03c8f5300ea00846b840999dd61bf40d240798e1200847d140758042214c154402180120aa400487670ae6113c03a868301e6177c707807500420d2c03a8683089e17843b38ef107b620ec1524075813201d400480251c1e1d9c2b9811f046a04ac14080d700f102661a58767004607a404c811f25a6177c32f859b0e1215cc22786f51e861924095c0070581047e0048352813300243b38573089e1a0c04c80f38bbe17ec944880b0bc240aa04cc34b03d2383c9698021801200941a5876701e60f6c341870922e217f400387df0dea026416b8021252103ce38480f30c320bc42ee9199046d03ce2cd87090ae6113c2ed8f030dea3d0c2de8387041d01d603a8009055101d6251834b00120d4c86d861b0cbe01d42ef80130fbe3bc426540c1906e0d4a053c41d074a3cfc829406188fa412c78a405f80be01840dc40a584a20c5c83c40a1925e198c175409f88560294497409d82b2081c0934099a2e2030448940959e4a)))) (q (q (q (ReplayFast.packedGroup 6 0x5c08588570cd600044a6896f0016257a085d1b70009005e002800910ae12ac095801712e503b61ca850c81cf125c004809a81b31d9c06c890f16462e7c12082bb05262e4c5ac8147172a00fc2a6801d0bd62e8418f86bb1e0a1d543a987e90fee10b494c8b990a422e742118b490c650366004800516ed033e77d8fc280ff1bf400b86b901b201fc80490651d86033c0738d670fb602f41a5914922e22584473872f12b60b3432f81e102fa04f42f4914b04560b54148862b0ab50366101801701da45c41a7895b10fa03646b580fb8ba61af2076c203002e036479e87db10fa1fe42e48d6b23fe1b742e989090d3e1af4311802b0702371206cc96b003a21f2067c18320c9005e000800b0ee619d44738203002e0d7431386f910fa41948358fd3243a1c043ea814303ba1b6c3e5896309e2259c34f843109b5005e00e800112d6002c1ae86270002075c4b4400b94661ae43b980cf0016005a067c6fd000a402c000900912b60d8c32f900e813b0004456809d00ea4a4c4ba800112e225dc93a8cf4813b0004473897512ee253c456867512e1005e000887c801b002c002900b0d2a08bc7de844f0056003413480e9236e225400b400d801600148058695045e113c04e800d000a402c35e8695044a08bc005809d00be007435684d309a20934000900b097a07e40e18954813b00ac076400b8016215c80580d90d2a0894421801d000225ac8d9896c8017215c005800520161a541178fbd089e027406782bd01d1033e04e800520163ef422780cf228a03ec13b40cf801600148058695045e3ef435e844f0002081c067828b051e0eec31c88611299033e04e900b1f7a113c07680052016033c815880a81f71a4c0678683036503b613b8004813b036400e80010ee601cc0b3925721ca3f6a005c0ed013a00ac05480d9000a402c34a822d01da113c00581f10995002e00080fb11ce0504005800121ca00da06cd00b000a1af4000895a81af172437d862701b2205c2f986db01ad036631386df0dba204433940d79e7e1afa04ccecf0b7e209a04ac09b206a018c138406b858e001202fc55701c10126251805e80773c04094402f82b200ba015c09500020124012801d00d608cc4c889930b9a391c6e28989022a288460e80c711d600ac01d406b812a026403580d88133125c02480950002046c6e282a5022a307408e8df30b0e046408880c700d647c44d1878d11fe491464980d70dba0c4c18d8099120101ae04a80010092046c0128091092e10546e282a5022a0474011806b076e042c6fb83191a31042e000810b1a3221748cf80af05a104760128a21099d046e00e80eb0046173406cd1f1003a23f446781b513dd035e3828095004a125c02484150122045416b83b50d5622fc602850f01ae0a340c240d78c76430c2ae4095809225a4455894d0406009424b8415011e0244039801d12d61c0c79e87d71e4e025401188e7027e01c40be895d02c2066c4484095840600744b5870312be01cc4b785c91ace239c0c7809501ae4814247896709e2258a06bc073062605f40b08890812b01cc7ed8ff302c204fc448818f11cd01ae0c78111022a21540ea4049854a0e7c80c402b8056081c07681268077008c00e88b100762adc42383530aca25241ca8023132e00745c688b1040615243eb87db0fd61fe44cb85c906aa3c7c1d686dd083a2532015c023132e00745c6884706a62adc119802b009215942788949131e0e5490240498056008c00e88b1007703544a6832b0002045414d402b956e00745c68023132e1bec458898102ce211c09e815102a63afc0e790d100e605f200dc14700260f842b9801b19fa49f411d802b00760004004806b1a6201248af83cd01f61152024c481009101ae2b9801b19fa49f411d802b0076000401b861700d638e44e58e3f090239142168e4c80d7000400d927d047607643aa87e90e9e1ee467e813b023a08942bf8323152e32340fd809501ae01ac4e58dfb027238cc3028bed050a11940af874b1379035e08e8323191a07ec5ca8b8902722e6c3028bed1f920a1437c8ee2812b2dac86290a3150101ae000811d06462a5c0ec87530ee201fc16f403b806e006c009857f125e342c6e38b770a46154c3a787550f721fa4035803b1b76366c202812f21223702035c55901c23b243358493050a370201dc92f02b500ae00d802b02c649f2015c57300da01ac01d802b040e449201dccfd01da434401d406b84f600ee241802e805703b409b8fad24b90046008814702ca052c76a802b002604cc4c58f0924b900ae035803b00223b540b282130056228c017cf01006d00ae035802f24fa00ec015816502b900be115816b02e60044015802f028e05940a58ed50afe15e42d287e3015226a445a8887123a269412e8994805f01ac2b98009200208e2015c011028e00ec1498165029601ac76a81f303d215cc335802f003a0024384859b013608e42ef817302d63e3c8c087391d82164401586030d8249744e88e3f2116457a017c14b0022262c008802f02e6132a017c1471daa059401b806b03e607a493e8cfd0b3e00bc72485ef08a900be03581332471004604a801100d615cc3d3823880233b5403581650076051c04a8573047205ac19d821303d207cc403888f09060a4c01b814b03da19ac0088d39005d004610986b70bbe) (ReplayFast.packedGroup 6 0x23ea03fc065006a0e942e7801d0406117c0268fb5209e02a436e830d09e227b2032c035074a173c00e88cd119e019436e8d9080cb23342e7899a806b257c455807f12d1002e07180a7006a19ac4af800b129a004c032876d0d224a8c5f58154801712ac095800b10ad0196009802900ca0a9421e80050e75029e000804d006a00a4053810f01a2032c296844f1c12076a053c035002600a4868876d127a1dba026c01d01d600041df829f1b9d00d61a58029003a0d44311803501d60d2c01483510c460134053801d132227bc4f883a501ae161c4ea40a780020074053810b13260414458410ba39a029e00e899511a227d41d28203014e1b74901404d93e627e400e88d313ee075c4ed4035803a25ac026803512de25b44b488ab020b116c36f899a806b28cc095877310ae080c01a404d803a44da021c0130052010c02640fd800217340c840b98bd23f0a026c0d3009901a614287c11241004e07e80291af6004c26980b90209004e07e86870d2e00a46bd80e9002a0a940778365093e004c26581e90bd201a2009d0c3217a127c0098529099641441c1847e81fb383c43982a5002a383c6bd80b70dce175c3ae802904ee42f424f80ab0a52132c1569051221a042c48c40b7893e134a048c8731251023e01382768057008c0ac40298056045401482c080a723ec09f89908053085405b8025011e0244088811901fa073405d8057005236bc09b816d09a2430c27180530056009408880b7092e157420940fd823a0854012808f0122045407e8565033a13f207ec08511220a9401280fd230104760888119004a00ac10a80b7011e024424b8281005204d409b811d223e157420984ef054a0a1c23886a51fda29fa08ec119022208540128091011e00ac1408029026a008c05b849707be157420984f9025e132a05bc0b71e92128401284970d22105433f80b7011e024408c801d1aea13dc0ce8891023a460409980250222046415284cb084222da099c5610dda195a05bc115016e00aa096c12d071e06ec614412d825a10cc71881bb137d04b66dd812d000a00240068454825b36ec3578b95025a002400e82f504a621da096ce371c6206ec878900b054a38e422a844123ee1c7c2518491006e093471984fd09aa190c69840e186324362062c133044502fe1a788ee816323ac44c835d11fd022e17a8bf080f7226c0a0814311d901b6021840080bb126c02e406780f62e6a013c57301c2006e00d8269004e166c1b74027a24e006e00d80270012019c15d86b080cf009c16082cb0036167c0e1824f049a134a013c0670b3601b4013801b0ab211342fe81c3049e093426489d10cd212e492e882f24f9019e00d85ab0d960532013c08b0456009c04580670582006c32f82cb0385019e033808b832a0d4a033c067021e006c294808b022e13ac06680d305760bbc32f83fb047d019e0b1801b0576009c0039030804f16ac03681f48037009c2cf822b1ea6009c1638269045608b4004845504264a8c00d8e64804f0afc293808b058e0b2439380270a5215cc226812d00ce045c06984eb05de02fc35480c480cf009c294857300ce441c11c82f9016201b422a412d825a028c22a412d858e0afc2268c530d320d42062c4ef052e134a058c34512260042045c08b075e3f9a045c6ab075e1b52010c021002101b63b3801d0046054c06f815301c615cc036814b089e00242fe81490116031405881570e8e47d2058c37b016103160048005004617f4383801d180a17ec19e8211025a0ac449780c50f8e2c82045c15301c60024002857300da383c01185fd0e0e007404580c518260a940ad80230daa0224608415b800a070c0ad843d004a212a058c0b10385054e0048153058e0b042fe8023054a070c0ad805709de1c7a0adc92b1c0a19a41ed41538ae601b441a8009004617f4383801d215e441c11c87ef01463bc412092871ece054653f82a4829717f4227877c829314c429b852915b23f8a03fc07f12dd041e00491b681fb08bc80c40b989a200548ae4089872e1aac14f40878002172c14d4069888e03f426240658d2203a2030c49f0a01014e32c8620809707847ed404990da0d5c0ef83a8808b17c4034403f9ae6447c04380491d1600fc04d8c5f1bee011474e84550bd6002412a8eae808b06ec2178ea8807f012462f8e8b008a125c7578025022204640488df7162a1d5c3a887950e2600fc2018e9d0fca022421e852f0a6a02e4025403f9d1600fc26083d909061f940dd84d314e23a72024ceef008b112c0438045223e3a2a022c04900a6018c6c780651d3a15540a48e4d19021d3c3ab8ec50f2a0f0c193804500c233a47578107004901860298483090e0184756414998be019474e826d1d5e37dc2ec84030d92272c33592b8828f007446788fd027e264a08dc02311cd042e175810b0632046a09dc6c709f504e67c289dc8183030415440ff852a0c3c0944033803a00ca071c0a3089e038c34c80fe81631b94058400f801e0c42052c001014900c60188358826700fc0a4411d892a0472097c5290a79049e00081e6824700744c1411f8bbe07f208ec1f30c7d046e181831b18c9042e029804506020baa082c0e906d9016602c8885123502062fe808081173f1c08285811a35011e1b7869910a5005e00b8043808e022c7ce40178946010c00681590046)) (q (ReplayFast.packedGroup 6 0x3dc1dc8029003a0d44154802f1b71004e37786eb0d0201dc1b7400d80520034869800d0006004c014801d1f3a007c280814509fa06ec3ff848309aa138c1f6870b0cd600e440583bd05b20abc4cc8697086622041c68717063602840bd8bb3024a01a201cc01f028a3e74001800b1f8615ac1dc80f70251007e00680030026007c0018500803f124427e801f1f9629a2017c731007500360058385001603540068003074d0036005810f01aa045c03680cd0006004c014801d001a00bc01c80411c56388c5c98e2709623c940dd83ed1c4a1c2c349814f1c510106094800b019a000c0098029003a01040bd85a7175e2eb418d842d174e12c479281bb07da2e94385869310b62682020c231116100e60948003005200744f48b791b9e36e40bd80a0805f002c06a800309fa002c06a800320da03da006c44f0016035406680d3000600a41c08e09012e003407b819f09f90036005810f01aa045c036812901a6113c06680290702382404b818723e202f4001801d028e00d492b85190fae3c9c3d987eb036224042e49231086a23c420883368007000c02084d28007000c348800b01e200e400682a9005e01062508002807724cc06d920e8073002c07880030c7a00bc00180390dde0034005802906a6476c369803b057e0b2c0604039800619fc00580f1000618f438283ed0d5204ea006c00321e200a413b4003801a134400680030052002c154834b0082023c825400d80720032020c00d00063d4c01cc4ef0033131c0a8400d8032008c006400380520a940018023007200bc1c083510cbe17a40e140398046000c006cefb0e3d000e27a82a5000602e40054003801a0074001803911e627044eb82db0546013201cc003001a004c0148041007201ec7268bcf1d160d4420486991d5d010600191f1001a00a400e866b23760d4428c84a30fb21f5401b88130f0a051c549858706420c3c3bc86db00e204fc17688c08073000c8f882a5001a004c014807b00fe01942898147027e1f643ea87a50f96014c20880390082162c07488dc80ff47c400e88cf1132230427787031e7a0e640c488cb0fae1a8c79387cd086206c203dd1f1003a01ec4678899118213bc3818f3d0732062446587d51f1a1a8c7d8407ba3e2144c3ea878500ca0c8409f830f00e323c478d84ef11f101968f885130fae3c9c74d816900ca01c447f84c711ed01964e484c71389014e47884ef1f7e23e201cc0ef082210b4205900b1fe9000e8f88483001a1ae4009801d130e22c44248845130a264c1e087031e7a1f643ea87dd0f4a1f2c02984ef131e09d48e886a3082e130401c80650b0617540018c2b085a15a42054039801a47c400e89931e7a1f543e58987116213bc13a8411002600a4020803901d210b448c8083177101962fa86051de900e600682a523e200744c98f3d0faa1f2c4c388b109de09d42088013005239345e78aa101d2020c22180db0071014e3ec88131526161c3c883410c9e19442a58308809b1c0c04640419c9a38e42168e44807705bc07a4039805203a409883510e0a0e0436582a501de007432b865f0016004c227837f022e034c06682170eb60d2201ac053119900ae0968716801b00342778023001600ac1d780ce8057241c4c888cd138e23ec4f5818920521d043c287cb06f23f4413c8138801b008c0068159006a00a4015835101d224c434c80f2806b008c0ac801313c2008c00684f912760102015c159006e003603d82188017002c466807f00a600744f78969001a1734649800b12d200744f785cd00fe1e340068af51839002e0058039005600e401a801d119e1c0c0058023027a22c445588990746062c9064039806a22ac00e88cf0b9a22c40068013005200e403f91f101fa06dc15140399156007446785cd001a324a01ac035129a00744c98203001a004c01485cd1bb62e1407e8409130d00d60058023009a00e40058035072a022422780dd012500d60328039009a00d4101800b00761aa40538b1e8077080c0328f3d0faa1e1401c804d0cbe00d40058f9d0076021c0e180a78ba61442043c00d0016024c09486ab027e23e44788f1b01fe17346fb403b8c7a19bc01d407f8046002a032c00b0046007401a8203036a23f2026c035001600740268c3113ea45dc3ec87d70e7a3c9c011886f11fa031c0d5404d84063cf43eb8f27007200d4005804d0a2201942e986bd06dd01360119027016100e601a801d00720da475c804d00cb00342f3404d93ea092c4db40398052076c02680350406002c00e8039004602fc5c68f3d0fae3c9c81340398072002a026c035001613bc026801d00460d3c05f8b8d13660e8c752404d801600340118dc51f3a00dc2e68146806b002c00e896b0e0600d44ad912d023500e6011802e806b00d41599170806b402c4af801d12d6080c79e87d50f0a1f643b180350e06003400586bd163e24242f186a90d56162c1328ff312ce2574185831d1e3500d600e896b040600348a4803880170074005803509560cac6e28035132e00d400e80650052264c458804d040e45140e7808680cb253401ac00d00ca00d4005801d01d63712032c03500ca070400e80eb13e624dc4fb88d304060d3c4dd80fb2489019603f821b156e03ec032801d00fe27bc37d8035074a173c7a085f713d620043fd87450fd61b144f084f1204e) (ReplayFast.packedGroup 5 0x2de41638045000a402c83e80b6805300a4017c00900022d6c5d68b7922ce2e8c196842d174a06ec5d34009805e0064004800700d62de2017c01900122de400282c71f5a2e8c3938bad02262d6c001842d174e12c485487611e4202045d4812909aa190c5d74029964a10cc5d640278cba048200fc01f21e2163a00fc58f0066001c0138766803b001c1b7401b803a006c0fa8079003d0076461801f0006223400e89d5003624a4005807d0046276c37e81090006223400d892900fa012a00fc00311e6223400d89290016230c03e80c3118623cc001888d003624a4396873d0bf2261a00ec2011185006e00d801d10720024934921b13aa261c4ed801f24ea49041be401fa396276200ec8390036261c4ed89d9003a22344e090810d4227541028f5d1dd5006e004858e8033000c22a40019cd6006472a8433000230d200cce6b218642f40288e670156013a000c3d51cd6013c00081bb003100060018dcd1cd6013c0598761025200f42a68001003e39b402e801b1cce38a424383d90f2e1d640528d46803f19046a3401b80063734735804f01661d84094803d09623c942a6805d0d1a399c24383d90f2e1d6400f80230035007e9168bab0062351a00dc64519da3e8200cc44b054d003600e809b001224443d58707001a01d4076801a801b007404d80090f560254006807309a230a477c81bb10be0064093401b803a026c00489110dee00340398075016247cc0ef889280330074004827100c6408c23b82c7072a089404a854312221bdc149823b001a17ac03984d109a643bc26b848300322fe461488630fca087428f80e08033134c24182c1052606ec04c805710be05842788049011600dc01a81ff1fb61f6418390551179003607388528017000c006800b008e00343b3800d0016001400c801b0026276a00dc00d001600640fa809b0002006c48290f109a6120c446892913b2230c03e8ba116b22e543138ffc803700340058090803300343848fa3001a177c405844f0b3616547a1877d003213da009c5df0f623e2c878801a801b0b7422a800b8012177c00587b110720272005c24713aa177c004844f0392214c934800b248247ec4ed8987135e45644ec400b93b627044c389af05d22762001c00d00261a0c00680130006002c2688113097a007c179820708a5007e2e286ef012e37d40914013801a1bbc3758029002601dc19a4013801a1bbc375802f003e26640178029001a007c0098873003a24cc311864d055224d43338ecd103223740728930805f002c01487a8803f00343778003001600a400f865f070221cc021891914263f0c1dc401f801a1bbc0058fc30006))) (q (q (ReplayFast.packedGroup 4 0x340124003801a0094001800d0039000e003800f001600348b387670ae6017c04f800900062dea004c00f0016459c3b3857300be027c017807509a6120c0198b55170a10b45bf8029001100ce0068002805f003c3b3800b0ae60034000805f013e000a007c767001615cc00680050bbe43c4830802f023e0aec13f800f0ffa00ca017c00d0552000400685df20c2002c878823f000a0fec15d827f001e000a005c00d0bd600d40058873005e00dc3798000806f00341544035a2ce003400d82a916d900ce0018000801f003c17e400d9072041c006826700b5008e0f18b1c8023008c1528679105500065cf8001172a00cc591801108622e640558066806700048b38b94802300048618b9480032e7c0088033000100461ea871a80030f54064871b006e016c5ac8b9500022e84320842d1732120438b8011054a0064220852d01b100065ac8b9521e210b45cc805d1736121c24080ad0e2e1394000403380521d7a00bc03f179d003e1188861002e003c3b4402186de007e00c88530296001400382c10ece0b241638453004209ba004c19300120a4c5c28b3b16f6273c5c380c5085a1d3c5bf87b90032040400f8b8109fa0494432400380060162018c44f00a900be00181028053000c60b40098006037a000cbad001200040148ba3005e) (ReplayFast.packedGroup 3 0x5a000c767000210f400d800f0002383c2b9800b000e1774001800d003a4a24008859b005600343fe401d801a000400784410ae617747c7891f017600442cd846a802300c4037400f8002002c003800d001e0074429891f055600440168716803b10f40004011801a24a2007c00f093e0042007c0010bba1ec4030400b800217740518851000210f4006810c8003003c003800b001a00047678003058100068b891550001003e0068ecf06de0d94384865f0a82109c05a8f8e8017000c602800b00ae42b40018a6d01c60034429888a80170a4c7af80570d6a451c856800b001a00b2005c80b10a500260018328800f)) (q (ReplayFast.packedGroup 2 0x17f43b6801f000a004c15280f9058e01d47e083b8800f000c000800b0ece001c006857f04c6006c2038409001202bc1ed87e5004e12d2005c01500020212003c0010006001c4528e0f20e6000c0008007114a383c0058fd50006008c5b3400b8002000c00388a5001a383c5e58d7b124a24d43388b331b16) (ReplayFast.packedGroup 1 0x19000a0004001800d001600843b6400580020014001800b185100160008003001a002c3b3800710c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27780 : (runProg 6 (evenMask 217) (s27780,get4 s27780 0) p27780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h87 h88 h90 h96 h100 h102 h104 h108 h110 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u108 (R u104 Z2491 104) 108) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s27780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R (R Z5785 u100 100) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,(R Z6916 u82 82),Z1817,Z1817⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7586 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z160,(R Z4813 u90 90),Z160,Z160⟩,⟨(R u87 Z1052 87),(R Z6184 u82 82),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2135,Z7079,Z2135,Z2135⟩,⟨Z3101,Z7756,Z3101,Z3101⟩⟩,⟨⟨Z370,(R (R Z5147 u32 32) u96 96),Z370,Z370⟩,⟨Z1291,Z6617,Z1291,Z1291⟩,⟨(R (R u110 (R Z2400 u102 102) 110) u112 112),(R Z7192 u82 82),(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5510 u32 32) u90 90) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1482,(R Z6800 u88 88),Z1482,Z1482⟩,⟨Z2652,Z7340,Z2652,Z2652⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z888,Z5984,Z888,Z888⟩,⟨Z1912,Z6959,Z1912,Z1912⟩,⟨Z2961,(R Z7632 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z200 1),(R Z4925 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1083,(R Z6232 u82 82),Z1083,Z1083⟩,⟨(R u110 (R u108 Z2174 108) 110),Z7101,(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R u63 Z3128 63),(R Z7806 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z5232 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,(R Z6717 u88 88),Z1307,Z1307⟩,⟨(R u49 Z2518 49),(R Z7217 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3353⟩,⟨⟨Z669,(R (R Z5550 u90 90) u100 100),Z669,Z669⟩,⟨Z1510,Z6828,Z1510,Z1510⟩,⟨Z2691,(R Z7432 u118 118),Z2691,Z2691⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4271 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,Z6051,Z973,Z973⟩,⟨(R u104 Z2007 104),(R Z6999 u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3012,Z7664,Z3012,Z3012⟩⟩,⟨⟨(R u38 Z256 38),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z6455,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2225 108),Z7125,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R Z3200 u46 46)⟩,⟨⟨Z472,(R Z5276 u100 100),Z472,Z472⟩,⟨(R Z1388 u95 95),Z6737,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2541,(R Z7239 u82 82),Z2541,Z2541⟩,Z3451⟩,⟨⟨Z708,(R (R (R Z5653 u32 32) u96 96) u100 100),Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6860,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2750 u118 118),(R Z7506 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4561 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z6120,Z989,Z989⟩,⟨Z2104,(R Z7038 u82 82),Z2104,Z2104⟩,⟨(R u127 Z3056 127),Z7704,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z298 u102 102),Z5066,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1205 u23 23),Z6540,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u110 Z2328 110),(R Z7161 u118 118),(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R u63 Z3247 63)⟩,⟨⟨Z512,(R (R Z5365 u32 32) u96 96),Z512,Z512⟩,⟨(R Z1415 u32 32),(R Z6756 u82 82),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u49 Z2596 49),(R Z7264 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3506⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5734 u32 32) u96 96) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6893,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),(R Z7536 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5849 u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1834,Z6937,Z1834,Z1834⟩,⟨(R u49 Z2926 49),Z7591,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z165,(R (R Z4827 u32 32) u96 96),Z165,Z165⟩,⟨Z1059,(R Z6195 u82 82),Z1059,Z1059⟩,⟨Z2146,(R Z7084 u88 88),Z2146,Z2146⟩,⟨Z3108,Z7767,Z3108,Z3108⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z5197 u32 32) u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1295,Z6627,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7202 u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5534 u32 32) u90 90) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1493,Z6806,Z1493,Z1493⟩,⟨Z2665,Z7374,Z2665,Z2665⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,Z5999,Z941,Z941⟩,⟨(R Z1922 u102 102),Z6974,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2984,Z7640,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4938 u76 76) u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1088,Z6311,Z1088,Z1088⟩,⟨(R u108 Z2178 108),Z7107,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3153 127),(R Z7817 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,Z6722,Z1362,Z1362⟩,⟨(R u113 Z2527 113),(R Z7224 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3378⟩,⟨⟨Z688,(R Z5569 u90 90),Z688,Z688⟩,⟨Z1520,Z6833,Z1520,Z1520⟩,⟨(R Z2697 u100 100),(R Z7459 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4379 u32 32) u90 90) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z977,Z6067,Z977,Z977⟩,⟨(R u104 Z2066 104),(R Z7007 u118 118),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3016 u90 90),Z7677,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z268,(R (R (R Z5006 u32 32) u76 76) u96 96),Z268,Z268⟩,⟨(R u87 Z1167 87),Z6483,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z7129,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,Z3210⟩,⟨⟨Z482,Z5311,Z482,Z482⟩,⟨(R Z1393 u95 95),Z6742,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2545 49),(R (R Z7246 u82 82) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3460⟩,⟨⟨(R u110 Z712 110),(R (R Z5661 u32 32) u96 96),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6873,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),(R Z7512 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z6132,Z1005,Z1005⟩,⟨Z2109,(R Z7042 u82 82),Z2109,Z2109⟩,⟨(R u127 Z3063 127),(R Z7721 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),Z5081,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1236,Z6559,Z1236,Z1236⟩,⟨Z2338,(R Z7173 u82 82),Z2338,Z2338⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5369 u32 32) u96 96) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6763 u82 82),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2608 49),(R Z7271 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3521⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5739 u32 32) u96 96) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,(R Z6901 u82 82),Z1770,Z1770⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z7543 u88 88),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5959,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R Z6948 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2943 113),Z7599,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z179,(R (R Z4856 u32 32) u96 96),Z179,Z179⟩,⟨Z1074,(R Z6203 u82 82),Z1074,Z1074⟩,⟨(R u110 (R u108 Z2163 108) 110),(R Z7089 u88 88),(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨(R u108 Z3113 108),(R Z7774 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u104 Z386 104),Z5205,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1299,(R Z6703 u118 118),Z1299,Z1299⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z7206 u82 82) u88 88),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,Z3319⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5538 u32 32) u90 90) u96 96) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1497 u95 95),Z6817,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2670,(R Z7399 u88 88),Z2670,Z2670⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z951,(R Z6023 u118 118),Z951,Z951⟩,⟨(R u38 Z1934 38),Z6984,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2989,Z7644,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1092,(R Z6379 u88 88),Z1092,Z1092⟩,⟨Z2182,Z7112,Z2182,Z2182⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z6729 u118 118),Z1369,Z1369⟩,⟨(R u113 Z2531 113),(R Z7228 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3399⟩,⟨⟨(R Z695 u46 46),(R (R Z5601 u32 32) u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1536,Z6840,Z1536,Z1536⟩,⟨(R u49 Z2706 49),(R Z7488 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4472 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z981,Z6091,Z981,Z981⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z7014 u118 118),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u63 Z3023 63),Z7689,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z284,(R (R (R Z5010 u32 32) u76 76) u96 96),Z284,Z284⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z6495,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z7136,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,(R u110 Z3219 110)⟩,⟨⟨Z492,(R Z5333 u90 90),Z492,Z492⟩,⟨Z1398,(R Z6748 u82 82),Z1398,Z1398⟩,⟨(R u49 Z2549 49),(R Z7251 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3489⟩,⟨⟨(R u110 Z716 110),(R (R (R Z5710 u32 32) u96 96) u100 100),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6884 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2775,(R Z7521 u88 88),Z2775,Z2775⟩,Z3739⟩⟩,⟨⟨⟨Z139,Z4761,Z139,Z139⟩,⟨(R (R Z1018 u82 82) u88 88),Z6140,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2119,(R Z7050 u82 82),Z2119,Z2119⟩,⟨Z3086,Z7733,Z3086,Z3086⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z5127 u32 32) u96 96),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1274,Z6571,Z1274,Z1274⟩,⟨(R u110 Z2381 110),(R Z7178 u82 82),(R u110 Z2381 110),(R u110 Z2381 110)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5378 u100 100) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,(R Z6779 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2623 113),(R Z7291 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3547⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5748 u32 32) u96 96) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1787,(R Z6905 u82 82),Z1787,Z1787⟩,⟨Z2872,(R Z7556 u88 88),Z2872,Z2872⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z875,Z5967,Z875,Z875⟩,⟨(R u38 Z1880 38),(R Z6953 u88 88),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2953 113),Z7611,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4910 u32 32) u76 76) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1079,(R Z6223 u82 82),Z1079,Z1079⟩,⟨(R u110 Z2167 110),Z7096,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u108 Z3117 108),(R Z7794 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u104 Z397 104),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1303,(R Z6712 u118 118),Z1303,Z1303⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z7213 u82 82) u88 88) u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3327⟩,⟨⟨(R u79 Z657 79),(R (R Z5543 u90 90) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,Z6821,Z1506,Z1506⟩,⟨Z2682,(R Z7408 u88 88),Z2682,Z2682⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4212 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z967,Z6031,Z967,Z967⟩,⟨Z1977,Z6991,Z1977,Z1977⟩,⟨Z2994,Z7651,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4976 u76 76) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1096,Z6408,Z1096,Z1096⟩,⟨(R u108 Z2218 108),Z7118,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3177⟩,⟨⟨(R u65 Z452 65),(R Z5270 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,Z6733,Z1376,Z1376⟩,⟨(R u113 Z2535 113),(R Z7235 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3420⟩,⟨⟨(R u110 Z704 110),(R (R Z5606 u32 32) u96 96),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6847,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2739 113),(R Z7501 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4536 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,Z6099,Z985,Z985⟩,⟨Z2084,Z7026,Z2084,Z2084⟩,⟨(R u127 Z3045 127),Z7696,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z294,(R Z5054 u76 76),Z294,Z294⟩,⟨Z1195,Z6532,Z1195,Z1195⟩,⟨(R Z2318 u46 46),Z7144,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5339 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1408,(R Z6752 u82 82),Z1408,Z1408⟩,⟨(R u113 Z2570 113),(R Z7257 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3496⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1736,Z6889,Z1736,Z1736⟩,⟨(R u127 Z2834 127),(R Z7528 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3760⟩⟩,⟨⟨⟨Z149,Z4781,Z149,Z149⟩,⟨Z1023,(R Z6161 u118 118),Z1023,Z1023⟩,⟨Z2130,Z7065,Z2130,Z2130⟩,⟨(R Z3096 u44 44),Z7742,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z5143 u32 32) u96 96),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1286 u90 90),(R Z6595 u118 118),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R u110 (R Z2396 u102 102) 110) u112 112),(R Z7187 u82 82),(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R u110 (R Z2396 u102 102) 110) u112 112)⟩,(R u63 Z3265 63)⟩,⟨⟨Z576,(R Z5399 u112 112),Z576,Z576⟩,⟨Z1471,(R Z6795 u88 88),Z1471,Z1471⟩,⟨(R u113 Z2634 113),(R Z7317 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩,⟨⟨Z758,(R (R Z5752 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1812 u100 100),(R Z6909 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2884 u40 40),Z7567,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R Z5834 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1821,Z6931,Z1821,Z1821⟩,⟨Z2912,Z7587,Z2912,Z2912⟩⟩,⟨⟨Z161,(R (R (R Z4815 u32 32) u90 90) u96 96),Z161,Z161⟩,⟨(R u87 Z1053 87),(R Z6187 u82 82),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2136,(R Z7080 u118 118),Z2136,Z2136⟩,⟨(R u108 Z3105 108),(R Z7757 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z375 u40 40),(R Z5174 u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1292,Z6619,Z1292,Z1292⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7193 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z590 u44 44),(R Z5518 u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1490,(R Z6803 u88 88),Z1490,Z1490⟩,⟨Z2653,(R Z7351 u118 118),Z2653,Z2653⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z889,Z5991,Z889,Z889⟩,⟨(R Z1918 u102 102),Z6970,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,Z7633,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1085,Z6255,Z1085,Z1085⟩,⟨(R u110 (R u108 Z2175 108) 110),Z7104,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R u63 Z3140 63),Z7807,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5236 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1308,Z6719,Z1308,Z1308⟩,⟨(R u49 Z2524 49),(R Z7218 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3357⟩,⟨⟨Z671,(R Z5561 u90 90),Z671,Z671⟩,⟨Z1517,Z6829,Z1517,Z1517⟩,⟨(R Z2694 u100 100),(R Z7442 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4272 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z974,Z6056,Z974,Z974⟩,⟨(R u104 Z2009 104),Z7000,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3013 u90 90),(R Z7665 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u38 Z262 38),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6456,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2229,(R Z7126 u118 118),Z2229,Z2229⟩,(R Z3201 u46 46)⟩,⟨⟨Z475,(R Z5307 u112 112),Z475,Z475⟩,⟨(R Z1389 u95 95),Z6738,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2542 49),(R Z7240 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3452⟩,⟨⟨Z709,(R (R Z5656 u32 32) u96 96),Z709,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6861 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2756 38),(R Z7509 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4733 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,Z6124,Z990,Z990⟩,⟨Z2105,(R (R Z7039 u82 82) u88 88),Z2105,Z2105⟩,⟨(R u127 Z3057 127),Z7709,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z299 u102 102),Z5070,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1207 u23 23) u32 32),Z6547,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u110 Z2329 110),(R Z7170 u118 118),(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z5366 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1429,(R Z6758 u82 82),Z1429,Z1429⟩,⟨(R u49 Z2597 49),(R Z7266 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3510⟩,⟨⟨(R u15 Z738 15),(R (R Z5735 u32 32) u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1762 u100 100),Z6898,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z7537 u88 88) u118 118),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3849,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5859 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6944 u118 118),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2929 49),Z7594,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z166,Z4836,Z166,Z166⟩,⟨(R u87 Z1063 87),(R Z6196 u82 82),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2156,(R Z7085 u88 88),Z2156,Z2156⟩,⟨(R u108 Z3109 108),(R Z7768 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z379 u40 40),(R Z5198 u100 100),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1296,Z6663,Z1296,Z1296⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7203 u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5535 u32 32) u90 90) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1494 u95 95),Z6808,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2666,Z7376,Z2666,Z2666⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨(R u87 Z948 87),Z6007,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1923,(R Z6980 u118 118),Z1923,Z1923⟩,⟨Z2986,(R Z7641 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1089,(R Z6343 u118 118),Z1089,Z1089⟩,⟨(R u110 Z2179 110),Z7108,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 Z3154 127),(R Z7840 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5260 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1363,Z6723,Z1363,Z1363⟩,⟨(R u113 Z2528 113),(R (R Z7225 u82 82) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3392⟩,⟨⟨Z692,(R (R Z5583 u90 90) u112 112),Z692,Z692⟩,⟨(R Z1526 u32 32),Z6836,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2698 u100 100),Z7460,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z978,Z6071,Z978,Z978⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),Z7008,(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨(R Z3017 u90 90),Z7686,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z275,(R (R (R Z5007 u32 32) u76 76) u96 96),Z275,Z275⟩,⟨(R u87 Z1168 87),(R Z6487 u118 118),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z7131,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,(R u110 Z3213 110)⟩,⟨⟨Z483,(R Z5327 u90 90),Z483,Z483⟩,⟨Z1394,Z6745,Z1394,Z1394⟩,⟨(R u49 Z2546 49),(R Z7247 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3465⟩,⟨⟨(R u110 Z713 110),(R (R Z5662 u32 32) u96 96),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6881 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,(R Z7513 u88 88),Z2768,Z2768⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4744 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1006,Z6135,Z1006,Z1006⟩,⟨Z2110,(R Z7043 u82 82),Z2110,Z2110⟩,⟨Z3071,(R Z7730 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1259,(R Z6563 u118 118),Z1259,Z1259⟩,⟨Z2340,(R (R Z7174 u82 82) u88 88),Z2340,Z2340⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5370 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6765 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2610 49),(R Z7280 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3524⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5743 u32 32) u96 96) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1773,(R Z6902 u82 82),Z1773,Z1773⟩,⟨Z2859,(R (R Z7544 u88 88) u118 118),Z2859,Z2859⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5960,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1873 38),(R Z6949 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2946 113),Z7604,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4857 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1076,(R Z6204 u82 82),Z1076,Z1076⟩,⟨(R u108 Z2164 108),(R (R Z7093 u88 88) u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3114 108),Z7775,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z390,Z5206,Z390,Z390⟩,⟨Z1300,Z6707,Z1300,Z1300⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R Z7207 u82 82) u88 88),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,Z3320⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5539 u32 32) u90 90) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1499 u95 95),Z6818,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2671,(R Z7400 u88 88),Z2671,Z2671⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3985,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z952,Z6025,Z952,Z952⟩,⟨(R u38 Z1943 38),Z6986,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2990,Z7646,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,(R (R Z6395 u88 88) u118 118),Z1093,Z1093⟩,⟨Z2189,Z7115,Z2189,Z2189⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5265 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z6730,Z1370,Z1370⟩,⟨(R u113 Z2532 113),(R Z7229 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3412⟩,⟨⟨(R Z696 u46 46),(R (R Z5603 u32 32) u96 96),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1546,Z6842,Z1546,Z1546⟩,⟨(R u49 Z2707 49),(R Z7489 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z982,(R Z6095 u118 118),Z982,Z982⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z7015,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u63 Z3024 63),Z7691,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z285,(R (R (R Z5011 u32 32) u76 76) u96 96),Z285,Z285⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z6503,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),Z7137,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,(R u110 Z3222 110)⟩,⟨⟨Z503,(R Z5335 u90 90),Z503,Z503⟩,⟨Z1402,(R Z6749 u82 82),Z1402,Z1402⟩,⟨(R u49 Z2550 49),(R Z7254 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3491⟩,⟨⟨(R u110 Z717 110),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6886,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R Z7522 u88 88),Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4768,Z141,Z141⟩,⟨(R (R Z1019 u82 82) u88 88),Z6147,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2121,(R (R Z7051 u82 82) u118 118),Z2121,Z2121⟩,⟨Z3093,Z7738,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z6579,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u110 Z2384 110),(R Z7180 u82 82),(R u110 Z2384 110),(R u110 Z2384 110)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z557 79),(R Z5379 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,(R Z6791 u118 118),Z1452,Z1452⟩,⟨(R u113 Z2624 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3551⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5749 u32 32) u96 96) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,(R Z6906 u82 82),Z1788,Z1788⟩,⟨(R Z2880 u40 40),(R (R Z7564 u88 88) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,(R Z5976 u88 88),Z885,Z885⟩,⟨Z1891,(R Z6956 u88 88),Z1891,Z1891⟩,⟨(R u113 Z2955 113),Z7620,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4917 u76 76) u112 112),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1080,(R (R Z6225 u82 82) u118 118),Z1080,Z1080⟩,⟨(R u110 Z2168 110),Z7097,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3119,Z7795,Z3119,Z3119⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5225 u90 90) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1304,Z6713,Z1304,Z1304⟩,⟨(R u49 Z2511 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3328⟩,⟨⟨(R u79 Z658 79),(R (R Z5544 u90 90) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,Z6823,Z1507,Z1507⟩,⟨Z2684,(R (R Z7409 u88 88) u118 118),Z2684,Z2684⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4214 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,Z6032,Z970,Z970⟩,⟨(R Z2001 u40 40),Z6992,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3002,Z7657,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4978 u76 76) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1110,Z6412,Z1110,Z1110⟩,⟨(R u108 Z2219 108),Z7119,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3195⟩,⟨⟨Z455,(R (R Z5273 u100 100) u112 112),Z455,Z455⟩,⟨Z1381,(R Z6734 u88 88),Z1381,Z1381⟩,⟨(R u113 Z2537 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3432⟩,⟨⟨Z705,(R (R Z5607 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1550 u96 96),(R Z6854 u118 118),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2743 113),(R Z7502 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4540 u32 32) u96 96) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z986,(R Z6104 u82 82),Z986,Z986⟩,⟨Z2086,(R Z7034 u118 118),Z2086,Z2086⟩,⟨(R u127 Z3049 127),Z7699,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z5059 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1198,Z6535,Z1198,Z1198⟩,⟨(R Z2319 u46 46),Z7149,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5341 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1409,(R Z6753 u82 82),Z1409,Z1409⟩,⟨(R u113 Z2575 113),(R Z7259 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3498⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5716 u32 32) u96 96) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1758,Z6890,Z1758,Z1758⟩,⟨(R u127 Z2837 127),(R (R Z7529 u88 88) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3761⟩⟩,⟨⟨⟨Z150,(R Z4785 u90 90),Z150,Z150⟩,⟨(R Z1046 u23 23),(R Z6163 u118 118),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2131,(R Z7066 u118 118),Z2131,Z2131⟩,⟨(R Z3097 u44 44),Z7745,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z353,(R (R (R Z5144 u32 32) u96 96) u112 112),Z353,Z353⟩,⟨Z1287,Z6599,Z1287,Z1287⟩,⟨(R (R u110 Z2397 110) u112 112),(R (R Z7188 u82 82) u88 88),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,(R u63 Z3266 63)⟩,⟨⟨Z579,(R Z5404 u112 112),Z579,Z579⟩,⟨Z1478,(R Z6796 u88 88),Z1478,Z1478⟩,⟨(R u113 Z2635 113),(R (R Z7318 u88 88) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩,⟨⟨(R u15 Z759 15),(R (R Z5770 u100 100) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1813 u100 100),(R Z6911 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2885 u40 40),Z7568,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R Z5839 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1822,(R Z6932 u88 88),Z1822,Z1822⟩,⟨(R u49 Z2920 49),Z7588,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z162,(R (R Z4816 u90 90) u100 100),Z162,Z162⟩,⟨Z1057,(R Z6188 u82 82),Z1057,Z1057⟩,⟨Z2144,(R Z7082 u88 88),Z2144,Z2144⟩,⟨Z3106,Z7758,Z3106,Z3106⟩⟩,⟨⟨(R Z376 u40 40),(R Z5194 u90 90),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1293,(R Z6623 u118 118),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7199 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5521 u32 32) u90 90) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1491,(R (R Z6804 u88 88) u118 118),Z1491,Z1491⟩,⟨Z2656,Z7359,Z2656,Z2656⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z5992,Z917,Z917⟩,⟨(R Z1919 u102 102),Z6972,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2977,Z7634,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4927 u76 76) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1086,Z6256,Z1086,Z1086⟩,⟨(R u108 Z2176 108),(R Z7105 u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3151 127),(R Z7815 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5237 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,Z6720,Z1341,Z1341⟩,⟨(R u113 Z2525 113),(R Z7219 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3359⟩,⟨⟨Z676,(R Z5566 u90 90),Z676,Z676⟩,⟨Z1518,Z6830,Z1518,Z1518⟩,⟨Z2695,Z7450,Z2695,Z2695⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4377 u32 32) u90 90) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z975,Z6059,Z975,Z975⟩,⟨(R u104 Z2010 104),Z7003,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3014 u90 90),Z7666,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u38 Z263 38),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R Z1127 u82 82) u118 118),Z6460,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2241,Z7127,Z2241,Z2241⟩,(R Z3203 u46 46)⟩,⟨⟨Z478,(R Z5308 u112 112),Z478,Z478⟩,⟨(R Z1390 u95 95),Z6739,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2543 49),(R Z7242 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3456⟩,⟨⟨(R u110 Z710 110),(R (R Z5657 u32 32) u96 96),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6862,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2761 38),(R (R Z7510 u88 88) u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4735 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,Z6128,Z996,Z996⟩,⟨Z2107,(R Z7040 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3061 127),(R Z7710 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z300,(R Z5074 u90 90),Z300,Z300⟩,⟨(R Z1208 u32 32),Z6548,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u110 Z2330 110),Z7171,(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z517 15),(R (R Z5367 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6761 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R Z7269 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3517⟩,⟨⟨(R u15 Z741 15),(R (R Z5736 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1763 u102 102),(R Z6899 u118 118),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 Z2849 127),(R Z7538 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5865 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6945,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2932 49),Z7596,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z167,(R (R (R Z4849 u32 32) u96 96) u100 100),Z167,Z167⟩,⟨(R u87 Z1064 87),(R Z6199 u82 82),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7086 u88 88),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3110,Z7770,Z3110,Z3110⟩⟩,⟨⟨Z380,Z5201,Z380,Z380⟩,⟨Z1297,(R Z6667 u118 118),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7204 u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3317⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1495 u95 95),Z6810,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2667,Z7396,Z2667,Z2667⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z949 87),Z6008,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u38 Z1930 38),Z6981,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2987,Z7642,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4942 u76 76) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1090,Z6347,Z1090,Z1090⟩,⟨(R u110 Z2180 110),Z7109,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3162 127),(R Z7842 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5261 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,Z6725,Z1364,Z1364⟩,⟨(R u113 Z2529 113),(R Z7226 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3394⟩,⟨⟨(R Z693 u46 46),(R Z5585 u90 90),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1534,(R Z6837 u118 118),Z1534,Z1534⟩,⟨(R Z2699 u100 100),(R Z7486 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3663⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4393 u90 90),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z979,Z6072,Z979,Z979⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),Z7010,(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨Z3018,(R Z7687 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z276,(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),Z276,Z276⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z6488 u118 118),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z7134,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,(R u110 Z3215 110)⟩,⟨⟨Z484,(R (R (R Z5329 u32 32) u90 90) u96 96),Z484,Z484⟩,⟨Z1396,(R Z6746 u118 118),Z1396,Z1396⟩,⟨(R u49 Z2547 49),(R Z7248 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3467⟩,⟨⟨Z714,(R Z5698 u112 112),Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6882,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2769 38),(R Z7519 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4749 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,Z6136,Z1016,Z1016⟩,⟨Z2112,(R Z7044 u82 82),Z2112,Z2112⟩,⟨Z3073,Z7731,Z3073,Z3073⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z5111 u90 90) u112 112),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1260,Z6567,Z1260,Z1260⟩,⟨Z2347,(R Z7176 u82 82),Z2347,Z2347⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5371 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6776,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2621 113),(R (R Z7281 u82 82) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3525⟩,⟨⟨(R u79 Z747 79),(R (R Z5744 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1774,(R (R Z6903 u82 82) u88 88),Z1774,Z1774⟩,⟨Z2860,(R Z7545 u88 88),Z2860,Z2860⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5963 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1874 38),(R Z6950 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2947 113),Z7606,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4858 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1077,(R Z6211 u82 82),Z1077,Z1077⟩,⟨(R u108 Z2165 108),(R Z7094 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3115,(R Z7785 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u104 Z392 104),(R Z5222 u90 90),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1301,Z6708,Z1301,Z1301⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z7209 u82 82) u88 88),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3324⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z6819,Z1500,Z1500⟩,⟨Z2678,(R Z7401 u88 88),Z2678,Z2678⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z960 87),Z6027,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z6989,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z2991,Z7649,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4972 u76 76) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1094,(R Z6399 u88 88),Z1094,Z1094⟩,⟨(R Z2214 u44 44),(R Z7116 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5266 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R Z6731 u82 82),Z1371,Z1371⟩,⟨(R u113 Z2533 113),(R Z7230 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3417⟩,⟨⟨(R Z697 u46 46),(R (R (R Z5604 u32 32) u96 96) u112 112),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6845,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2719 49),(R Z7491 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4524 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z983,(R Z6096 u118 118),Z983,Z983⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),Z7024,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨(R u63 Z3025 63),Z7694,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z287,(R (R Z5038 u76 76) u112 112),Z287,Z287⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z6527 u118 118),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2295,Z7142,Z2295,Z2295⟩,(R Z3225 u118 118)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5336 u90 90) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1403,(R (R Z6750 u82 82) u88 88),Z1403,Z1403⟩,⟨(R u49 Z2551 49),(R (R Z7255 u82 82) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3493⟩,⟨⟨Z718,(R (R (R (R Z5713 u32 32) u96 96) u100 100) u112 112),Z718,Z718⟩,⟨Z1712,(R Z6887 u88 88),Z1712,Z1712⟩,⟨(R u63 Z2811 63),(R Z7523 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3758⟩⟩,⟨⟨⟨Z146,(R Z4770 u90 90),Z146,Z146⟩,⟨(R Z1021 u88 88),Z6159,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2122,(R Z7052 u82 82),Z2122,Z2122⟩,⟨(R Z3094 u44 44),(R Z7739 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z5141 u32 32) u96 96),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1283 u90 90),Z6580,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u110 Z2393 110),(R Z7185 u82 82),(R u110 Z2393 110),(R u110 Z2393 110)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R Z562 u76 76),(R Z5380 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1453,Z6792,Z1453,Z1453⟩,⟨(R u113 Z2632 113),(R Z7308 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩,⟨⟨(R u79 Z755 79),(R (R Z5750 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1789,(R Z6907 u82 82),Z1789,Z1789⟩,⟨(R Z2882 u40 40),(R Z7565 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z5979,Z886,Z886⟩,⟨Z1897,(R (R Z6957 u88 88) u118 118),Z1897,Z1897⟩,⟨(R u113 Z2956 113),Z7622,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4921 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1081,(R (R Z6227 u82 82) u118 118),Z1081,Z1081⟩,⟨(R u110 Z2169 110),Z7098,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3124,(R Z7796 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z406,(R Z5228 u90 90),Z406,Z406⟩,⟨Z1305,(R Z6714 u82 82),Z1305,Z1305⟩,⟨(R u49 Z2514 49),(R Z7215 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3351⟩,⟨⟨(R u79 Z659 79),(R (R Z5546 u90 90) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,Z6826,Z1508,Z1508⟩,⟨Z2686,Z7413,Z2686,Z2686⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4269 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R Z6035 u82 82),Z971,Z971⟩,⟨(R u104 Z2004 104),Z6995,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3003,(R Z7658 u118 118),Z3003,Z3003⟩⟩,⟨⟨Z247,(R (R (R Z4980 u32 32) u76 76) u96 96),Z247,Z247⟩,⟨(R (R Z1123 u82 82) u88 88),Z6448,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 Z2223 108),Z7120,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R Z3198 u46 46)⟩,⟨⟨Z459,(R Z5274 u100 100),Z459,Z459⟩,⟨Z1382,Z6735,Z1382,Z1382⟩,⟨(R u113 Z2538 113),(R Z7237 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3434⟩,⟨⟨(R u110 Z706 110),(R (R Z5613 u100 100) u112 112),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1551 u90 90),Z6855,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2744 113),(R Z7503 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4544 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z987,Z6107,Z987,Z987⟩,⟨Z2089,Z7035,Z2089,Z2089⟩,⟨(R u127 Z3050 127),Z7702,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5062 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1201,Z6536,Z1201,Z1201⟩,⟨(R u110 Z2326 110),(R Z7150 u118 118),(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z510 u90 90),(R (R Z5352 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1410,(R Z6754 u82 82),Z1410,Z1410⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7262 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3500⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5728 u32 32) u96 96) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6891,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u127 Z2840 127),(R Z7530 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩⟩,⟨⟨⟨Z158,(R (R Z4788 u32 32) u96 96),Z158,Z158⟩,⟨Z1048,(R Z6164 u118 118),Z1048,Z1048⟩,⟨Z2133,Z7067,Z2133,Z2133⟩,⟨Z3099,(R Z7746 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z359,(R (R Z5145 u32 32) u96 96),Z359,Z359⟩,⟨Z1289,Z6600,Z1289,Z1289⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),(R Z7190 u82 82),(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z587 u44 44),(R Z5408 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1479,(R Z6797 u88 88),Z1479,Z1479⟩,⟨(R u113 Z2636 113),Z7322,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩,⟨⟨(R u15 Z760 15),(R (R Z5775 u100 100) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1814 u100 100),(R Z6914 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u104 Z2891 104),(R Z7576 u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R Z5843 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,Z6936,Z1828,Z1828⟩,⟨(R u49 Z2921 49),Z7589,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z164,(R Z4819 u90 90),Z164,Z164⟩,⟨Z1058,(R Z6192 u82 82),Z1058,Z1058⟩,⟨Z2145,(R Z7083 u88 88),Z2145,Z2145⟩,⟨(R u108 Z3107 108),(R Z7766 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z377 u40 40),Z5195,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1294,(R Z6624 u118 118),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7200 u82 82) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨Z618,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z618,Z618⟩,⟨Z1492,(R Z6805 u88 88),Z1492,Z1492⟩,⟨Z2664,Z7369,Z2664,Z2664⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u23 23),Z5995,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1920 u102 102),Z6973,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2978,Z7635,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z207 1),(R Z4934 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1087,Z6283,Z1087,Z1087⟩,⟨(R u108 Z2177 108),Z7106,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3152 127),Z7816,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5247 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,Z6721,Z1343,Z1343⟩,⟨(R u113 Z2526 113),(R Z7221 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3372⟩,⟨⟨Z682,(R (R Z5568 u90 90) u112 112),Z682,Z682⟩,⟨Z1519,Z6831,Z1519,Z1519⟩,⟨(R Z2696 u100 100),(R Z7451 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,Z6063,Z976,Z976⟩,⟨Z2029,Z7006,Z2029,Z2029⟩,⟨(R Z3015 u90 90),Z7675,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u38 Z267 38),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z6472,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2271 108),Z7128,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u110 Z3209 110)⟩,⟨⟨Z480,Z5310,Z480,Z480⟩,⟨(R Z1392 u95 95),Z6740,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2544 49),(R Z7245 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3458⟩,⟨⟨Z711,(R (R (R Z5659 u32 32) u96 96) u112 112),Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6872 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2762,(R Z7511 u88 88),Z2762,Z2762⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4737 u76 76) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,Z6131,Z1004,Z1004⟩,⟨Z2108,(R Z7041 u82 82),Z2108,Z2108⟩,⟨(R u127 Z3062 127),Z7720,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5077 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z6557,Z1235,Z1235⟩,⟨(R u110 Z2331 110),(R Z7172 u118 118),(R u110 Z2331 110),(R u110 Z2331 110)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5368 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z6762 u82 82) u118 118),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2606 49),(R (R Z7270 u82 82) u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3519⟩,⟨⟨(R u79 Z742 79),(R (R Z5737 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z6900,Z1765,Z1765⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z7540 u88 88),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5955,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6947 u88 88),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2940 113),Z7597,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z173,(R (R (R Z4855 u32 32) u96 96) u112 112),Z173,Z173⟩,⟨(R u87 Z1065 87),(R Z6200 u82 82),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7087 u88 88),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u108 Z3111 108),Z7773,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u104 Z383 104),(R Z5204 u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1298,Z6671,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7205 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3318⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1496 u95 95),Z6812,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2669,(R Z7397 u118 118),Z2669,Z2669⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z950 87),Z6019,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u38 Z1931 38),Z6982,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2988,Z7643,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z225 65),(R Z4945 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1091,(R Z6363 u88 88),Z1091,Z1091⟩,⟨(R u110 Z2181 110),Z7110,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3163 127),(R Z7852 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5262 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,Z6728,Z1366,Z1366⟩,⟨(R u113 Z2530 113),(R Z7227 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3395⟩,⟨⟨(R Z694 u46 46),(R (R (R Z5598 u32 32) u96 96) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1535,Z6838,Z1535,Z1535⟩,⟨Z2700,Z7487,Z2700,Z2700⟩,Z3665⟩⟩,⟨⟨⟨Z88,(R (R Z4428 u32 32) u96 96),Z88,Z88⟩,⟨Z980,Z6079,Z980,Z980⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z7013,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u63 Z3019 63),Z7688,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z281,(R (R (R Z5009 u32 32) u76 76) u96 96),Z281,Z281⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z6492,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7135 u118 118),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3216⟩,⟨⟨Z485,(R (R Z5330 u90 90) u100 100),Z485,Z485⟩,⟨Z1397,Z6747,Z1397,Z1397⟩,⟨(R u49 Z2548 49),(R Z7249 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3488⟩,⟨⟨(R u110 Z715 110),(R (R (R Z5709 u32 32) u96 96) u100 100),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6883 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2773 38),(R (R Z7520 u88 88) u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4754 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6139,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2113,(R Z7045 u82 82),Z2113,Z2113⟩,⟨Z3082,(R Z7732 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5116 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,Z6568,Z1273,Z1273⟩,⟨(R u110 Z2380 110),(R Z7177 u82 82),(R u110 Z2380 110),(R u110 Z2380 110)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5372 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6778,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2622 113),(R (R Z7290 u82 82) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3546⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5747 u32 32) u96 96) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1786,(R Z6904 u82 82),Z1786,Z1786⟩,⟨Z2870,(R (R Z7555 u88 88) u118 118),Z2870,Z2870⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5964 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1879 38),(R Z6951 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2952 113),Z7609,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4888,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1078,(R Z6212 u82 82),Z1078,Z1078⟩,⟨(R u108 Z2166 108),Z7095,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3116 108),Z7786,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u104 Z394 104),(R Z5223 u90 90),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1302,(R Z6711 u118 118),Z1302,Z1302⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z7212 u82 82) u88 88),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3325⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1505,Z6820,Z1505,Z1505⟩,⟨Z2680,(R Z7402 u88 88),Z2680,Z2680⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4148 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z961 87),Z6028,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z6990 u118 118),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z2992,(R Z7650 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,Z6404,Z1095,Z1095⟩,⟨(R u108 Z2217 108),Z7117,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3175⟩,⟨⟨(R u65 Z450 65),(R (R Z5267 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,Z6732,Z1375,Z1375⟩,⟨(R u113 Z2534 113),(R Z7232 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3418⟩,⟨⟨Z702,(R (R Z5605 u32 32) u96 96),Z702,Z702⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6846 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2738 113),(R Z7500 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4528 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z984,Z6097,Z984,Z984⟩,⟨Z2083,(R Z7025 u118 118),Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z7695 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z290,(R Z5041 u76 76),Z290,Z290⟩,⟨Z1194,Z6531,Z1194,Z1194⟩,⟨Z2312,(R Z7143 u118 118),Z2312,Z2312⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z507 u76 76),(R Z5337 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1404,(R Z6751 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2569 113),(R Z7256 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3495⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1723 38),Z6888,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u63 Z2814 63),(R Z7525 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3759⟩⟩,⟨⟨⟨Z148,(R (R Z4773 u32 32) u96 96),Z148,Z148⟩,⟨(R (R Z1022 u82 82) u88 88),Z6160,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2125,Z7057,Z2125,Z2125⟩,⟨(R Z3095 u44 44),Z7740,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5142 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),Z6591,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R Z7186 u82 82) u118 118),(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,Z3264⟩,⟨⟨Z567,(R Z5381 u100 100),Z567,Z567⟩,⟨Z1470,(R Z6794 u88 88),Z1470,Z1470⟩,⟨(R u113 Z2633 113),(R Z7310 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3557⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5751 u32 32) u96 96),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1791,(R Z6908 u82 82),Z1791,Z1791⟩,⟨(R Z2883 u40 40),(R (R Z7566 u88 88) u118 118),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z887,Z5983,Z887,Z887⟩,⟨Z1911,(R Z6958 u88 88),Z1911,Z1911⟩,⟨(R u113 Z2958 113),Z7631,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z194,(R (R Z4923 u76 76) u90 90),Z194,Z194⟩,⟨Z1082,(R Z6231 u82 82),Z1082,Z1082⟩,⟨(R u110 (R u108 Z2173 108) 110),Z7099,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨(R u63 Z3127 63),Z7805,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5231 u90 90) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1306,Z6716,Z1306,Z1306⟩,⟨(R u49 Z2515 49),(R Z7216 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3352⟩,⟨⟨(R u79 Z660 79),(R (R Z5548 u90 90) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,(R Z6827 u118 118),Z1509,Z1509⟩,⟨Z2688,Z7422,Z2688,Z2688⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4270 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,Z6043,Z972,Z972⟩,⟨(R u104 Z2006 104),Z6998,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3005,Z7659,Z3005,Z3005⟩⟩,⟨⟨(R u38 Z251 38),(R Z4988 u76 76),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z6452,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2224 108),Z7122,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3199⟩,⟨⟨Z471,(R Z5275 u100 100),Z471,Z471⟩,⟨Z1387,Z6736,Z1387,Z1387⟩,⟨(R u113 Z2540 113),(R Z7238 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3437⟩,⟨⟨(R u110 Z707 110),Z5650,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6857,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2745 113),(R Z7504 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4552 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R Z6115 u88 88),Z988,Z988⟩,⟨Z2090,(R Z7036 u118 118),Z2090,Z2090⟩,⟨(R u127 Z3051 127),(R Z7703 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z5063 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1203 u23 23) u32 32),Z6539,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u110 Z2327 110),Z7151,(R u110 Z2327 110),(R u110 Z2327 110)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5363 u32 32) u96 96) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1414,(R Z6755 u82 82),Z1414,Z1414⟩,⟨(R u49 Z2595 49),(R (R Z7263 u82 82) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3505⟩,⟨⟨(R u15 Z732 15),(R (R Z5732 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6892,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z7533 u88 88),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3763⟩⟩,⟨⟨⟨Z159,(R Z4789 u100 100),Z159,Z159⟩,⟨(R u87 Z1051 87),Z6168,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2134,Z7071,Z2134,Z2134⟩,⟨(R u108 Z3100 108),Z7747,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z365,(R (R Z5146 u32 32) u96 96),Z365,Z365⟩,⟨Z1290,Z6607,Z1290,Z1290⟩,⟨(R u110 (R Z2399 u102 102) 110),(R Z7191 u82 82),(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z588 u44 44),(R Z5414 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1481,(R Z6798 u88 88),Z1481,Z1481⟩,⟨Z2647,Z7331,Z2647,Z2647⟩,Z3578⟩,⟨⟨(R u15 Z762 15),(R (R Z5779 u100 100) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1815 u100 100),(R (R Z6915 u82 82) u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u104 Z2902 104),Z7577,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27780 ok27780)
