import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 990873288056373268) (lf 57349)) (node (lf 8191210140627507527822) (lf 117658683621460) (lf 1099008059235991600) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 1080959575597514798) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108016365720617126) (lf 1004403883919212594) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 79174032212100) (lf 3211601) (lf 990883183660941348) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 7600923328666862616592) (lf 7969939303522319876164) (lf 8633913991695749628042)) (node (lf 1071978770998051014) (lf 1117024657037197396) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225898279995991730552880) (lf 972888576562495562) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 720655664502898824) (lf 3391869) (lf 6979977252) (lf 720655664502898824)) (node (lf 65424633258023) (lf 113256140750872) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 1004418175020449804) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 74770012209160) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85232590957988797898440714) (lf 11678277678) (lf 9002983978956046925866) (lf 85232590957988797898440714)) (node (lf 4362575931) (lf 105564793733166) (lf 4362575931) (lf 4362575931)) (node (lf 794719) (lf 122609640030244) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 7969660049559096819724) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335431) (lf 3359023) (lf 8117396136133673811988) (lf 1335431)) (node (lf 303139) (lf 119859854442586) (lf 8117540267814424346674) (lf 303139)) (node (lf 14497136776) (lf 963872581281824826) (lf 14497136776) (lf 14497136776)) (node (lf 15906726059) (lf 122607895183416) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3178841) (lf 5369102372) (lf 11476885643)) (node (lf 4362477615) (lf 1080943082922999824) (lf 8117513259410799607882) (lf 4362477615)) (node (lf 63228026200147) (lf 630578720997998600) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662547) (lf 129757338239056) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 13087408144) (lf 765703203097755686) (lf 12013723795)) (node (lf 1515577) (lf 136347495694360) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 122605479002132) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255266907) (lf 7969741112153366380552) (lf 8255266907) (lf 8255266907))) (node (node (lf 51131384569877) (lf 786499) (lf 945857082320945200) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 12482936890) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876645) (lf 860285396503117862) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 882782497342357516) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 9002902902068126203924) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 79170474541072) (lf 972878680488017976) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 1116998268757999680) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 1004413780731969604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537246853) (lf 3514795) (lf 1098976173398310948) (lf 10537246853)) (node (lf 133602945163411) (lf 85767544340504) (lf 9003002015344788996178) (lf 133602945163411)) (node (lf 51133264076883) (lf 1004413776705437704) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104933028069) (lf 1062968266563772504) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85771907383428) (lf 107212852920344) (lf 846767994779959334) (lf 85771907383428)) (node (lf 4362543129) (lf 7084333436405832597532) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357895706) (lf 81370840555540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 6789203534629336137736) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506840682637) (lf 1135014320159031342) (lf 107757508788272) (lf 121506840682637)) (node (lf 96718788228421268288176160) (lf 13825212494) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925315) (lf 1099000915765919782) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 846758097832935444) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 8707836061681529323540) (lf 9597689991)) (node (lf 7046733833) (lf 9297861653864642740240) (lf 7969939299124273365052) (lf 7046733833)) (node (lf 129757137682572) (lf 1117005965339394126) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040911055) (lf 122608834707526) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3482023) (lf 1098981670956531748) (lf 13892968591)) (node (lf 7852154901) (lf 95663149137944) (lf 7852154901) (lf 7852154901)) (node (lf 64327672045637) (lf 105012755988492) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 1099008066416705644) (lf 16712130743) (lf 16712130743))) (node (node (lf 48930482233365) (lf 138551552344088) (lf 801734195516145706) (lf 48930482233365)) (node (lf 94905178124558541550600218) (lf 8855364982673246896156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 122607894986788) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 990866690986868744) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778267) (lf 107214866743354) (lf 120952453726256) (lf 778267)) (node (lf 1663171) (lf 131956025983066) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 111057050353712) (lf 6778560549) (lf 6778560549)) (node (lf 3457287) (lf 7969741118750436147220) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 548869) (lf 3490077) (lf 7231925398996240449556) (lf 548869)) (node (lf 4362346525) (lf 6443139107) (lf 846774591849726002) (lf 4362346525)) (node (lf 13893165191) (lf 864791190456238134) (lf 13893165191) (lf 13893165191)) (node (lf 8121098345) (lf 1004413779524010034) (lf 8121098345) (lf 8121098345))) (node (node (lf 2885787659) (lf 3162451) (lf 93461709930532) (lf 2885787659)) (node (lf 61026049810471) (lf 864770299735310352) (lf 8117540277710028996676) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 1080981565830070358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 111057654505546) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662154376) (lf 3539325) (lf 990907372917112868) (lf 87970662154376)) (node (lf 93696104730989123407757334) (lf 119852807913496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 1004423672578670604) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 882780298319003656) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698127515) (lf 12483584058) (lf 882803388063301680) (lf 14698127515)) (node (lf 8389107771) (lf 11677728814) (lf 8389107771) (lf 8389107771)) (node (lf 1827035) (lf 120959097602084) (lf 1827035) (lf 1827035)) (node (lf 974911) (lf 828739301008506892) (lf 974911) (lf 974911)))) (node (node (node (lf 1597579) (lf 3178801) (lf 846758099175309332) (lf 1597579)) (node (lf 1368227) (lf 131954482479200) (lf 1062947375842918450) (lf 1368227)) (node (lf 50033081278475) (lf 927847082797678656) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250155) (lf 1062972119954849848) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3359067) (lf 6979715108) (lf 1155085)) (node (lf 62126769446959) (lf 981863890047156240) (lf 9003002010946742485066) (lf 62126769446959)) (node (lf 102157552558725185994768402) (lf 122604673597448) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 990907373118521426) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 837759150552727568) (lf 882796790993518630) (lf 14161436819)) (node (lf 8120639543) (lf 95667980976156) (lf 8120639543) (lf 8120639543)) (node (lf 66526426865689) (lf 1004406080929234964) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599003) (lf 765686708812726280) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 16107724912) (lf 1062950674377408560) (lf 85837127663781805736280076)) (node (lf 516155) (lf 136351925076026) (lf 516155) (lf 516155)) (node (lf 876579) (lf 1004406082137194534) (lf 876579) (lf 876579)) (node (lf 9445859000902036996286) (lf 76972793659404) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 945837291111841812) (lf 10000343173)) (node (lf 7046750245) (lf 1080943082922508304) (lf 972878681561825336) (lf 7046750245)) (node (lf 15906463941) (lf 981897974504915022) (lf 15906463941) (lf 15906463941)) (node (lf 1135039063399416036) (lf 972885278027612228) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301739535) (lf 3309923) (lf 972878680487821348) (lf 5301739535)) (node (lf 1089971177395601554) (lf 12214255640) (lf 9003002018643323879512) (lf 1089971177395601554)) (node (lf 51132995625029) (lf 1004421473286946824) (lf 51132995625029) (lf 51132995625029)) (node (lf 136355885498596) (lf 120953259155548) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10470203524) (lf 100066497314840) (lf 7969876236634862157862) (lf 10470203524)) (node (lf 136902151184567) (lf 8855274910680699322396) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003407855819) (lf 1098959680724262932) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 6936804508817045258248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730829) (lf 107214598209590) (lf 107759119401008) (lf 121508719730829)) (node (lf 869299194305118368) (lf 14362001492) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1597603) (lf 972870984376451114) (lf 1597603) (lf 1597603)) (node (lf 17249018049) (lf 81369229459476) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 1062930883168501780) (lf 11208351879)) (node (lf 7046897673) (lf 105562780467216) (lf 9002983988851651575868) (lf 7046897673)) (node (lf 44535523139655) (lf 981902372551442516) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 990900776048754758) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 3277173) (lf 990899676335603748) (lf 44531361898509)) (node (lf 3825508373) (lf 100062001020952) (lf 3825508373) (lf 3825508373)) (node (lf 102762974726248130400632852) (lf 76972189679628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 7969624018563054534664) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054144109948558278664) (lf 878301993364799516) (lf 909820588183650346) (lf 84628054144109948558278664)) (node (lf 103916399583387) (lf 1080949679992766492) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 107758515421220) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 9002956938666584981512) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319067) (lf 1080969474624847936) (lf 972892974139195440) (lf 1319067)) (node (lf 1459212463387459588) (lf 16643981408) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 134156258156740) (lf 14965932080) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326221) (lf 765693303735009300) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 801722104512135188) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 136352529055828) (lf 7969876243231931924530) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 8855401025763917086774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1004423675128807474) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885902347) (lf 3342675) (lf 93465468026916) (lf 2885902347)) (node (lf 131403384971431) (lf 8043708236831480463376) (lf 1062957271447568452) (lf 131403384971431)) (node (lf 62128917192721) (lf 1117012562409160794) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 1098989367538040895) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 3441023) (lf 118754235842596) (lf 5570207763)) (node (lf 101717107859607) (lf 138546787287064) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 1098955282677751820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284696) (lf 74773770305544) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698111115) (lf 13826023502) (lf 97863514603568) (lf 14698111115)) (node (lf 68723839311901) (lf 105565330604086) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313305) (lf 6980100132) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105583) (lf 76972793561100) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3424565) (lf 7305793440084505690132) (lf 1089541)) (node (lf 3691372583) (lf 138551552344160) (lf 7748515317645549535288) (lf 3691372583)) (node (lf 12175328519691862294538) (lf 981890277923520576) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 1004418178241675324) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094170578948) (lf 3244381) (lf 846774590507466788) (lf 1206980094170578948)) (node (lf 7583703057) (lf 1116971880478933008) (lf 118754235842640) (lf 7583703057)) (node (lf 120410953375891) (lf 122604673695752) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 1062964968028889170) (lf 2007157) (lf 2007157))) (node (node (lf 1946361877) (lf 107212048072720) (lf 972868784883105830) (lf 1946361877)) (node (lf 3825655833) (lf 113260167282716) (lf 3825655833) (lf 3825655833)) (node (lf 16644776150) (lf 909808494965243924) (lf 16644776150) (lf 16644776150)) (node (lf 16846250203) (lf 882780298319101960) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186389) (lf 16913031292) (lf 103359462211632) (lf 103914386186389)) (node (lf 1564859) (lf 117660629778496) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 122606687223846) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 846753701128798220) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 1062930883168305172) (lf 13221666949)) (node (lf 3825524745) (lf 6862891436130552741904) (lf 1062950674377801784) (lf 3825524745)) (node (lf 15906463885) (lf 1135020364117213262) (lf 15906463885) (lf 15906463885)) (node (lf 7449960527) (lf 107759119622212) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956875) (lf 3178861) (lf 1098979471933243428) (lf 9731956875)) (node (lf 3825623077) (lf 688152) (lf 3825623077) (lf 3825623077)) (node (lf 46734814781461) (lf 74773770788872) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 1098999263142862940) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838921751) (lf 10939432984) (lf 91266445082662) (lf 5838921751)) (node (lf 136352328261814) (lf 8043645193033766928412) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 105014769303588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 846751503716155400) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615939724) (lf 1080963977066709046) (lf 108858631045168) (lf 8117414157133615939724)) (node (lf 1153027620231119008) (lf 16643981396) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852597349) (lf 105015708942384) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 81370840072212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 801731996492808228) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 119856431841296) (lf 8117459212916736180292) (lf 10994736881380117200906)) (node (lf 61028197556295) (lf 1135024762163740756) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722695761) (lf 1062958370959122502) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398537) (lf 3408249) (lf 108857020432420) (lf 44533509398537)) (node (lf 7852236837) (lf 105558753935384) (lf 7852236837) (lf 7852236837)) (node (lf 65426915254355) (lf 1004406080392364044) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528306077753) (lf 666607514862911496) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107194376) (lf 107212853379100) (lf 990885382684278826) (lf 84628054252200188107194376)) (node (lf 138001260109995) (lf 8855401011470265925660) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492372788973043740) (lf 111063492804644) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345131196) (lf 9003001974662858768392) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826977) (lf 963883583041880142) (lf 118754235842608) (lf 1826977)) (node (lf 1876165) (lf 138555109113976) (lf 1876165) (lf 1876165)) (node (lf 7047274535) (lf 122610311200816) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 828743699055116308) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 7453313349478921994260) (lf 1335429)) (node (lf 10805813393) (lf 117660831187030) (lf 97863514849330) (lf 10805813393)) (node (lf 14564237449) (lf 864793388674187322) (lf 14564237449) (lf 14564237449)) (node (lf 7181262891) (lf 1099000916571226162) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 3408215) (lf 103358119936036) (lf 10403029131)) (node (lf 1071961176664260774) (lf 9298086833846011674640) (lf 9002956972751445442630) (lf 1071961176664260774)) (node (lf 12396716473473078771728) (lf 105013293342740) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 122610042732624) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 117660831105059) (lf 1098999263142838308) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 119853210615832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 860278798225293332) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410180837560) (lf 6567788562548890320904) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 33537051025421) (lf 14362894422) (lf 882806686598234160) (lf 33537051025421)) (node (lf 139100906021021) (lf 131953610063926) (lf 139100906021021) (lf 139100906021021)) (node (lf 106389051217826615441096736) (lf 134153237332004) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056431) (lf 765688905688498188) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 8117450179329202356244) (lf 4630585349)) (node (lf 819750800901554310) (lf 702640708586242064) (lf 9002893914660080746552) (lf 819750800901554310)) (node (lf 13893197963) (lf 1135012667535818816) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441600868452) (lf 1099000917242314812) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537246859) (lf 3408225) (lf 972875381952888868) (lf 10537246859)) (node (lf 3959873587) (lf 10469212184) (lf 134148204068944) (lf 3959873587)) (node (lf 981902380672499858) (lf 882780300131205128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131093) (lf 990910671653404760) (lf 8121131093) (lf 8121131093))) (node (node (lf 5704458261) (lf 107212048171024) (lf 6936777503711955402790) (lf 5704458261)) (node (lf 8120705081) (lf 10469769244) (lf 8120705081) (lf 8120705081)) (node (lf 51133398278171) (lf 972858889748545556) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 990866690986606600) (lf 2072701) (lf 2072701))) (node (node (lf 88521223348365) (lf 963877534318641198) (lf 1062952873400696880) (lf 88521223348365)) (node (lf 35738222010417) (lf 136352327729216) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 91266445205542) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 747678904554389524) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 945837292588253204) (lf 4764852231)) (node (lf 3288637449) (lf 7895909104260166680592) (lf 990895278289190972) (lf 3288637449)) (node (lf 15906611341) (lf 981897974907617358) (lf 15906611341) (lf 15906611341)) (node (lf 16175194319) (lf 1098986069003329604) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3342701) (lf 972880879511109668) (lf 11745222795)) (node (lf 4094058517) (lf 16107044888) (lf 4094058517) (lf 4094058517)) (node (lf 51133264076821) (lf 1098953083654234120) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 134153237332072) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 119859854393368) (lf 9002983976757023670310) (lf 14429642887)) (node (lf 32439015923739) (lf 927827290783072284) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 14965669924) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067049149) (lf 9002893888271801679880) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270359) (lf 927848738104918074) (lf 111057654333488) (lf 270359)) (node (lf 614467) (lf 131955757547606) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 107758515421232) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 6936723450620822208532) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1677860873) (lf 3457359) (lf 909818389160312868) (lf 1677860873)) (node (lf 837765199679471754) (lf 138548129792016) (lf 9002920942854914785348) (lf 837765199679471754)) (node (lf 131405532717255) (lf 1135026961187029076) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084153393) (lf 1099000917913403462) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 82209907429036952849072136) (lf 3539321) (lf 972888576092618788) (lf 82209907429036952849072136)) (node (lf 11363716799950966112276) (lf 1116998268757737496) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 103367511432038939215151174) (lf 909804096918732812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950943288) (lf 7969660047360073564168) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959644179) (lf 1080971123422527516) (lf 7969822195638356869162) (lf 3959644179)) (node (lf 9224227824150620029082) (lf 1134992876326617116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 6375997476) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872510601273245884) (lf 666609713886167052) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1237135) (lf 1080977171206242382) (lf 1062970465587003440) (lf 1237135)) (node (lf 47834057990151) (lf 927837187193028654) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 129749620613168) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 909808493555744788) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 81370840170516) (lf 90117)) (node (lf 1318945) (lf 117660831105108) (lf 6936804531906789441586) (lf 1318945)) (node (lf 12027736550504384708614) (lf 837769592691966006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121032807) (lf 1004406082942500914) (lf 8121032807) (lf 8121032807))) (node (node (lf 1138699) (lf 3244369) (lf 91266444738596) (lf 1138699)) (node (lf 1433647) (lf 864770298930003984) (lf 8117513256112264724548) (lf 1433647)) (node (lf 999912930287337614) (lf 1135039055815114836) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 1004421477716131914) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724123619464) (lf 3416479) (lf 129749620490276) (lf 79724123619464)) (node (lf 93694038668630720082395158) (lf 1117005965339246616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 972854491702034444) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 801715503818375176) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361555) (lf 13087653934) (lf 9003001993354556440618) (lf 10537361555)) (node (lf 35738222026781) (lf 113261375242286) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 118760074313764) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 747674506507878412) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597575) (lf 3440943) (lf 828743702276407316) (lf 1597575)) (node (lf 319523) (lf 1080983770423492698) (lf 972875383026942002) (lf 319523)) (node (lf 14497120392) (lf 1135009369001033786) (lf 14497120392) (lf 14497120392)) (node (lf 16040943819) (lf 1004418177973239864) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3211609) (lf 115454224236580) (lf 13624369291)) (node (lf 3288719377) (lf 1134986279256752144) (lf 9002956974950468698186) (lf 3288719377)) (node (lf 63228026216531) (lf 1004379691844468744) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 134155384815696) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 878297594512916496) (lf 801731996492890150) (lf 14161207443)) (node (lf 4362543159) (lf 138546787385368) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882073) (lf 1004400583371014164) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255135803) (lf 8117315064743311228936) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 1597536) (lf 972878680487821360) (lf 51131384569869)) (node (lf 138551150198940) (lf 119859250413626) (lf 138551150198940) (lf 138551150198940)) (node (lf 876647) (lf 1004400584578973734) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 76971183046668) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 7748542319452104507412) (lf 4630683653)) (node (lf 3288653861) (lf 963849490866044944) (lf 101162049732664) (lf 3288653861)) (node (lf 129207314768011) (lf 1135012667535917120) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175177957) (lf 122608700489796) (lf 16175177957) (lf 16175177957))) (node (node (lf 702640716170477700) (lf 3539297) (lf 846777889042399268) (lf 702640716170477700)) (node (lf 133603213598867) (lf 85768349646872) (lf 1098993765584797778) (lf 133603213598867)) (node (lf 48933972369477) (lf 122604673957896) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982863588) (lf 1062972122102333528) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10470203538) (lf 1335320) (lf 846767996390572070) (lf 10470203538)) (node (lf 8120705081) (lf 783712103512260636) (lf 8120705081) (lf 8120705081)) (node (lf 121510733439179) (lf 122605479460884) (lf 121510733439179) (lf 121510733439179)) (node (lf 68726792364093) (lf 801715505831755784) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386137229) (lf 878304194132918326) (lf 945863679390810160) (lf 103914386137229)) (node (lf 96718788228421268019740704) (lf 131955220676686) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925283) (lf 122606955397162) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 882786895388770324) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 9002983966861419020308) (lf 10134560903)) (node (lf 3825606665) (lf 95667175669776) (lf 9002956967253887303740) (lf 3825606665)) (node (lf 1062970471896088716) (lf 1135020364117311566) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911023) (lf 1004418178912763974) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 107757508788260) (lf 7600842263877932630150)) (node (lf 4094107685) (lf 864791188308672536) (lf 4094107685) (lf 4094107685)) (node (lf 51132995510293) (lf 76972189581324) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 5460866824533992112136) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 10940022812) (lf 828755793683021866) (lf 31337759285257)) (node (lf 103916399648939) (lf 963856087936303132) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 105015977410596) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653501) (lf 74773770665992) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 188431) (lf 1080966176089964602) (lf 6979977264) (lf 188431)) (node (lf 1728707) (lf 136354072559706) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 122609103093808) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 8117315071340380995604) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 90119) (lf 3522845) (lf 7305712375291212873748) (lf 90119)) (node (lf 6509830173) (lf 10939531348) (lf 7969840214434912895026) (lf 6509830173)) (node (lf 15503909063) (lf 9150449851752004452406) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044900) (lf 122607492530226) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033271307) (lf 3195219) (lf 846770192460890148) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 8855301925681393827856) (lf 9002983993249698086980) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 1117010363385905238) (lf 62128917192783) (lf 62128917192783)) (node (lf 17181843694) (lf 122609103339594) (lf 17181843694) (lf 17181843694))) (node (node (lf 1204243) (lf 3359103) (lf 115455700910116) (lf 1204243)) (node (lf 101717107957927) (lf 6443139096) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 76972794044428) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 74772159692808) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627475) (lf 12886237248) (lf 97861903990832) (lf 12550627475)) (node (lf 68723570860061) (lf 131953073193006) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 120952655151140) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 846753699786424332) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335443) (lf 3326257) (lf 7969840197942238478356) (lf 1335443)) (node (lf 1400995) (lf 136350381572192) (lf 1098976173398753330) (lf 1400995)) (node (lf 12175328519692063694914) (lf 8855365002464456196160) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772246187) (lf 1099000916973879352) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 3391835) (lf 129749620228132) (lf 9887580933094851559428)) (node (lf 62125695688721) (lf 8855419019271705673744) (lf 972892974139195472) (lf 62125695688721)) (node (lf 102158438002440724053245970) (lf 1004393985495842824) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 878304191582781456) (lf 891803990382477350) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 100066027552796) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769369) (lf 882786897200971796) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980598971) (lf 801715503818473480) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663780156267462668) (lf 16644333688) (lf 1098979471933243440) (lf 85837127663780156267462668)) (node (lf 516151) (lf 138550948364346) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1004410480183771174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1098955282677366796) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 972858889278717972) (lf 13221568645)) (node (lf 3825606695) (lf 1134986279256260624) (lf 9002983986652628320312) (lf 3825606695)) (node (lf 13624713357) (lf 113256140800078) (lf 13624713357) (lf 13624713357)) (node (lf 1957999) (lf 1004421477313478724) (lf 1957999) (lf 1957999))) (node (node (lf 5301723147) (lf 3342691) (lf 990893079265738788) (lf 5301723147)) (node (lf 1089973376418857106) (lf 12482723864) (lf 1062968266563846232) (lf 1089973376418857106)) (node (lf 64327672045651) (lf 990866691188293640) (lf 64327672045651) (lf 64327672045651)) (node (lf 138554908754148) (lf 122610311299164) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1237015) (lf 107214597963800) (lf 882796793409601574) (lf 1237015)) (node (lf 12886417590) (lf 9297996768450533867548) (lf 12886417590) (lf 12886417590)) (node (lf 120410684874907) (lf 1099000914557960212) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 828737103596027912) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6936696433977169445004) (lf 963877534855512118) (lf 1098986069003108400) (lf 6936696433977169445004)) (node (lf 1153027620231151800) (lf 14630469716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 990885382885965866) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 945837291111481364) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 1098959680724336660) (lf 13355835527)) (node (lf 1400875) (lf 113259361976336) (lf 9003002003250161090620) (lf 1400875)) (node (lf 61028331806795) (lf 117654187327572) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129856946281) (lf 1004423676470984774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175837705) (lf 3309941) (lf 107759119400996) (lf 26939175837705)) (node (lf 7852204069) (lf 1116992771199516696) (lf 7852204069) (lf 7852204069)) (node (lf 102762974726248130400518164) (lf 122604942131212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577650871) (lf 8117197971152999383048) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054252200188107210772) (lf 878304192388087836) (lf 93463857463338) (lf 84628054252200188107210772)) (node (lf 138001394393259) (lf 1116978477548601372) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556701) (lf 122608700391460) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 8117540244724680163336) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319063) (lf 1135012670153392192) (lf 990907372917112880) (lf 1319063)) (node (lf 1459221259480481796) (lf 16912449632) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1892455) (lf 115455096930352) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 6789167512429386874900) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 9002812830075578630164) (lf 1106053)) (node (lf 4362346513) (lf 138551552344148) (lf 9002893911361545863218) (lf 4362346513)) (node (lf 14564253893) (lf 981884780768084022) (lf 14564253893) (lf 14564253893)) (node (lf 7449960523) (lf 105015306682418) (lf 7449960523) (lf 7449960523))) (node (node (lf 5033385995) (lf 3391829) (lf 1062942977795899428) (lf 5033385995)) (node (lf 131403384971407) (lf 927820694518611984) (lf 1098986069003403332) (lf 131403384971407)) (node (lf 1513271053890756686) (lf 1135026961187078234) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852679219) (lf 1098989367538212938) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570224147) (lf 3506559) (lf 1062968266563715108) (lf 5570224147)) (node (lf 135802102669479) (lf 117654187327512) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 1099000914021089292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284664) (lf 1062924286098178056) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698373275) (lf 1335380) (lf 1062947375842476080) (lf 14698373275)) (node (lf 8389107741) (lf 12214501430) (lf 8389107741) (lf 8389107741)) (node (lf 70925010313297) (lf 14966128676) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105567) (lf 1098955282677268492) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3359031) (lf 882786896194338836) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1117024662070427760) (lf 7969876246530466807864) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 105559559405632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639371844329750628) (lf 1004421476776607804) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1206980094371930116) (lf 3277149) (lf 882803388063301668) (lf 1206980094371930116)) (node (lf 62126769446929) (lf 1134986279256850448) (lf 1062968266563715152) (lf 62126769446929)) (node (lf 133605092909203) (lf 1004400582565707784) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 1062972121699680338) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 963877532305375248) (lf 91266444820518) (lf 46731190542357)) (node (lf 66524279136281) (lf 10469670940) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 1004413777510744084) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 74772159791112) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 878301994572759086) (lf 972880879511109680) (lf 121506572230805)) (node (lf 1564855) (lf 119859653066816) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 1004418176765280294) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 972854491232206860) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 882786900221427845) (lf 3547567) (lf 1098959680724140052) (lf 882786900221427845)) (node (lf 7046897703) (lf 7084252365015470014480) (lf 882808886426894396) (lf 7046897703)) (node (lf 15906611397) (lf 8043744299713359953998) (lf 15906611397) (lf 15906611397)) (node (lf 7449731119) (lf 122608700686404) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3195245) (lf 882808885621522468) (lf 9731956871)) (node (lf 3825623061) (lf 14362001432) (lf 3825623061) (lf 3825623061)) (node (lf 64327135158293) (lf 122604674154504) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 1099000919389798492) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 13086916632) (lf 945847188192903206) (lf 12282159251)) (node (lf 16644571321) (lf 864776896805077020) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029609626) (lf 122606955348004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 9002857859474782650376) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414155484147122316) (lf 1080971125167358006) (lf 1098987168514752560) (lf 8117414155484147122316)) (node (lf 1597507) (lf 16912449620) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 122607894986800) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 1098959680723779604) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3293515) (lf 828753594659684388) (lf 1122313)) (node (lf 102816082649227) (lf 9664462864) (lf 9002902928456405270596) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 119853210615892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695729) (lf 1062972120894373958) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44533509529617) (lf 3424633) (lf 972886377069330468) (lf 44533509529617)) (node (lf 7852236821) (lf 963875879145439256) (lf 7852236821) (lf 7852236821)) (node (lf 65426781003847) (lf 882782499154460684) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528305946681) (lf 6567707497755597504520) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 963877533110681628) (lf 93465468076074) (lf 1269787)) (node (lf 138001260044443) (lf 981870487116922908) (lf 138001260044443) (lf 138001260044443)) (node (lf 12839492374438441811996) (lf 111057050353700) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513900345000124) (lf 1062924286098735112) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269911) (lf 981897981551394894) (lf 1062968266563715120) (lf 1269911)) (node (lf 1613957) (lf 7600923345159537033262) (lf 1613957) (lf 1613957)) (node (lf 7449927751) (lf 12818645040) (lf 7449927751) (lf 7449927751)) (node (lf 3227925) (lf 846758097833033748) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 828743700665794580) (lf 1597573)) (node (lf 12953329821) (lf 1080981571400237142) (lf 1062947375842721842) (lf 12953329821)) (node (lf 14497136836) (lf 864793389479493690) (lf 14497136836) (lf 14497136836)) (node (lf 16040960235) (lf 1004406083345154104) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3424599) (lf 107756703318052) (lf 11476770955)) (node (lf 1071961176664260750) (lf 963849490866536464) (lf 9003002008747719229510) (lf 1071961176664260750)) (node (lf 1513271053890756624) (lf 14965792804) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111830139851395719213236274) (lf 122610311200848) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10403094675) (lf 107212047581200) (lf 129749620686884) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1080983764853276696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 1004393986301149204) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 6789149491433807593480) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069837) (lf 14631067738) (lf 891813885987192880) (lf 51129237069837)) (node (lf 139101174472861) (lf 136351656640566) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471084095537184) (lf 134148203995172) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056415) (lf 801717702841729036) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 882786897804951572) (lf 1409392645)) (node (lf 1035927981531652258) (lf 9663873040) (lf 7969903268128231079992) (lf 1035927981531652258)) (node (lf 15772377291) (lf 963875879816708160) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091627) (lf 891820484734795844) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720901) (lf 3440993) (lf 990889780730806308) (lf 86321394720901)) (node (lf 7718002739) (lf 783712100156669976) (lf 8117540285406610391122) (lf 7718002739)) (node (lf 1089988771729391762) (lf 891787499385962504) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389566549) (lf 1004423677678944344) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704491029) (lf 1080953530431176720) (lf 801732000116785190) (lf 5704491029)) (node (lf 466969) (lf 131951865233436) (lf 466969) (lf 466969)) (node (lf 67626072694859) (lf 1004421474092253204) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084797) (lf 74773770403848) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 103914654638229) (lf 981891932828155950) (lf 1098981670956531760) (lf 103914654638229)) (node (lf 96716463925156082222497824) (lf 138551351017536) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892547) (lf 122606687420454) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 81367081975828) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 9002956945263654748180) (lf 4764917767)) (node (lf 7046832165) (lf 8043483056850111528976) (lf 103361072988220) (lf 7046832165)) (node (lf 129757137682628) (lf 8855419053356566134862) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194287) (lf 1099000917779185732) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 3285391) (lf 990895278289027108) (lf 13892706443)) (node (lf 7852236851) (lf 16643981336) (lf 7852236851) (lf 7852236851)) (node (lf 64327403610181) (lf 1098953083654496264) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130803) (lf 134148204068959) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 13087014936) (lf 990883184466690086) (lf 14429905047)) (node (lf 67623924949035) (lf 7896134290838605381660) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 105015306240036) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 9002902895471056437256) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778273) (lf 107214866645050) (lf 1098989367538040880) (lf 778273)) (node (lf 680003) (lf 136353804124246) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 122608700391472) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 7231871355800711905300) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 3490127) (lf 91264834125860) (lf 9739988966106397196292)) (node (lf 1053944579064422562) (lf 7084333429808762830864) (lf 945863679390908484) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 131948912312404) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 122609103142986) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79724190736521) (lf 3187075) (lf 111057654333476) (lf 79724190736521)) (node (lf 11363716799950965997588) (lf 113255335444504) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 103366625961301253300994070) (lf 1004413776973873164) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950812216) (lf 666607518621007880) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959644171) (lf 1116999920441557020) (lf 828755796904312874) (lf 3959644171)) (node (lf 9224227824150619963546) (lf 9298239962830412316700) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 14965932068) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 6789068428839538032652) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 1080977173353726030) (lf 1098999263142838320) (lf 1826967)) (node (lf 56630687883271) (lf 95663954755630) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 134153237332016) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 81369229557780) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 1098959680723877908) (lf 155653)) (node (lf 2214830105) (lf 119852807913507) (lf 7969822200036403380274) (lf 2214830105)) (node (lf 14430101703) (lf 7600923349557583544374) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642341) (lf 1004410480989077554) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1006739467) (lf 3293521) (lf 1062940778772611108) (lf 1006739467)) (node (lf 26941189349415) (lf 7896071233846752313360) (lf 945863680867319876) (lf 26941189349415)) (node (lf 1071978770998050958) (lf 981902372954128470) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541484) (lf 990902975072010314) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170764) (lf 3441021) (lf 134148203872292) (lf 87970662170764)) (node (lf 93696104730989123407855654) (lf 1135020364117164056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1004421473555382284) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 828737101985251336) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361547) (lf 12215148598) (lf 828760191729549360) (lf 10537361547)) (node (lf 68723839311931) (lf 11677630510) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 118753631862820) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 76969035464716) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1204363) (lf 3457327) (lf 8707691946493453205524) (lf 1204363)) (node (lf 352291) (lf 1135026965952036954) (lf 9002983983354093436978) (lf 352291)) (node (lf 1663051) (lf 9298239979323086733370) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1004421476508172344) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3227993) (lf 118753161773092) (lf 13624500363)) (node (lf 7583703087) (lf 963849491537641488) (lf 8117540281008563880010) (lf 7583703087)) (node (lf 50033618214931) (lf 1004384089891045384) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 972892974609006674) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 819744752043212816) (lf 828753594659766310) (lf 12013756563)) (node (lf 466999) (lf 1117024657037197336) (lf 466999) (lf 466999)) (node (lf 66526963769429) (lf 828743701672427540) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599027) (lf 747672311913824264) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 16107462768) (lf 990893079265738800) (lf 85837127537679366701088780)) (node (lf 138551351550108) (lf 12483035194) (lf 138551351550108) (lf 138551351550108)) (node (lf 942183) (lf 860288695038050342) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 972854491231944716) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 7969903248337021779988) (lf 4630814725)) (node (lf 3825524773) (lf 981863889643962384) (lf 1062950674377605176) (lf 3825524773)) (node (lf 8634058124478159274122) (lf 9298239982621621616704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 945863680263340100) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 3162467) (lf 882806686598234148) (lf 1171471)) (node (lf 837769598262853778) (lf 1080949679992307736) (lf 990910672257384536) (lf 837769598262853778)) (node (lf 64327403610195) (lf 1004418174752014344) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135043461982863588) (lf 1098997064119607384) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10000416900) (lf 1597464) (lf 9002857875967457067046) (lf 10000416900)) (node (lf 66524816023577) (lf 7084387479601361141788) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139091) (lf 1062930883168428052) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419804) (lf 801715507442368520) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572181645) (lf 927848737836482614) (lf 972885277557686320) (lf 121506572181645)) (node (lf 106115557171361) (lf 136353267253326) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990851) (lf 1004403883382341674) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 891794094777729044) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 990873288862040084) (lf 11208302727)) (node (lf 7046897713) (lf 100065222246416) (lf 8117540273311982485564) (lf 7046897713)) (node (lf 129757137633420) (lf 9150666037728258162766) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040714415) (lf 972886377539240006) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 3539313) (lf 945863679390810148) (lf 1187857)) (node (lf 4094107669) (lf 100061195714584) (lf 4094107669) (lf 4094107669)) (node (lf 64327672045589) (lf 122604942032908) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 630578717038575624) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945329673) (lf 13087506460) (lf 846770192460939306) (lf 48929945329673)) (node (lf 103916399648923) (lf 981870486714220572) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057749) (lf 122608163455012) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224522429) (lf 1062924286098538504) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778263) (lf 1080971125435793466) (lf 129749620490288) (lf 778263)) (node (lf 1613893) (lf 138553095848026) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 12818448432) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 747678908983590932) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 801722102901522452) (lf 155655)) (node (lf 2214797329) (lf 13087014996) (lf 8117414167024857743410) (lf 2214797329)) (node (lf 14430036103) (lf 100062001266742) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 1004418177570586674) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3227987) (lf 93463857414180) (lf 2885804043)) (node (lf 91277957943850287122137102) (lf 927820693713305616) (lf 990899677141106756) (lf 91277957943850287122137102)) (node (lf 53331750412305) (lf 1135024762163822678) (lf 53331750412305) (lf 53331750412305)) (node (lf 17181843692) (lf 1062960569982378058) (lf 17181843692) (lf 17181843692))) (node (node (lf 1812111379) (lf 3383707) (lf 1098993765584617508) (lf 1812111379)) (node (lf 101717107957911) (lf 131948912214040) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 122604942589964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 972852292208590856) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698111123) (lf 13087801408) (lf 972875381952888880) (lf 14698111123)) (node (lf 4362575901) (lf 136351119769646) (lf 4362575901) (lf 4362575901)) (node (lf 1827023) (lf 122610311200804) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 76971182948364) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3375413) (lf 846758100785922068) (lf 1597587)) (node (lf 1466531) (lf 136352529055840) (lf 846777891995222072) (lf 1466531)) (node (lf 12175256455500754599946) (lf 9298086860234290741312) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224444023324234301610) (lf 1004410481660166204) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1206973497100812292) (lf 3490139) (lf 134148203610148) (lf 1206973497100812292)) (node (lf 4362477585) (lf 9298140877041540218896) (lf 1098993765584617552) (lf 4362477585)) (node (lf 102158438020455122562727954) (lf 105012487651336) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 115455701016658) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 927831143100301328) (lf 909818389160394790) (lf 1220629)) (node (lf 35737953558553) (lf 102265050841116) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691900407449987498068) (lf 1004410478975811604) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846315739) (lf 828737101985349640) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736230924) (lf 16644595832) (lf 891816085010481200) (lf 85837127663781805736230924)) (node (lf 516143) (lf 113262583201856) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1004411579695415334) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 7969822179145682452492) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 990873288056635412) (lf 10000375941)) (node (lf 3288653833) (lf 85771570872336) (lf 990893080071340088) (lf 3288653833)) (node (lf 15906611403) (lf 1080977167783460942) (lf 15906611403) (lf 15906611403)) (node (lf 7584211023) (lf 990899676537126980) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723143) (lf 3211625) (lf 101162049536036) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 12885426200) (lf 1098997064119681112) (lf 8929061901273685835922)) (node (lf 51132995624981) (lf 1004423672310235144) (lf 51132995624981) (lf 51132995624981)) (node (lf 138555110105316) (lf 1062970465587028060) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3691192343) (lf 107214866432024) (lf 9002893904764476096550) (lf 3691192343)) (node (lf 136352328261814) (lf 7600923335263932383260) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675210) (lf 105014500835364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 828737105206640648) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117288054694580748428) (lf 981891933365026870) (lf 945864778902454320) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 786516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 122606955855914) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281792) (lf 972858889278357524) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11208417415) (lf 3195211) (lf 765703198936973348) (lf 11208417415)) (node (lf 10994736881380318601250) (lf 9664364560) (lf 1062952873401057340) (lf 10994736881380318601250)) (node (lf 61028331806791) (lf 1080981565829988436) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856913489) (lf 108858631249990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361882121) (lf 3252619) (lf 1062957271447273508) (lf 44531361882121)) (node (lf 7852204053) (lf 102260219002904) (lf 7852204053) (lf 7852204053)) (node (lf 1761367) (lf 1004400582834143244) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 630578721601978376) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252196339615170568) (lf 864780749122306076) (lf 945849385739485226) (lf 84628054252196339615170568)) (node (lf 138001394393243) (lf 1134992876326518812) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861204) (lf 108858027065380) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104127525053) (lf 972852293282758664) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319055) (lf 113255335444515) (lf 1098993765584617520) (lf 1319055)) (node (lf 11953940565910645915652) (lf 136355548954736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 122609640030256) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 6936741465019331723284) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 6936804515414115024916) (lf 1138821)) (node (lf 6509830161) (lf 981902379597906006) (lf 9002902918560800620594) (lf 6509830161)) (node (lf 13356277897) (lf 9298140897932261146678) (lf 13356277897) (lf 13356277897)) (node (lf 7449960491) (lf 122607492726834) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033517067) (lf 3424597) (lf 97859890708516) (lf 5033517067)) (node (lf 131403384938639) (lf 8855364976076177129488) (lf 9002920943954426413126) (lf 131403384938639)) (node (lf 1513262256791076880) (lf 1117024657037197408) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986896979) (lf 1099000918181838922) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570256915) (lf 3539327) (lf 1098997064119549988) (lf 5570256915)) (node (lf 100617327796375) (lf 1080981565829988376) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 105013292859412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521802424) (lf 1098953083654012936) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8043618171440365453450) (lf 1597524) (lf 1098976173398310960) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 117659958689846) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555735073) (lf 129755190755364) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105535) (lf 747674507178983436) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 7748515297854340235284) (lf 1409359877)) (node (lf 100617059360903) (lf 1135039060579942512) (lf 8117450199120411656248) (lf 100617059360903)) (node (lf 14698537163) (lf 1080969471202066496) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441600868458) (lf 122608163815484) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 86321394720907) (lf 3318163) (lf 891810587452260388) (lf 86321394720907)) (node (lf 11216124835161333678096) (lf 9150666003643397701648) (lf 1098997064119550032) (lf 11216124835161333678096)) (node (lf 133605361344659) (lf 1004403881100640264) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389599349) (lf 1098993765584724050) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677893637) (lf 981891930814890000) (lf 1062940778772693030) (lf 1677893637)) (node (lf 532537) (lf 117658213859356) (lf 532537) (lf 532537)) (node (lf 51133398278219) (lf 122605479264276) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 945830694041813000) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186381) (lf 927848737299611694) (lf 990895278289027120) (lf 103914386186381)) (node (lf 1564847) (lf 12885688384) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1004421475300212774) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 990868890010124300) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3178821) (lf 7969939277134040809492) (lf 1105927)) (node (lf 7046750217) (lf 7600761199080276983824) (lf 7969876248729490063420) (lf 7046750217)) (node (lf 14832672909) (lf 963883576398102606) (lf 14832672909) (lf 14832672909)) (node (lf 16175194347) (lf 1062957271447494724) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 3244397) (lf 909830483788398628) (lf 11745239183)) (node (lf 7852204083) (lf 14630469656) (lf 7852204083) (lf 7852204083)) (node (lf 51133264076869) (lf 1062924286098661384) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 129749620686943) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 117658683621400) (lf 9002956955159259398182) (lf 14429642899)) (node (lf 1531963) (lf 8855301932278463594524) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 12818186276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180253) (lf 7748515291257270468616) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117414157133615890572) (lf 1135007172595253302) (lf 111056043720752) (lf 8117414157133615890572)) (node (lf 565315) (lf 119861129461846) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 103360468844592) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 6272640663966070390804) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271623) (lf 3342667) (lf 846767993437601828) (lf 13745036271623)) (node (lf 129205167055019) (lf 131951059927056) (lf 909834882237677636) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 1080983764853276756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084186193) (lf 1098987168514752575) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 108858631045156) (lf 82209907356971112272592904)) (node (lf 7852040213) (lf 105559559241752) (lf 7852040213) (lf 7852040213)) (node (lf 47834326425623) (lf 891789698409218060) (lf 47834326425623) (lf 47834326425623)) (node (lf 66527500640313) (lf 6789068426640514777096) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959660571) (lf 981891931620196380) (lf 1098971775351783466) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 9298140883638609985564) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 122609103093796) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513899808129212) (lf 1098953083654569992) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269903) (lf 113260637192270) (lf 1098997064119550000) (lf 1269903)) (node (lf 1630279) (lf 864786791604420654) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 6980100144) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 882786895388868628) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 7748461254658811691028) (lf 1138823)) (node (lf 12953329809) (lf 1135024766928781398) (lf 1098976173398556722) (lf 12953329809)) (node (lf 118760544960648) (lf 8855301948771138011194) (lf 118760544960648) (lf 118760544960648)) (node (lf 16846266603) (lf 1004410481391730744) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 3490135) (lf 108856349163556) (lf 13624254603)) (node (lf 1071961176664227982) (lf 981863889644453904) (lf 945866977925791818) (lf 1071961176664227982)) (node (lf 1728595) (lf 122609103093823) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 6980100176) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 878287698908119056) (lf 134148204068900) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1135026961187029016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 765693306889125908) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389615707) (lf 6936723444023752441864) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 14631329882) (lf 909828284765110320) (lf 33537050976269)) (node (lf 105565801365660) (lf 138550679928886) (lf 105565801365660) (lf 105565801365660)) (node (lf 106390194929471084095471648) (lf 134155384815652) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056383) (lf 828739301008605196) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 9002893894868871446548) (lf 2483134469)) (node (lf 1035923583015338118) (lf 864770297587499024) (lf 909828286778523704) (lf 1035923583015338118)) (node (lf 14698504331) (lf 981890278326222912) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 1004411581708681284) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731940485) (lf 3473761) (lf 97863514603556) (lf 9731940485)) (node (lf 102816619585683) (lf 864776894657298456) (lf 9002984000946279481426) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 1004411577682149384) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389332) (lf 118754235899992) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980732527781374738436) (lf 1080971122617221136) (lf 9002812839971183280166) (lf 83418980732527781374738436)) (node (lf 991289) (lf 136349911810076) (lf 991289) (lf 991289)) (node (lf 50033349713947) (lf 990873288258060308) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366109) (lf 1062924286098276360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682645) (lf 107214061436974) (lf 891820483057057840) (lf 121506840682645)) (node (lf 96718788228421268288241712) (lf 13825114190) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 1062972118746890278) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 801722100888141844) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 8117540251321749930004) (lf 4765048839)) (node (lf 3825508361) (lf 702640713149677584) (lf 1062952873400860732) (lf 3825508361)) (node (lf 120959836651660) (lf 9298140911126400680014) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943823) (lf 909835982755938374) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3375473) (lf 103361072824356) (lf 11745222791)) (node (lf 3422855189) (lf 16912449560) (lf 3422855189) (lf 3422855189)) (node (lf 48933972254741) (lf 1099000913752653832) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 134155384815720) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 131952334995480) (lf 1062940778773151782) (lf 963870385950048390)) (node (lf 94905178124558541550665770) (lf 8043708243428550230044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555816989) (lf 122607492284452) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 9002920909869565952008) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221207) (lf 963877535123947578) (lf 115454224498736) (lf 221207)) (node (lf 1614019) (lf 138552827412566) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 108858027065392) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 7453232284685629177876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907719) (lf 3539279) (lf 945847186716147748) (lf 9731907719)) (node (lf 1053937981793255562) (lf 7084369458605781860368) (lf 107759119499332) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 136347495694420) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991999184976) (lf 945866978798223434) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 88520417976457) (lf 3219847) (lf 118753162035236) (lf 88520417976457)) (node (lf 1499191) (lf 963883575726948376) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 122604942393356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 9002677715489687502856) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107127819) (lf 1134996726765027356) (lf 1062942977796210730) (lf 6107127819)) (node (lf 9224227823600260169882) (lf 100067235512366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553297944732) (lf 115461539381284) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056887) (lf 7231790286609372577804) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 1135020368882270286) (lf 129749620686896) (lf 1564815)) (node (lf 12027736550504854511682) (lf 1080959575597416494) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 134148203995184) (lf 16577781927) (lf 16577781927)) (node (lf 3473689) (lf 945837291111579668) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 6936777493816350752788) (lf 286725)) (node (lf 2214830097) (lf 119859854393428) (lf 9002839868166017318962) (lf 2214830097)) (node (lf 15503843527) (lf 864791189650931766) (lf 15503843527) (lf 15503843527)) (node (lf 8121032805) (lf 1004411580500721714) (lf 8121032805) (lf 8121032805))) (node (node (lf 1812045835) (lf 3342673) (lf 1098969576328445988) (lf 1812045835)) (node (lf 25841409253391) (lf 8043645186436697161744) (lf 9002956971651933814852) (lf 25841409253391)) (node (lf 1071978770998018190) (lf 9150566962934502342742) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175186156) (lf 1004423676739420234) (lf 16175186156) (lf 16175186156))) (node (node (lf 87970662170760) (lf 3506557) (lf 972892974139195428) (lf 87970662170760)) (node (lf 93696104730989123407855638) (lf 117653516222488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 990868890211549196) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 846751500763168776) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550643867) (lf 13087719478) (lf 846774590507466800) (lf 12550643867)) (node (lf 4094124061) (lf 117659421818926) (lf 4094124061) (lf 4094124061)) (node (lf 778319) (lf 122610042732580) (lf 778319) (lf 778319)) (node (lf 974943) (lf 801717702841630732) (lf 974943) (lf 974943)))) (node (node (node (lf 1335435) (lf 3522863) (lf 9002839851673342902292) (lf 1335435)) (node (lf 417827) (lf 131952334995552) (lf 9003001997752602951730) (lf 417827)) (node (lf 58829979639883) (lf 927847081992372288) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250187) (lf 122607895380024) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 120952453464100) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 8855401004873196158992) (lf 9002983996548232970314) (lf 35737416622097)) (node (lf 102158438020456222141603906) (lf 105012487553032) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 1004421478253002834) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 878301992559493136) (lf 846767993437683750) (lf 14161240211)) (node (lf 3825655833) (lf 1135039055815114776) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332377) (lf 1004403881905946644) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980599019) (lf 765686706665242632) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 16107044931) (lf 101162049536048) (lf 85837127663781805736280084)) (node (lf 532543) (lf 131953878499386) (lf 532543) (lf 532543)) (node (lf 942187) (lf 1004403883113906214) (lf 942187) (lf 942187)) (node (lf 1827007) (lf 990868890009862156) (lf 1827007) (lf 1827007)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9002920916466635718676) (lf 9463472261)) (node (lf 2617548809) (lf 79171279847440) (lf 9002956965054864048184) (lf 2617548809)) (node (lf 14832722117) (lf 963883575726997582) (lf 14832722117) (lf 14832722117)) (node (lf 16980484325) (lf 1004418178778546244) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154255887) (lf 3195235) (lf 101160438923300) (lf 3154255887)) (node (lf 1089973376620322978) (lf 11677319192) (lf 8707854113463434182744) (lf 1089973376620322978)) (node (lf 48933972369429) (lf 972852292678778888) (lf 48933972369429) (lf 48933972369429)) (node (lf 138555110105330) (lf 1099000919121363032) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85771907383428) (lf 107214061027352) (lf 7748515307749944885286) (lf 85771907383428)) (node (lf 8120639513) (lf 837755299040804892) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139083) (lf 1062972117538930708) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 9002812823478508863496) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730837) (lf 100066497560630) (lf 990899676335603760) (lf 121508719730837)) (node (lf 141300197728441) (lf 138552290541646) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 882798991828877354) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 909808493555646484) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 9003001981259928535060) (lf 13355786375)) (node (lf 7046832137) (lf 102264245534736) (lf 972880880585080892) (lf 7046832137)) (node (lf 1695823) (lf 9298239990318203011150) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 1004421477447696454) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26939175854093) (lf 3539315) (lf 972885277557686308) (lf 26939175854093)) (node (lf 7852236857) (lf 963870381587218456) (lf 7852236857) (lf 7852236857)) (node (lf 64327135043605) (lf 1004393985764278284) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 630578717843881992) (lf 16577781975) (lf 16577781975))) (node (node (lf 84626873552489231146975240) (lf 878297595318222876) (lf 882798990016774186) (lf 84626873552489231146975240)) (node (lf 138001394393267) (lf 85768350105628) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555767837) (lf 107764957872164) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527069) (lf 8117513223126915891208) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572614215221262) (lf 1135014320964337722) (lf 134148203872304) (lf 86441664369572614215221262)) (node (lf 1459221260487139394) (lf 16107044960) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16443547845) (lf 6375997488) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 9002758786880050085908) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3408159) (lf 7969795161945964691476) (lf 155659)) (node (lf 4362346521) (lf 131954482479188) (lf 9002857882564526833714) (lf 4362346521)) (node (lf 127008023109831) (lf 963870382258569270) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 1004421476105519154) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033287691) (lf 3277139) (lf 972870983906312228) (lf 5033287691)) (node (lf 96218744414351) (lf 7896134284241535614992) (lf 9003002007648207601732) (lf 96218744414351)) (node (lf 62127843434513) (lf 1080983764853325914) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 1062972121162809418) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 3408255) (lf 990910671452045348) (lf 3422724115)) (node (lf 135802102669491) (lf 136347495596056) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 1062926485121916940) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956054201) (lf 990866690986508296) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550627467) (lf 13825761358) (lf 990889780730806320) (lf 12550627467)) (node (lf 8389140541) (lf 138550143057966) (lf 8389140541) (lf 8389140541)) (node (lf 53332555800657) (lf 12818645028) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105591) (lf 972854491231846412) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 9002857866071852417044) (lf 7158066364012550996100)) (node (lf 1368103) (lf 138549404860512) (lf 9002857885863061717048) (lf 1368103)) (node (lf 12175328513094792527882) (lf 963875879145603136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941613) (lf 1004411581171810364) (lf 1941613) (lf 1941613))) (node (node (lf 1206980094371930122) (lf 3539291) (lf 828760191729549348) (lf 1206980094371930122)) (node (lf 7583834161) (lf 1080943082923098128) (lf 990910671452045392) (lf 7583834161)) (node (lf 133605361377491) (lf 74773166424072) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 122609640210514) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46730922074131) (lf 927848735286345744) (lf 91264834207782) (lf 46730922074131)) (node (lf 66524816023607) (lf 105563585773596) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885015) (lf 1004411578487455764) (lf 16711885015) (lf 16711885015)) (node (lf 16846315707) (lf 846751500763267080) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 16912769148) (lf 909830483788398640) (lf 86322065875085)) (node (lf 1581247) (lf 12885590080) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1004413778718703654) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 828739304229896204) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 81370840432660) (lf 13221601413)) (node (lf 7046832167) (lf 6715317483540607893520) (lf 9003002001051137835064) (lf 7046832167)) (node (lf 14832722061) (lf 1117005965339295822) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 1004423676336767044) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3309929) (lf 1062950674377408548) (lf 5301985295)) (node (lf 4094107699) (lf 13825064984) (lf 1098999263142936668) (lf 4094107699)) (node (lf 64327135158341) (lf 105012488110088) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 1062972122370768988) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 113262784528408) (lf 909818391173873702) (lf 5838675991)) (node (lf 16644513974) (lf 864776895999770652) (lf 16644513974) (lf 16644513974)) (node (lf 8191345281055680184474) (lf 122606686879780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 9002839845076273135624) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414157133615939732) (lf 107214598307894) (lf 972886377069330480) (lf 8117414157133615939732)) (node (lf 1153027620231151776) (lf 16107044948) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315726437) (lf 122607492284464) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 990873288056274964) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 91262686642212) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 117657408552976) (lf 1098981670956892220) (lf 10994736874783047434250)) (node (lf 44535523106831) (lf 1117010363385823316) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913457) (lf 122608834904134) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44533509398541) (lf 3375481) (lf 1098986069003108388) (lf 44533509398541)) (node (lf 4093943829) (lf 927847081589604376) (lf 4093943829) (lf 4093943829)) (node (lf 48934106587207) (lf 1004403881369075724) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 666607514057605128) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210760) (lf 927848736091652124) (lf 972870983906361386) (lf 84628054252200188107210760)) (node (lf 102816351084699) (lf 963856088607408156) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839366271999406669852) (lf 122608834625572) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131228) (lf 990866691792273416) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564833) (lf 113262784577614) (lf 990910671452045360) (lf 1564833)) (node (lf 11953940565910645915652) (lf 138554572243056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 118753631862832) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 801722100888240148) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 7231952420594004721684) (lf 1204357)) (node (lf 6510092321) (lf 117658683703382) (lf 7969903264829696196658) (lf 6510092321)) (node (lf 14564253833) (lf 7600923351756606799930) (lf 14564253833) (lf 14564253833)) (node (lf 8255266891) (lf 1062972119552196658) (lf 8255266891) (lf 8255266891))) (node (node (lf 9597722763) (lf 3359063) (lf 101158828245028) (lf 9597722763)) (node (lf 855780147877691534) (lf 9150512881256066826256) (lf 1098987168514834502) (lf 855780147877691534)) (node (lf 1513271052884099088) (lf 1135039055815114848) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8255332435) (lf 122609640030288) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570453523) (lf 1597475) (lf 120953259130916) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 1117010363385823256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 122605478903828) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 747672308155727880) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1286173) (lf 14362632278) (lf 846777889042399280) (lf 1286173)) (node (lf 139101174472891) (lf 12214599734) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095537232) (lf 129757338239012) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056439) (lf 747674510937079820) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3473719) (lf 7969876226739257507860) (lf 2483101701)) (node (lf 127005875364007) (lf 1135043458626453624) (lf 882806689014251576) (lf 127005875364007)) (node (lf 15772278987) (lf 1116998268757901376) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 1062952873400983612) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731940491) (lf 3375457) (lf 97861903990820) (lf 9731940491)) (node (lf 1466419) (lf 9298239956233342550032) (lf 1098999263142838352) (lf 1466419)) (node (lf 1089990970954113218) (lf 1004406080123928584) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306045013) (lf 1099000918718709842) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46730922074117) (lf 89619862126608) (lf 1098969576328527910) (lf 46730922074117)) (node (lf 4362543129) (lf 119857237147676) (lf 4362543129) (lf 4362543129)) (node (lf 67626206978131) (lf 1004418175557320724) (lf 67626206978131) (lf 67626206978131)) (node (lf 9298289549712696230074) (lf 972852292208689160) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230797) (lf 107214061338670) (lf 103361072824368) (lf 121506572230797)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1004423674323501094) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 8117540246923703418892) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 8117513229723985657876) (lf 4764803079)) (node (lf 3825606693) (lf 702640712344371216) (lf 9002893916859104002108) (lf 3825606693)) (node (lf 15906414733) (lf 8855401038958056620110) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 1062972120760156228) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 3309933) (lf 103359462211620) (lf 13892722831)) (node (lf 4094058533) (lf 786456) (lf 4094058533) (lf 4094058533)) (node (lf 64327672078421) (lf 1062972116733624328) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147447) (lf 129757338239080) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 117660831105048) (lf 972868785957175334) (lf 12282159239)) (node (lf 33539064487979) (lf 9298023790048298139676) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 6375735332) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 8117450172732132589576) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270363) (lf 1135014320695902262) (lf 972888576092618800) (lf 270363)) (node (lf 581699) (lf 14362083414) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 122608163455024) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 747678905225494548) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13745036271621) (lf 3359055) (lf 882796790993436708) (lf 13745036271621)) (node (lf 129204361715851) (lf 136349106503696) (lf 8117477227315245695044) (lf 129204361715851)) (node (lf 100949364644899552838074382) (lf 1117012562409111636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722499121) (lf 1098987168514957382) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 1098987168514752548) (lf 82209907429036952849072140)) (node (lf 11363716799950966112292) (lf 1080969471201902616) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 65426780905495) (lf 1004411577950584844) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950943320) (lf 6936642379230459625480) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107144219) (lf 107212853477404) (lf 6936777505910978658346) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 1080949679992864796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 5369225252) (lf 14832853149) (lf 14832853149)) (node (lf 9335178535360133824700) (lf 666609713080860684) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1826971) (lf 113262784675918) (lf 120953259130928) (lf 1826971)) (node (lf 56630687948871) (lf 864786792409727022) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 14966128688) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 891794094777827348) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 7969822183543728963604) (lf 1204359)) (node (lf 105563922071696) (lf 119857706958938) (lf 7969939293626715226162) (lf 105563922071696)) (node (lf 13289160840) (lf 9298023806540972556346) (lf 13289160840) (lf 13289160840)) (node (lf 15906726091) (lf 1004411580903374904) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3539287) (lf 111055640854564) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 79171280338960) (lf 1098989367538090058) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 14966128703) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 14966128720) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 10939924496) (lf 765703199339659302) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 131948912312344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 105013292957716) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615675) (lf 7231871349203642138632) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 1335392) (lf 101160438923312) (lf 51129237020685)) (node (lf 138551351550138) (lf 105565599039546) (lf 138551351550138) (lf 138551351550138)) (node (lf 106390194929471083827036192) (lf 122606686961702) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023663) (lf 846753699786522636) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 7748524305053594992660) (lf 4630618117)) (node (lf 1035927981061849222) (lf 927820693310210064) (lf 945857082321141816) (lf 1035927981061849222)) (node (lf 15772246155) (lf 1080969471202164800) (lf 15772246155) (lf 15772246155)) (node (lf 16980484331) (lf 909834883244310596) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537279629) (lf 3490145) (lf 1062947375842476068) (lf 10537279629)) (node (lf 133603213631667) (lf 927827290380009496) (lf 990907373722501202) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 909801897895477256) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 122610042863704) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771907383428) (lf 1135014318145765392) (lf 828753597881057318) (lf 85771907383428)) (node (lf 8120639513) (lf 138548935098396) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357961242) (lf 1004423673115541524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 1098953083654111240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914654638221) (lf 1080971124630487086) (lf 909834881834975280) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 119860592590926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 1098983323579875366) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 828743699055018004) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 79187223900077411688054791) (lf 3342661) (lf 972858890352525332) (lf 79187223900077411688054791)) (node (lf 7046897701) (lf 8855139796094808195088) (lf 1098981670956695612) (lf 7046897701)) (node (lf 129755929673868) (lf 1080977167783559246) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943791) (lf 1004413780866187334) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3457393) (lf 1062952873400696868) (lf 13892706439)) (node (lf 7852154917) (lf 864786790262095896) (lf 7852154917) (lf 7852154917)) (node (lf 64327403610133) (lf 666609717040283660) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 1099008059235991647) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945346069) (lf 131954482479128) (lf 1098969576328986662) (lf 48929945346069)) (node (lf 94905178124558541550665754) (lf 927827291588378652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 105015708942372) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719037) (lf 972852292208951304) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221199) (lf 981891933633462330) (lf 118753162035248) (lf 221199)) (node (lf 1630403) (lf 14630518874) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 122608834625584) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 7748380189865518874644) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9731907717) (lf 3178833) (lf 972868784883023908) (lf 9731907717)) (node (lf 1053944578863022218) (lf 7084387473004291375120) (lf 1098986069003206724) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 138546787385428) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991998988336) (lf 1004418179181199434) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 720655664502898824) (lf 3375485) (lf 120952453726244) (lf 720655664502898824)) (node (lf 30239992635415) (lf 981897974504865816) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 945832893937762316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 747672307484622856) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107389979) (lf 1135014318951071772) (lf 8117540263416377835562) (lf 6107389979)) (node (lf 1548349) (lf 102266258800686) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 115455096930340) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 666609716033650700) (lf 1056863) (lf 1056863))) (node (node (lf 1826959) (lf 117653516222499) (lf 134148204068912) (lf 1826959)) (node (lf 12027664488512300269574) (lf 981880382721572910) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 134155384815664) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 972858889278455828) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p38627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23d447953f18b02082c2b3859a9ddb3d44776819d1df54fbe032804901014fb6833928f09a24b0225dc6ad09754fae2c586e70816144a8aac58b25be4f3c3738512a29b3f9c8aa84d12299498e6a58eb709a2396a92bd02f24c6134492b53e9a396401426891ec897704a425d53e78b021efc2cd935b07814f962dd8023047d0de61d88378a7c7019404053e18c2202242d5826f1196207e422881e9dcb2c5c772849f19154f7e08f84bca7bb006c0118080a7b74f2c9e753d9803e02029ebc4c709a2361c20c8d6aa7ab4f5426484c121cd4f5688384d521c94f469e88d8ca7a7162c29853d19b0213046c353cf80ca08fa9e6c5890b1612da9e5c5fd0bf21ea29e4c3e3023e12ea9e3c72b06f14f169e28fcb09923f3a9e2c4e309a244229e1c7c507994f061f184ba8fc722d43f153bfa3a6476c23491e6a4e749cc93c846924fd4ef6063828ca77308641cc857b27710dee1d8837aa7770ec4395837aa773061c0e853b78c56029413f53b58f5a1ad43a4429d876a0a729d9c3af04360f229d8c299275f198c32f85ca87d30f541f44271844a022413853ad8f2e1e3438b53ab8f5e1d229d4c3b10d3e1a8c1be52f187b2186497893a2a74f00fc1f753a587621a7c3518376a747089404a827087df17641f7481b8bb218441ea8225011200fc138881b07dd217645a885c9ee3178c3b486c49ecf1dac36347f590be21143fa4f579ece3dc42678f56a74316dc2dc8736a73f16bc2d88736a5bf17fc96f539d8276069a9cdc5250b354e6632783ad0556031c145539781aa04129cac39b27271f141e753918f660efa9c7c5810f7612442ce538d843a0f3a9c5c3d50bb20faa9c4c08911a94e1e39387c10f514e161ef858d0b161042084c09504dd040e08481ed02054e0e15282af14f54e0612c824d20ed4dfe84d824722514df609484be860f0eac1835355874e4d529bdc03907d54de61ef806b01c210429bbc30b25bd4dd601792e505820c6a9b9c58b25ce00bc0c18200a6e3211c410c90d104106962c0859d034a4dbe45c880592062012983c52b260d1c9e39387250b954db610e936b81aa041a9b4d0a1225e091c79953678c46199a11ec22904794b7e11492de87a30ebc3e4834907a14d961d783d0a6c71ca42bc8774a6c30874084535f8c9e0a9434052ff8b1a038497f448587be0a74242807108214d762c0821726aa16749adc84f117f230445f535987560cac9aa5357843a041a9aac21707854d4e0269301005d4d46391817f06bd1cce1d887330caa1ea29a7c58907621cd43d4534d8d5a04a4164534b81aa087407f41d58d3a172c36e86c883a7074c0f481d4a66f16ac99b8636a69317d402e8402a68f196c3445321a64249229a2c11d009a4d0e0e1813e8e331cac3d447158e321e3c38a534182d64cfe44b890d0fed4cf639e863691ab00cc07680ac8fb31f6446a8632a6771f4442a53398b564cde46888fb11894cd63398632a66719c43078632a6631844319532f837e070c98080fb01854cb606181af03720802995c06300c2004c0df932986d20802993c859264b23b446a41bf837e03f40615321a64a432240dd32110354c9612d91a2a4970b7c92553238dd6056c18d486b90d64c8647d8854a63f07140a0531d8bba010c27383eea6371aac39a82caa6331bac0ad8510a62f082c0f3859b101a243445b53158a82079c4558903101d4c4e43588fb0fc94c460cf80b2a61f053c36a816f0dfe4c363ff88c111ed4c2e32c8688a613196c14e53078756053436b83090dfe20cc48688ee82931ca42a841438292005c0a146398136030a31ac6390b4218d2346d301027d1a1e34387910d194c163078636a607172c333869f0f514c0608d811904014bfe3328484a5fb0ed4332829c8ef30ed414d47778eee1e343bc52d9845a4b62979c00900064bca97dc58d090921a645a886890e721cc40d486191f621aa3e8c7d110c14be647d881aa5ef218c436488f800e000c308826e8fb71f6c44752f580120004466c5ef08011f563ea88cc90c71f5443152f38c1e10ba446c86f11da2232978c42f25df1f7440e52ed8c6e21ac439c8fb11a10a5e1da82968fbb1f74439481991f62062318c7b10f7618c2975c11f028d4ba645e87ed91c21fb2973c15502b200ba972c15702a600ba1e7c3af079d4b8e39481890aa14b8606382a701f14b7e038823ea5bb162421a848498170e5410d83ce87830e9c1e046cd823a0b22363c6cd0b621b1a571d2dd18160cfc1948ae298174b74605832715f14b7619c8323066e2baa96dc229051e09e258bc5270a4a146458b4ba3a5b60e045d18ba50ab22e8296dcbaf176615645da52518cf619dc92852d9823a1a8c16452d583d607cc0e85207830e0614903520383da07d40e850afa15e480c96a90e105a2483a857d0af05ce0b3c17190c0a4db49b417382e321594b5e3ca878d030e0de296ac2d505d642c2969d09905be461a901d0af2405481e08e802f0b8a0b2a857d20705b60bc48575207a1a20b5c903526da12e0bc48d55203a186480c16f922ea45348a433b8671236d48a68dc867b24d9464e96991930cf648a2969c6770ce24642772cee50a4a146c6424ee5992214646434ee3809a051a01bc4c309aa415a01ac0351dc600cc01b8f769dc700d4777803d1dc500d601a803b00823b92968c217077d) (ReplayFast.packedGroup 6 0x51369b781a8a8971914985544981aa50caa23c7bf078251169ad859ca8870324239544191be1a02a1dc7bf2875239642888e4a87f238c2cf543d8ffe213aa1dc34110a550e624f853ea86f193434054358b3a238e45f88e2a867196c3bc54318cca1de2a17c653051950b63ed885a9193236c464542b91b622e2a14d38f282f4ba407c541384aa42a29ffc817116d4fe63ef88b6a7c3086c9b253db80c2018c10053bd83ce231a9d8c0f70cfe1fc4472539b8cb2121a9c8c04701864e0e00e8080a7031014289537f819203e29bdd09b0bba42b29bac7b126bb15a42cd5359899e3fd299ec65b05314cbe09486ad05954cb636c8308a657004c00f8146890b0ed42425317876a504a988c04d26594c3e11293e0a60f0ecc9ba52f18b024c5a970c01d26554b46026932e853708a414d52078daa4ffa772c51b1dc945561da93b0922b08a49ed41a584160692489c523261d24461149416921f08a48aa490da7024dfa485c7b72735240e01d93108baf175c99e4901874e4d7247ec333260d23ee116920691eb160c9fc48ed812a4bc2474c3ad2779239e158938291c30e9c9c843ef87aa0fba466c3d526f5042630c810891830f5c46648b58f7e4d620dfc047037d0f0e1d383c285170eb4145426d844a09b2137c22504dd10ce1ec8432915b084c970459d8b0216721fec3d707f9100e1eb840286130eac1844233844608ca146c3ad051910be1ec842e860b0eac182430387560c0a1aec3a906b9214e1d392d0877f0e9c1df43bd874e0ef21ddc3a707750fae1ea83ea87cf0f541f344ab87b612aa1ffc3d707fd10061eb8400894f0f6c25344a987b612a22a0c5830a8111ce2c384729003214c400485190a62142421c853108520ee429883a904f214c41347f190a61fc20f3c8c103cd2026460880890f7230443d4845918222b23f7c8c10fdd1ffe46087fe80232114008482b908a20aa3f4c8450fd1221645a88848fcf22d43f3405f91c2017a46fc8e111bd21e64708878904b2384412489591ea2252418c8f51061226e47a889a91b7240c48048ab920622aa449c903112520be481882e902f243440b47df921a1f7a454c90d1151225e486889690ef243443b483d921a20f2419c90d1065232e46d88e89167236c45948a791b6229a0c0c8ed030122c647688b0910723b4441486f91da21ba451c8fd1145220647e8880902b23ec40a47cf91f61f3a444c8fb11111e2e48a878a9193243c3c548c792261e2a462c9110f15205e485878a8d37239c34d45ab918e16aa40ac8c50b55204e46585aa902323242d541e7902a079a406c81303cd200640b81e68fc320440f347df901a079a0c0c8010301017e3f0805e80231f7c00847d78fae00423e9c7d300211f3e3e7801086bf0ea41af436187520d8229fc5830a7d13e62c284f889fb161427e44fb8b0a13ea27fc58509fd11de2c3847688eb161c23a442d87b210b2218c3d9086110ae1ec842a895b0f6c256459b8b02166a2cbc5810b2d16662c08598806f137401b540b842e502a9fbc3b127ed05262c48148a7870ebc9e153cf84524f3a9e3c3b1278d4ee605f93b8a7bf0f8c9ef53778bfe4dda9c7c215271d4d563df9354a74718649d15411843a4e5a9bec6ad26f94c761ea931ca63708b498d535187524d429a4c3d726914c261da9308a5c715e49714299876a0a6214fc3b5053d12262c6848884f308ac13c427d845609f213dc22b04f515362c4854c888b0f8422246cd845a1b32241c58d090512062c68480890f1634243431987660c6218ec3b306390c7e1d9831e896f0f8c25b437d87620df21bbc3b106ed0dd61d88374847f08a411f423b845208ea120c229048109fe115827ea5b7027c96d42c5845a0b12164c22d059112fe1f184be89730f8c25c4239845208e228ac58b0a29144e2c585128a23162c288431787660c5a18dc3b30635302e1d88c0a859b08b416642c7845a0b1a165c22d05950a06115828088230f7c20844bd87c612f2286c58b0a19143e2c5850e87970ebc1e543cd875e0f321e4c3af079115562c485548aa316242a8454f8b12153a2a9c5890aa54f961ef9410a79b0f8c9e653b784564eda2e4c5c927c94e5610d9394a633162c98c534d845a4d32991c3b32645509e32d868aa84b041c034823ca84705aca10c8bb0ff723d43fd429b847208fc2fc829aa83f0a5c06e80d50101203e40781e6a83b010c1f6541b8b721b128a6c051027d2276460889c906b23d441a48eb90ba23aa7efcfdf2299506610d83cea82f01a4a07823ca82b18ec32085caa8271ea414a8200a82301c42ff8410a81f037406c802e87db0f541f6540d8b76008c11e540b8b021efc2cd5409a00246d40ce8fa6a80b1efc293856702664fc49b79404a2934fd43415147a28e131426f84db2069451e8a384d3099e40da8a3d05509ce4a0225dc3e309753f6e7ed914909ce3f827edc4df09b63f6a7efd4091fbe139c8a3540989a6133c7ed5407876a0354984540584120e0c0ba81a6a807134c941540189ce134c94253ff8f6e16149fc849f115222ac4868903116e22649cd81d909f94ff63db85250ace4fc410593fb9186069c405c85310154f9e10b93e6a7f305fc391849f0a7d4fde3958376a78b4f148728fc3099a43a22cfc5810b3d146e29485250a362c4a9fac6570caa172a9f9c8bb11e7)) (q (ReplayFast.packedGroup 6 0x219aafdc521192157e61d983af069557de1d983b50bfe01c412055f583861dcaaf9c5ef07f957c63388632abdf072c22a81ceabdb1a8436155eb87620ecc09486ad059957a6413878aaba70ec41da95d2abcf2ee41968b9aa94f0ec41da94a6abcb070c1ce55e38b9e4cd2af0c6a3058d577e04480b0abbb0ecc1d795db8e1a0d32aecc1c51dc5575e3b386c6abab1a843b386caaba7026c13c55d18bde015c20155cf8a024f226dfc699022e12aa6d2c0491b43047c0a24d4d8d424f7a68ccd191b420ecc1d78d4d05a20d2c6d24d1987620ecc16395410d4634646df82f51a9957361d983b52b97019411c55a38a46568aae4c38f11c1571e1d4871f102d57164198846ab871ef410982b3290957061158229053156fe2598514ab7b1f1c34246a78d561a9aaddc71f0e9556e69f98700a97b033ca5e55398ab61c743d8820b295a0e4ca9c554b842a0324aa5859eab6f02fc10c81d0ab6b1b540a7821102d61fdc44b84ff07ea107aad9c1930e6a1542a9dc7b12a75034e06880d3005d514ea2983c2ab6305d438f835eab5f1ba418f55ad8f62156c2ce54db842a1234a6d55ab8db2054418455a9853a52543c88c0aab4f0e2c5d355a58ad206a2ad1c14f0daa13f2ad0c835107d47f62458ace9ee747f47b982592235567e12e90a8ab37566cacf90cd04b2469aacfc2672b3b098484b559b9e5a3d3412d8f04a6a7026c1159352ab33158c2b08c7ea89b082c0bb855d289a166aacbc333029a1b5c18455958a4614a46355593ab222f942ae8b3eab23156c2b48b36a86f1824a1b558f84be47c2ac6c15b0a29525e1089496ab1708440b755898daa1beaac3c14d029e2e52ac2c5b704fd560e0c181ca8247049c0918200ab031edc108852b292d55fe107838f0f660cdc1df557d8762061c10054e381be1964a714ab5830e0dea558c5650a4e4f9a54bca97192a2ad42468c64952f2a5c248848f18c12a5e558848b152d55ee33280e1090d55d6aba8bec91d717741f588eb0d7954ae0a8952aaaf306ec9805577813655caabacbe9092229daab9c62104f955c613e809f01360412a65c3992995513e10b944ea8fb1c8ca3e556f8af61dd2ab6c187278d55ae35186c8a733084c9cc87bd1042211c1e14909aa4e064c484837aaad31ebc10a84910aca5302ab3c20709221eec2b394c0a5d34ba407b556581ba08d414e54cda99a03daab1c04701854fe62c08521029e4fe42cf5551aaa2063416255618bc61b12a97c6652a5d557e14b81f9063d55469a69551058d5576314827eaab7069c0ee8166aab31c743a555578ffe20e2403c8070359210642081a6aaab0b7c79f555385964c6c3568550aaa31aac2a8554f852e09cc972554d857a503aaa5c47310f321e445e5549856e0c7aaa3c2b926a1551615c835eaa7b1594108953caa6f0544a9b554385f220bc3fc5541823a0b12a9fc15b0a2554f6293953b8b3654e6a158748aa6f16141d486d905720c1ca9ac83b0f1554ce14e8235069d54c61f183e10a9d54be070829caa5b078c07c552b8db20c1aa94d2ff276e50c2a93c43d0322154aa90c4352a41549635d813b20cd548e400887caa431e343c8951f8aa654760fa92faaa37202c0d4484190122102a8cc7fb0fc1545e2e983eaaa2b01e4a63551390161d22a88c04d0185543e03c9416aa1b05dc29f550b83ea154aa18c0e128615426045803f2a0f0faca82c0ad2a071fa442f550190be0faaa7ec1d324060744a7e8100a9ff149ca0554fd809201f40c254fb880a121aa7cc04927b600baa7bc405090153d602494f3a7b60202a78d42b0b3553be0fa8106a9db1feca75c84b078551a63949468a9d3102424154c78416149c09994c727e1511e10b9446a9cf16bc2df86c8921309f413c862b121153962038444a9c7102424354e1a5ca0d3aa6fc4050835537645588b8a9b7032407b54d980e6107aa6bc235057a00ba9c6c7cb2719535605a937381764dca1b0c17506c106160c18185005d534e0c5820086c30e2c1b054d1829a05ba9c9c21d2725533e0c481d0a99b1fb440654cb830e4eeaa64c59f298f50840b854c58f1e1e5c3ba54c38fd22362a60d4ab271d52fe37187a8a97b194c23946a78d4e1ea2a5dc21b29731f2c1e754b7909e52d645f859ea96700fc05854b18c520a029d8c0c70c9e4ec2a57c175070606a2a56c5690f621672a55c8bd11be1fb445b88210562031c327935fa6be23a412a80f8a9531e641bd43618e3e0d82a53c62104f552963e5868aa9471d2ca50c8db1091527e3e1944aa93b21ec463549b831251a2a4cd43f0cfd525e2cf942102dd525614b829d0cbe09faa49c073020d52463228686a91f4ba42cf548d877e50f40b7548b8e6a1552a44c15109fd521e24882b3288d510e3269442a90b0f04a2980f6a9031cbca40548381a6041aa40c18b05860df2403c8070ff605aa484c1930aa5202e4058908a8ff035c083547d82fe1502a3dc065047951e632c80d72616041422892faa8ef192c3445475829e05baa39c1890aa551c63268472a8df07d4080546d8e3a1502a35c417020d51a621a8552a8ab02fc10c9454a8cf10d497f5465817e0412a31c1930e6a154aa30c4050905517e09981a6a8bb1014243879f0a25516e105859ca8b30824a2bc7bd0781515606b8104a8a71fbc427545181aa1de2a27c7bf0781) (q (ReplayFast.packedGroup 6 0x56d2b35c0672709599e1708d42957f139c2678abf1a85595e12e8d92acab03b42348a90aca302a40f881f70b1204b40cf81cd0a6a13345b256418b1231cc3c987a11d7e1c4428f8c76ac7b139c2298e529dcb162c2c68ebf1ae259526fbc58916da31e42ae8c7e963716242c68b0f814a18ac2224b05823a2bb635182ca95c303bc6fb4a4b8ed615f2522c2f51b2513c600e80c2819b13c475f965103fe07c42c48ae11d5e03346868a4b1d162c3c73784171d3e040466980ed148a127c5204a4baca22b847578aed2cae1e8c3c98589089a3a7c3418b05093e292c58c4b0faca22b847578aed15ff11a474f4aed8b12163457f849f15f503365708eaf0b12595c06687390afa11540e28b0f1ca613446a14ae1a79a162cb1b8d430d423b7425d82e11c2913c658d9641019a5944591871d16361ac42c496570e7215f42ab8c9f0f4607fc2c581f103ee15fc2c684ef09e239bc9f2849f16162bec3d88aed161e072c1bf874911fe205c329829d15c12c3eb2b87a30f26116474f868316092bb63d085170f262c3c38b965116462c6c2c49657019a1ce42be81c715da38d2591c589163214645844aed86421ac43cd81f7093e2c2cb1e838915e22bb41a492d906f12c6e28b87930f42599c3888d43161e2afeb1b8eae9497122c58d40cd9496595c3d187930b1a3b946a180cd0af63a7c3418b052c86394c22a84471d162c8c09d8abe964707fc0f884691cde2c8c58f848f148e59a620a81009647594428c84131d7d2c162c68b0b15f6122c58640cd94963a7c591858d160a1e8c3c9848b0d062c9a065c0cb019a1f3ab32c8f30dfd3b96b2885892c6e3abc7728b1d093e2c42772d6692cad2c3eb28858b0b1214c475f8ee5161d292eb2b9665149659a62bd8142accb59946a156679dba59443c987a11d7e1c4426f8b0f961e147c5855665acae114c22c8e531a1a292c2bd876d2c8638d40ce8ac09497595c74f845903fe07c42c68b05164612340828a4aacc70a146fb5661a7a63afab2fc58b0b1258c2b2ec0510289596e08e8144acb31a8c36556579d96162456b8ad50ab22b42b2ac4ef1cdd594e6a182e91b255946a20964d1d3d593e2f08d92ac9b162c2c68afd1626122c58a564b8c8a1a123fac7f50279228e4518856ac93091c6c956478f461e4c34256458e024fcc2cb564389ce134476e9641ac6a3abab1fc7bb09224e3c471c8e30d0151063d187930d152136a20884cac7b085c3df871d0ab60e3cae494a1a9421d22b1dc11f097d58e6185834a99d733ac68656378b161624b1956358d424f32b19c11f097158c61f1937c99d7339412d8ceaac5f1db4b16c1c70af958ae2c586ed0a6133de67b93e519cd58a62ad8b64ac2f1cd40c9837aabd716042b286b3121657969f986faa8df1f1c38b47198f861c62781c1e928dd3bce77982df05c23bba779cef305ea3c0aaeec469151957561b193b6aba74ce4af8558d8dde14b298fc7290a994bde13390aca5db022c0564d9981163662709c5ef00ae10026ccc60f085d365630882709b130c2c11f4d8386160b22051c0a3014a0dea6bec6eb2b1935c620880670845359e045860f25da10ba68fc54327bd333e16986fa859f0b3c6678d1e9ac71f7c4234d5b8e1a3d9a68fcd5b1a3d354608b8d509ab70b7465382491c25354634c84ac9a2b1d9c670c5e30d9522362f0804507d51e762f195d48f2b1c3436342d390a223e2167cccf1ab60b4c1678d1505b2358a167cccf1ace338416782d31ac6357c6ad83b3075e0b6c6cc95dd1b061e543ce82b90702301a3cecd671ac60b6c6cc95dd1b061e541d88ba08f2b013426184d51ae10b4e6678d5b1ace0b3c6af82d31afa045c34c8ce11b120ec41d795d3073e0e746a881c3039234543ca888d1b291e560218d890f3a1e5431785d90ede0fb442e92f69bf7070c0a142d399c20b4c6708d891bf64bdc1708d98a5ef235c1d883af2ba60e7c6a887390ed236542ec8ed98c2218da6fdc04307620ebc42e82e11b320e7c3b483ef1b29362676c8d7d07620ebc6fd8d8903920e843b58d9909ce345497ac11f1dc53b6626184cf1b0657746cc4dfb89c60b4e68a804d05a535c66be8d89023e4c7a68cc5af2c210b4e0e192ea859f356c67082d31a2a0ec41d782cf2bca358a169c2d31ab5333e6678d1919c1223622c84511b1235c404a86190a6a12b444684309a3357ac1d883b3075e550416386a31a320e7c6be8d671a2a13443ce83b10f4e1e541d7839d03924b8c6c4876f08a235c429a8bca9a33366468a82f31ac5333e68c8ccf1a3e0bd46fd8ed89a3f347c1218ca69bf70ec41d995e09a330ec41d99540999f0ec41d99541199e096c68f4ccf87620ecc17a82c70d46096c6fd45d78c22175a656c08b0a6a10c2653cccf194e346412d82611959227e400889f2b4532b6ae68cac999f3464ae68ca72c2e333a979c46925e64bdc97a56278d16041433d80ef1529589697b842eac4720743f395de994f3464ae68d8f1aaa099c65356218d42172ab0fc621050158764348810ac370ccc1a28b90ac330d5c5cf561784b237cab0ad30d02d5584e2f187670d8558462df86c4ac1f1a849e4560d8026007c0a2560b8ed21b2ab04c3b107660ed4b03c2c7058a16e400f8240ac0b022405656038c222052b00c619085d52d6a5a8838abff14ac64255fd8fb6) (ReplayFast.packedGroup 6 0xfe434b87cf00b6023c04880930ae5023e00696351d5e16242c58c6909e603340a7858d1892084464f857f10023a7c046c46d0b261e2a02dc0cd0b12162c634814f0422327c3c981f10afe3b2c02d88011186502c9b28c3080b7021c0498d0d089e3a2a02cc11307da215423b8e6f001a58d475780590a7a0fdc006858b0a621c347138aff019a084444487d1001a58d475783db193e15fc7458b1b1b9a0894065808d09561694347869908063854047869700b64c52047c58b0ab615746388b6329960b2c08e9652811b0f6c251816080b3044c1f6885507ee11dc73780cd042200342c5851710b24c9443087d110be58d475783db193e1e8c3c9857f0b12163462389ed029e13cc74f80590f9e1004041817d0b4617cc0478e8b163611146e6861f0112023476b86831a1a079c626844f0cea3b2c29b88c6811f05f40668211001a58d475783db193e15fc29d85350116023c7658d0d100211643c586311dad016600696351d5e16342c58c4709e6128c066814f13da08441ed8c9f0afe01641fd88150a7a20040f388c3115e164429a860f1d96166c76b87b10ece31422c8c721193e15fc74585411636164c6e68615118d14f629c853d1d9515ce2b98e8a894b01742fa840088ef00342c585310e1a389c2c693e5082e36ec1288cd287ef00342c580cd0a621c3471396351d5e0f6c0fd87a10b1216346398c6b1896282425284a302c239bc9f2831d064e30320b0c5890b1a0fe41fb87cf102a020c214860d088a3a2a089c3ed10be1fa442a83e5001a58d475783db019a327c2c5857f0b12163475f859118e631ac6258a09029e129425184ef0196044c6a181611dca16dc2f58815084e19447458477088a21f4041809d100234340bb80b0822716442c58ebf001a58d47578c6b09de217c3f4800d028616342c58e6f27ca36ec2c48c732c6a3abc3d181ff02263b2c29a8e8b1636373414f966317f5044e0cb81c502262b822c8cebf10be1fa442a8889001a58d475780cd193e1e4c2c5857f0f4216242c685210a56311c4ff8c6918de1c5c2c88c710ab63b2c2be853d032e044c74586951a86291455f8e150d3212aa34ac71d0f621484108888907b604440af84ab01961a5440088c30f1611acad6459186420334290858b0b1231a44ff858d188e0844444800d2c6a3abc1ed8c9f0afe2afc25580cb0d3238545228d4302be04c45b18edd06fe1dac1cd8ecb185e14e42c88d63077d3b760f881f70af6073a522c00d25b204745224abf801a58d4757810b0222045c6a18e1525b229160a2830b009204de6dd964919a504be2c4858d18ba14d42258e8a801b0034729813708aa3b2c0978edd0f461e6c3c9858d1d3e115c76b876f0d061cf463f8c510916320a09bc00d1ca604bc06687930f4204dc20c8ebf0e222914291852118f9291676e800d1ca604bc09b84191d7e1e843c98711148a3a2c3cd858b088e11247658e9f1dae1dbc2c7873d1919291620a8e6f019a162c2c68e9f08d2313c2918c46826f34340068e53025e3b743cd81ff0f2607c466981371d163a7c0808447089203b47658ed70ede1cf45514137826e334c686800d1ca604bc0ff81f11d3e040407684691cde2afc5228ecb0f461e4c54f848b08a61a0c5504c878b16162425c93cd003e16e49c24a458aae14d45228eae957f104c6434a459d9634340f881f72c6e350c0e6819f14ad04de0068e53025e334c68681ff03e2163474f810101da2a32097c3dd1dba03342c58589148a350c09b84d309be13940978eaf1d7e3b2c9be963d1c2a115420984191dae089c2238d0d1d3e39bc6698e8b07ae015c04584690fae21bc6cc4a459dba07fc0f896371d5e132c2628ecb1d7e115420984191a1a3a7c0808e6f19a603b440c8469088e3a2a40cc58b0b121634547849f1521003676e8abf001a16a60228d92801b3b74522800c8a7b14f40bf8e8b163611342278dcd1dae206c686457396363732119c2110f6e166c08ad3f30dfd044e58d844f1b9a577c686408f811e016421785a900210036aff8d431dba57ec34881150bba0fb442d88b310aa222440c87d107ca033419f86b52cc23b2c29a85391d162c6c6e6800d2cce15ca006c0cd04221edc29595b50b16033429587b70422327c2bf858d09560034089816b0fee1ffc3ef88f70dfe1b4c36b84031cde4f946dd82870465598676e8143038e38d41788d92abff350c76e95fb0d2204542ee83ed10b6232c42f87e90d7a57fc76596611dae1cfc71a966f838e050ab30cd431d965984b33c1970285598622c844d15c3343474f8e8b01162b8405555ff8b12163429a85630e7a3a2c76b84510c3e11146868083016157ee76e858b0b1257ea08acedd0b16162408a95fbacc23aba643c0cd0f26162c3d085891d7e1c44aff95fb190d57fe2c585890a4657fab30c3e326fa3854b1b9666822b3b742ee83ed10b6232c42a8889019a1a4425384ad02220454b38966f0d7a1bb42919660ace303343c987a106421c4cb3885212cc159c62c48c72acdf03342c48c732cdb053c10885210f625906a11859a822b3b742ee83ed10aa222434884ad0222350c08a810b001e0334253814f10b6232c42f87e9193e1e4c2bf87a10b1216346398c492c82084429093d30dda1c4c35e83210ad205ac0a181450fee03043ef8d0d019202aaadac91300e6)))) (q (q (ReplayFast.packedGroup 6 0x7fc0f885890b1a104c20c8d2f194a0404b2a405787ba022c1ec858b0b124df469193cd0972089c2dc810b003e10649c28ca51a5e34d4019846900ae1f4c4318e1280b3058405481ff03e216242c6808f07de58dc02c807b07f6104c20c810108de3a5c7318cc508d203b45468a930ab22a42237c161011e0fbc02c807b07f611bc2658ea3015207fc0f88413083239e40808cdd09eb11a4076881888df058404783ef00b214d403d83fb015207fc0f885890b1a31cc6248b090832040454e848d00f2330a1fdd6370f261e842c4871107f611bc29a84c118ed11be75b84d718fa163c74b43fb8b123b1c75384cb0b2101ee047816107de0164b1b962b0b16162403d8ec71d6e13042ca407b815200343778ea7099611da02cc07b07f63a54b1b8e7f0996327405481ff0f26162c0f8857f0f4216242c687111cf6104c20c8e5f198204040768a8d14822a7c54e8a9b08de053c390853909e601621fdc58b07f614c474143fbac6e145c1fd407bac6e0fecb1b8e7f1d2a1a4400685d109960f6c30a8631102221a43f18e7b193a02a40ff858b03e215fc2c48419082633040808e5f006603b454d80571c2613d4279846f00f62a7c54e85390a6e0162318c2211ae918562c5858d0be217bc6d793e51cbd17d6a9184728be712340648215291e03e22d4c58b0b1a17c42f78dab27ca38f22d2c58918ed165629a8c730a3e31a22c9c58b0b1a37049f28e788b2314d463b41138b161624b1d408f82c23b4c00696371d563a1c05481ff03e216342c88e4f1d36023c75d841908260404089408f898a023a2c8c0a907ca11720b0c16107dd15ce01f80b10a7b1fa4a8043f78c4219221f7c0a908b90586b1a80a9001a162c2c6846107ee0fec0b08ebb1d563a6c04783ef0a7a105473584ef08d2315229ece9b015207fc2c581f10b12040466680ed1552127c55243ef9d363aec05481ff0b1607c4293851907de39ac20a8101199a03b452143ef8b1616342348afc811f3a6c2c5858d07de023c73543ef8b1616349f284151b6e09546664161ac6a02a400681ff03e216341f78ea71d2e163c29e8c4b08d2398c20a810102c2331229ece970152162c2c6853d08d2398c9f284151b660954662453d83e207dc2c4858d18b215842af8b5f18c61da40e843ef815216242c6853508ee130474c83ef01da332420a8e6708d231642b2849118ba191462d43ef9d32022c05481ff03e216242c683ef020210547338d8708d200f462c842d0ace21d43f480aa87df16241f78567155111de29a81ff03e216242c68c4918e611dc2c78469091a399cb348a9c88ef1624639858b18d23a642908b2287f702a40ff858b03e239fc7418e871cf613042c78c6b09de397c20a810102c233021fbc0a908c258d40ff858b03e215fc2c68419082604041fd8c9d1cfe3a1c73d8cc11cbe0fdc07685390a6e11dc54f8a8d1536164c2ca846d08de13cc27a93bc88ef162c24f855915490fee05481ff03e2106408084132c6a16341fd8eab1d36044e66681131cd50fee05481ff03e2106408084132c6a16341fb85351d2e331473180ed08d22a342ac8a9287ef02a40ff81f1083204040fb858907f611dc1f783f703a22cda23bc0a903fe07c408085890b1a31246398a9d091a330c0758de887f716245e585890ace2f7a1fbc4190bce07ec3d085890ed21b1c365870d0d460c6c1fb8b1918260c9c71080ed19690fde2c4858d0aca317458e8c15091a0c9c71043ef83e207dc2c48a5b155207442b28769155905f612d8d20826f14d46a840cd8faa182a065c11d0595024618592d8811b577ca8183ee80b71bdc47988c480b30844400808c801b3a7c0658ebf01220164729800d2c6a3abc0f881f70b120334765805b0982163c6a18c730a6a3a2c0a1844b03a1033606680cb1d7e003402c8e532c6a3abc2c5858d088e3a2c0978e6f27ca105409b412f89de11a409741638a565652097c58b0b1a31542938c468197003402c8e532c6a3abc0ff81f10b1a10642098cd31d3e39bc0658ecb08aa111c68681011d16044e076846910322a32065c0591ca600342098e6f1d3e024471a96351d5e1e6c3c985570196115c2258ed70eea3a2c3a18469025d032e2ab80591ca63a7c006841919a6024471a96351d5e07fc2c581f103ee162468681d1020203b40d18a5914b6127c52b4091801a162c0488ecb0196334c0898ebf0a621c34b2b8e268227024476580cb19a6016c6a180cd001a050c0e18d0d2c6a3abc0ff81f10982044c2908e9f020205860768a9e82270034b1a8eaf0982162c08940cb80b2394c00696351d5e162c20c84151d7e39bc74f84c109de032a02dc00d00b2394cb1a8eaf019a162c266805b1d7e059466984151cde13bc089ce9f0197163c635409180b2394c00696351d5e03342c585890b1a1dac2be81c7088e350c74f8e8b00b63afc263816519a61054737808f89de11a4623405b80b2394c00680cd0b1610642988cd30e1a058c7134059801a58d4757858900b2590c2648d431d96016c71a876b2c59016e6c9800d2c6a3abc02c84c31d7e162c298870d05c6389a02cd64f0b520034b1a8eaf0b16044c298870d1c4e016408581111a860514024965719a5016608983ed10aa0fdc23b8e6f001a162c298870d0a2e2224b1a8eaf07b616242c680591892281463484ad0196) (q (ReplayFast.packedGroup 6 0x353c2c6858b27ca096c6cf47e3838654423e9cd6f04b6377a09bc5eb0be217bc4f688112cd621a4000817d0fa604dc3f1881905ae37ec71747e38bd617c42f789ed102259ac4348875115e1f8a43ad66b10e921a62f885ef13da20442f58dad026e0b74174881910d21f8a40cc58b0b1a20624f6c261026d235696c8da2915f17bc2f8800102fa1f4c09b82d105c6381c9a28e2e90eb36b4434c0651b11206670393e51b4520462c5858d197a4f9465547e38b16163470f93e51b4d1f4e2c5858d19ed0fbe1248261195504de2c5858d07dd01660be8001001a58dc02c8d8119ca114422b84591aea35ac6c685d309920f9c42a8889026e357458286a325b21f4c3f1879b03e207dcabb837b0ed2070c7b883d107491f9e04d827c8fc74b6418587a303fe0a723e9c00d1ac21a661328d588c6f178cb054059801a016431b84590d2f096c6f84637800233aa23bc70d27a50166000847719d605f434b81fb0f26162c0f887a10b1a106c21183df27ca35c403385bd0d320c7c02c8637079e0d2a02cc5b70bc61e8c3c9876900b11a66026879b03ee0474582802f01364d0c1bd469782fa0004675804d27a61c340a181450386047431bc63705a20b8c70146379c360b5c700447782fa58dc00080510892115c67d8d0108ee4f4c3868cef028a0b4408e8cec8c6331242b28c5c88ef341426084768c2b0c2c163417d9a2e05f400645d79ae2106a2d4c2250b9e580a2c8c337086305ac1fdd43d077d0f5674785351d6501663458648801313246a8400180022c6c004805908920fec1ea8d5287f700fc6b543d59af611240068d6b2a2e217c3f4960501de356202cc0091a2e01640048001001a1e8c3c985911b1a58dc1ea8d8727a21a0c6bd86710b1e31ea1eac00d1636354c2c88d8d07aa35ac30885cf1af657c446b87e7271210c21eac6110112173c1ea803f07f63674b1b8d8109924e9c40d885510be21641aa88890fd24c9458280b10c6e35742b18d508b2b158c2b48c728b232c6c6a986110b9e111c6b5803f07d6216499295f11af50fee1ea84e10bae4c9c9d342718d72320a02cc0091b2d015e012814680130004006805700b200246a383fb04e258dc75943fb8b1616342f885ef0b2109c62c4858d044217541fd82710c1a1114251c025002a05121fdc03d0fca09841248cd71b7a4fbc072960484e30f6c97c881504e21a6434883551c2e2c1477040098012348402c8057001200343d187930d0a0fecb1b8dec87f708842ea86110b1616342518ddf27ca367c2f883fa894718442f783fb9bd20f6c2c585890ce2574c5ec84a317c101660008b1b0012370a02bc03d001a175402c885f07d6015a02cc5890002163430f8445004a020c00a8009007a1fa40588197027e348202bc001089200246ed4001801a000412d805700b2000400683fb2cde375a1fdc1f10f260dfc1e7825f04920b5c6e98d9f2c72373a03dc5892c5d002612d800c800f047409f400180ae01641fd803f00025104b1b84531c8e00346ed80a903fe07c472181050cf603bc30a4001806600fc00687a30f261a1400080071cae106466b4007ac6e00fc019800d0f461e4c3428001001201ec0034431883232a203dc033015207fc0f88419020a33043188cc28013391c20c8cc4800300cc01f96370b2a000473f8e47198a105473192f31d2d000605481ff03e2001c0008e83020a18c474c40078b9e00fc0048003000e162c7208ddb0b52183c339933511a2218440a84310946128463640018002378c3398696800307c40ff80a9020a173c01980010b16183c3188de9198619cc20a93351cc217bc277807b191118c601992f30ce218540778cb1082a377a30ac58b0b1218c22cace8f1cae335c2ca8ea087f718541fd8d968def106422f43fb80ae016422983fb1ad6356400685d12c6e36046ba84cf01160fb437b8d7a8e4311a425243fb9ab2015c30a8d97001a1f4c39083fb1d291c8639087d388a635aa390c08b001a174c1fd8ea307d61bde077950487f7174c29e83fa8c2b016430a8d748d2f378c05481ff0b1607c42c48e7b020a03bc31846158c5e58dc30a40cd819a215a2c9c5cf1d46164c34ad33308d223444308d988c2b00342e787a30f2635ec34193330c2a169446888d710c221746cc83eb08d235ac33ac4151add194602493d9028918c65508aab093e2a9a30ac08b0b9e4ccca6188d48b4b173c2c58cc1198a330c045860f0ce24ccc46888d710c21f9c6cc843125da123463d849f19111656b1b8eb30b16163420a84191ce63b0c097846909de2bf22c8ce7327ca36f2237c62104fd0fee2c487670afa065c058808b1ae90fbe2f885ef07b3353c9f28d6e844f1a8c68a4161842e1efc1e1935b2815016669980591a6a11a469a80a9001a1e8c0ff879303e21634b138d2080f7234446987d10faa100c28f860a80b334bc006858d0b164f9468d824f1a41015e054800d0b1607c40fb858d02c2016469f8d33039a015c03d82271a5e4f9420b8d1b04aa3292113cd4b1a7e089c0458d4b1a7e34b427085d1007e0fb442a8861085a11a469a42278b16162429a8d3707c64df4047cd2305be345a03dcd4b1a7e34b4270800d0f261e842c48d3b0e221bbc03d8c7680af352c00687930f42015c69d87110dde135c2d2807b98fa15745b5405780ae34dc29a8d350152) (ReplayFast.packedGroup 6 0x31de2e385c525ce00bc206851298e31564a7f4c6f843253f2634c43901b6120a62fc6eb2a7d317629295ea98b71b5c1834c578136025c3bc48798b3a21e423a4c538f821c5a624c68708ae040a60ac1890aa130363cf87990d5e4fd25fdc62308892dc62bb84bc80d701ac1004b6b80e6566c5adc26304d2567a591cb2316b32d6407680f11f492d6677480ef1e6d2c8e8ef8f5f01d63eca590c4e109ce419258ecb1d05ba0bd490e4b1da0a60b7c8064b1b96360b7c16e90409637402c17a9214962f2c5c91582f520212c5e16f82dd20d52c1e35382ca95ff163406b820095fb083c0b54ae184520f7c2ff872692af15742cd495592aa255c2e543e58a3e0f9255fc5810b0a322a555c5270ace4172553caa7027604c45784aa7957a04e45a74a9b893e158482b4a95962e2c8458b851d19150be615c82f8952719742e54a918556031c24892e9271d24063df8900951f0324247864d08e9296e04d827e94b31e443cc876e948b1f043884a4382ea0e1c3db820b0aba166c45d88b7117223cc41e88050e024d4417081a6940b086c1e647d396b6122c5b841a982ee06a234cca8f09162a9a34ac51911ea53742cc45a58416069a0d4c20b035113d610494ae87cb1edcac443d5a8160abc0b2c8c310a24d52097c2f505c2357201ac7d303e207dc34c8a052c6a0f540978d051d4e0004096803502ca07340008ebb033e1e8c3c9858d2ca22d9c5ac8e8308923a64341848b16d105963d187930b1a111c2298e831d861a0c0b28e98825f0f5450296350fa61e8c3c9858d0b4a04bc6808eab0002111c22980351cfe3acc3418e9702cb11a43388c4c825f16943e983d5140a13bc0b2812d000201646849647088e33ec67e812f2c9905963e98a0509de162c2c6817d006a05942298c4718d6591c636848b1d4219cc6f4416582fa00d450285a507ca059427a8d8c82cb162c6668165160d16963e983d50b4a130427785570b1607c40fb869516c60734096800118d6163c67e4695898213bc2c58a450aba31aa2d2c55707aa58d40f881f71a0200040cf812d006a073434a8e9687ab2814b1a87d308aa290c22587a30f26162c2c684570d060f5474d8eab1d0e3b3c338846909de315a1eac7a30f261a0c2c68a5907aa296c73f85a51d2d296e2c584ef098214d463686711cf5296652287a30f261a0c2c48eb31d2e19c42c78c8e948b162c2c484ef098231a2521ca0508aa112cb1a86990fa616242c68e831d763a9c29a84572c8e3b0c74c867108d2316a504c0490289281634c87d307ea106a4f6ce0f05ba361a46ac2b101f122be35186c490eb225c477469988ee1a62434c7b72899206640c8d5d05de380a40cc2dd05b2359234cc81904be1a6240ccdd304b63582408cc4d18f6123455047a7838a050a2c9c5931b6a1e9c000817d19ce353c02688191b820b7c1788da3102236a240cc1fb0f4211dc6d3831d05a223523d3c5931b6a1e9c6e08d4f05d211dc6d347a785ea353a2c9c5930fa60fd428b841a8b27164c67387a708aa36da3d3c59319ce1e9c6d787d30b1a115c6de96471b6216962c7867108d2317a2c9c7a71b5e1f4c00080350b2616946db45938b26114c6de4593800200d43d38daf0fa6162c31785932c6a36ccb2384ef1b6219c463645938fa6145c3c987a10b1a1c442c98c4f08d236c23d3c7d30a2e0fd43d3844708351e9e3e983f50a2e206467387a700012066225841a8f4f1f4c28b83f5006a106c0968db703e207dc2258ce7039a067c6d886958b1e2d9a2d2c58d1b6211a42c78c4a8b2737043778db489eb1e9c0ff82f505de0ba416e84f51b8238e47158e1900ca0c2c6c485b9103113d616e82e909ea10646d58e1d1c0a0c2c386834e89eb0b7417482ef0b2616946d58e2d1c3a381435184f48b4b00d43e996350d2a115422384530b4a13bc43446958bce58d43e982dd05de00d43d187930d2a1a8c365886909de38c47558e970ed2163c3418eb30ce231ea434c58b179113d63d181ff00ca13d234ac12d0b1607c40fb8e111c1a13bc34a8e0908960734676819f16de163c70546958b1616242c6853518a611a4705459385ba0ba417787a303fe38946da8e331c1e019435184f5861608e416383630ef100d601a84f50b2658d417782e90d2a391c70e84c708ee392a34ad63509ba138c2688ea71d5638c46ad8e228b2713d401a859305ea396a2c9c4f5006a04b42c5858909ce498c1f1937d13d913d601a84f51ad6139c6ce44f589ea58d46c044f5806a13446b540358fa600d420c887508a6115422384f50d2a137c26385a52c6a3a5468985931dc11a562ea8e831a0a3a6434a8ec28b4b17546808e7f1d2e1a5475944f5a7ae361c6c084df2c6a367201ac7d303fe07c42c688af08aa111c01a963508a6591c08084f504c233946ba8d9710d235ea27acca905ea337201ac12d006a111c3d1879309ea328c22986830b4a335a27ac44703fe07c41308ce51aea360408084f51af522be4578a05099a36041308cc4940b36341308ccc915f0f742c5858926fa58d445784e513ff36744f6c2dd1c3122be6c68ed305be384243ac8752c6a22bc76984df1d7522be27284d91d8d21d643a84d9099a3a9a43aceab098e3aea434c0ed08d219c454a43d98b1616341ec48118386001a3e9c8110fa520661638363053520462c6858b27ca))) (q (ReplayFast.packedGroup 6 0x1fc2d987a50f463e2ca08820101364b92136d2f90cca0a0c5f683c5134e1e643d187910f3e367c1858311262e3e2c5f3852b2222444c84790b90c06184413682bb0b513e2e03e807f0b6616bc20c94110bd202647b3845b005e06342224f5f8a4a2f3a794cbcf0a4a2f9a645ca7505462e2c7898bed15b23d7c6458f291ecb3ba42948bce9e5310647944c8b8f4a1e8c02380811916507a7afc0650102012c0238f298bd23d9c2324f139d862b643cc87910f460d2448a8ee517ce2f3c2938ee9a222093c83f4ee588321c342f44ec39d860d4a76ec06500c60c7a765cdc1034a3b747654ee18f6e0844295859e9dbb0f1476e8ad889e3004c2784edd8b5e16b476e866717160a8ca3f8a749dbb4dac3328a7500f22f0c7858ed7891a2f9a769c26722213b0e1bf8bb706422b647618ecf8d621b045f78bcf2afe04e4425883105f53b2e1a98ec30bce1c342114ec387e217a275fc33f06722b3275dcad70a3e2b4a759c2e1216d3abe1588a729d570b848384bdb95b62fa42908bda9d430ac45364e9f836a030a74dc2a50562298a706c04d1c193a661528ac69d1f0c4411f4e1f842e387a745c8352b5537066e086771d1537066e0911a9d1719cc8804e87ab2e57141df4e838a562ed273dc36901425252739c2b1147539be1578acc9cd71e943d182c9058e0d9409082009ccf026c14b4e61829a2e5a72fc1311caf508c2cf4e53959a0acc51d4e4f827205aa725c59f0272508a721c397059539061588a769c7b0abc1528b809c6b376c59d4e3386364c8c0a58bd90a4605ba718c1311ac538be9a084fe9c5b0d1c56c4e278f4a1e8c0e1868c81ff07e407f4e2581ae199a710d40b26b6214a70fc7bf296e214a70bc21d26c938561578bb89c271c8c9ff4e118b5e16b49b6947f0ccd383e5e986b517a138360e1813f1c1700940614e09827229b2403c131040a201a6f1c0bf074919f6158860914ed06960d28de30cf9045608a859e9bc71e446f18e09176e506459d8bcf028604ec7e84e09a1ba1e643c8838f17de1dd41c68e078af62cea702c139166537c61588a4c9bdb14f49764de98dae1bfa059c6d72cc902be0598003015d378e33b91009bbf12345e14ddba98e2f3a6ebc2b1055e29a26e9c0830159373e1588a78911f035414b467d834a446a1dcc8bd11be19f20d2c1a5077219cc4474c9d871e2fba447c79107962edc6e790c3049e41cc6cf8c9d111d373e19b8ad89b9b0a9c5c54dc38d6a0ce491743b98f2206941e590df219e0ee45db8dc18cf6440a6d9c2910ccd2eae6d9838f07022eaa6d9cb9f07122eea6d3c0d51b2708640834c9d8f321e441bd8ab503d22cec1e7838d176d223e4478ba691af1aec35c8bf091a30484164488f870e0e046c98b3a90e708640e5485d8b46578a0d2c1a5193a217413383f10cf60c842f48db30f321e446e0877490bb16b4127826720ea3c1c4398d9f28f6422c14186112bc6234446b92f910ba223c08490d508964e2c8694c9da1be1e643c8824f04ce421464e8da70d821dc26e0c6c10af636d26dec11f16e136ee37686c69b3f16bc2d68d9e9b6b2f3c5f68b3b17ce1edc6da4da78b5e16b4789806528f636241488dad217e424c1ab8ba70c122ea264ec5af0b5a1e44789806528f636241488dad217e424c6d48da706ae0abc5cf4873a1be3e2c1338f0728f60a0c148908b0c22327443995e29b6f0ab45db4db5a98e2b626d9c79117de36a41c78393176e36c66058b3a9b5f23bc37d4da997de2e9c6d483851b2750645db41a5834a364c6d54d9f852208f400e827c9b2716bc3cc879104ce435c6d78dad1b3e1dc42f3845f220642dc9db86731b2642326d7c7990f461e4418589151e1536b63cc837706f20a446d1c0a104f9367e2d787911b46435c6d38d9f052209ea6d3c3cf283236a4158821d149a299c1c58a789b3f367c3398bef174e0e145db4d9fa43645f41ab8da7174d069605481a51b3e36ae127907a834b1e643c887710eea1b042ab857b0aea440c3398b3b17c22f3c5f68be702ee1edc09d81a49b3f16bc2d68d9f047a199ca3d806900e2120c225841e9b3f16b43cc87a30f220a4414a8d9f06ee0dec55a830b1b1207a404c89150026041c0614d9f84ce367c0238f0a9b3f099c6cf90d71b5219cc8814da99676569c5f74da78ce60abcb0c921a9b3f368c14880bf1b3e435a6d1c5b10b5a0c2c6c4801f0599367e9f18f291eca3d0c3398d9386ae2e9a242d3790909358e10894c89aa708449fc40dd81ba54ca6a7c22d29ad351e15593b09a87084ca424d3f8b8a4c1a69dc02525a131de3718c768d2b156434a4d35807e0faa62ec7ad18b934ce246954a9a5b082cad24d238f6254f2484c735121134862b595249a37147c9034915ab9a245254ac2a3123d255e10589568a37146c54a4a91842a2a420d4c55d035134362e9941c8e330ec438c4d09807e0fb2682c5d9260933f62ae959899f70acc9cc4cf7842a521a485c581121523f63db88fc99db1f2c9b24ce78dc656fa66bc38b2b61334e10594ac999b15d4a344cc98aee526a084c2250211214e3df8852998b035c9cd4cc38b124b8a2c9c5931b7533060f481f5020932f6150898a996b08b41158cb1873e32ae1d2818706f9327eacd825704ca3c4264ec0890c2209ba645c09b00c201949708279a92a09e263ec1c7028d) (q (ReplayFast.packedGroup 6 0x3543c8821d079e0e6c59d87390f4a1e8c05e8635179e1a3409d9068835b075c0d2824303061e4407a8be7043a0f3c12b8bef0f6216a459d8569035a0e8c1aa85af0b5a199c06b84670fce1e4410e83cf017a3844a3d8ad91c4e04c47f18fd5089e23b47ee45a98f2208741e785b30b5e16b43d2864b181602d405d81b5174e066c38f866715fe4b9497385a91731367e7798efd05ba3d1a696c48b159e531c5de42359e8a3bea0ebc5ad034a03d40c1821d0486096c0d68e1128f6454433b915c835b03d40c181ad0f2208741e78ecf1c2d06b610e8e1083533b2c2a9419b843a1e4470b80d521aa56a20c1c19b034a096c12b80f50f3e06a45db8be70542085c3df8b8b035a38cc1bf818310a62cec42790cf117e502c28b8c531ebe2fb20d6cbb704b2090c12b8de3046906a612c8257055e38f45da81a91bc6367c0c1c0d50b6616b43d287a3043202d405d81b5073208040c181ac83530abc71e8665175a122c121825b04ae34b45dd80bf03522cba0cdc1a504b2096c12b80a901ea075c7048bb717ce0a8410b87bf171638cc1bf819b077e2cec4278809219e06ac09d8bcea19f159c5e74e338f321e443b887750d621b042ab8bcf17da1494adc890a9c130abc71e8bb50336367e59787bb175e531c7374d2d9c7a19945d6848b0f761e643c887710eea1ac43608557175e3854292964483af069412c824304ae03d40eb8bb717ce0a845c5823503360e9211ac2a117161efc10b8bef015216cc3cc80bf16760e442b483bf1096213c41a880909ea34b45d381dd02e60de41bd80bd056e367c1818f1d173203f471941d784860abc5da8bbb017e2cbc1d28e3d0cca2eb424581a98726334c45c8805015234b40d4817517662e7cb0b8d9f228106b67e29494835706ac0eb81ac833703542d98219016a02ec1a581838f4a1e8c972957d040252540c18235005d03d60d28e0904b2090c12b8dd70cca36dc2d887910f3e29d45e185870192066c1e5936506fe2f9c0f5821b091a2b6459d8131219e03d45f78b99072e0c6c065901a8337382412c824304ae444c59d8db714ea375c3328bc317ce03242c3848d15b204c407a8b9906922fb43db852b1ac503d610383ab029a059c3fb87fd0ff620cc3ef87ed11760c2407a877d03361672889c25904b6095c6db87912832302c9ca8bef15b22e9c1bf8a75041a444a903c6b11a462f3a889d11317da1ad43d68bcf0a5204e48be511386922e645e7814d05721aec09c954302cd382612c82571c1239cc6f882b114e61eeca638a6c9c130ac412c824304b636dc2d8879118164e5410d93651c12444c1a486c69e8b0b747a2511394ce1e643d1879114ca0b1c15c913b122a3d12704cdb7272a373c3d782b10f22086c9b28c0b04b2090c12d82570b6239cc8898e410d6a38248be852914d945f638088f70ffe05c60b881d902d9444e533834914ca0b1c53682b90d7604e47a3913d27de404a87bc13b27f9433e103856919a6433c45d88b901d61fec402955aa1bf07740d350d58f321e8c3c8879f192a4c5a869c83518b5433e2b48cd326de06b26ebce9b14ea0a8c5c54db79bae36dc53a50bfa7ca4de414b50b58aaa15f2849c0a508bd41fe0528444a0f709941259082a0cb20ccad550518f723e2a808d10505da3f22805d251248a19cc9214fc580da08fa7d9c3c50f4a1e8c9f1808101264f6a712c5af0b5a504471281049f17083ca464c81a1ee3f1417090b48a37146c6404e9f81323a7a7b2d32f063d32067948c809e27018c28a4ee5817e0e8a767c3c50b661e943d180d52822011c772834f1e2608041888ecf29c13c4e03e9411008e035433285b30b5a1e943d18f8b013200bc1f8812308364c646b84ee5a822011c06a8665078a16cc2d687a50f321e8c3c8879f1dca0d2438889150bce024c447841b0402026c9738d709d9f026c4474c418aea1dba61bcaf91882149c61b4e8f83260df2743c071047939ee77f824f1e21399e3868352992b01b47474c2b9e1a093483f4c1181b2399a592cef31e291f5e3dc820f1d0d09c6615848d187d06060a7814d182104d67948c95164a149c640410d8d6a09c2049c1f51cf60a5a03ac6b50f5a03242c3820d0df623dc47787ff10f6079cae3881702d605bc239810d01261c74098813500ea06043eb4ecb832606241d14ec386ca0b2a719ce3303f2553a719c7a50f461e7c100954d063d38b65bb8c7b1a42325a64fc2110a561b5c0a687b70b3e22ec418c7fb106a23cc62d816b05c21bea17dc83105f5322e958867325652c8681d8b2120d520c633d867720d10bee8288673209d09b609c86b905f506960d28dc104da1e444188e1717ce29d456c82a3171619945e1848d0676431a418c79110522edc6458bed1c5a0dfc3dc8ad9041e0efc42588310ff601cc3cc87a30f3e43341279073122a38cc64f85e921a210643779320993f0adc1bf86b105ed322e5db837f0f221e7c38983351d9e2b62414cb6b193d16a6a9b8bd885771eb435a86fa84db06946e08ecb19163c4c5f68ec3078a16cc2d785ad0f4a2b6403f807d04da199ca3d80d7020a0d3c71382bb013202d404e8aff1676120c0ad8131082e2f642918fcc85771e943cf94e1005e0c7c0928afe84db06946e08ecb15b2322c0728f1317da3b0c1e283b705060ad41a7882904da223c7b280d50cca) (ReplayFast.packedGroup 6 0x144c979850ca95f027c13e54ad86421c4aa4dcb8f05422eea7f3cfe7049e41aa405c55503e614522d2c21126de16640ee814d11722cac40285a4834f202c0d3548f829e3e2aa46c8c92ab1521ea7895baa90b0e3c710546997720a845c6544d9e1a096c7b6544597120a845da544184b6090c79254258f62525aa0ec21901a655f28a8c3911671244e10289129b5736ac8a853f985422b1a712c1391c494546880824322a14f5ea3d94249b57096c6d553d184ce093412c9082a79b084462e86b30f02348a2bcc57928e536beae38daea763585437d53a786c609ea9ccc56703554e2629587b70b3d4df65e88ba90ace05d49fd8598a6df508c2cc53458c861a1a531d34514d20a845315345855a0a8c5c052e182b60c7a669c1310726334c2b488bb11721fec402816903ba169207ac0f525c21a1a9a0c2591fa14c1e108858106fe0e5c53381750b4a200c40288770fbe22e423a814d029e16641fa8a6514de145c62f52e18c8603d295cca7305462e227f1ca3b05462b1a7d9ca7705462e32735ca4d1c5b0a8c5944e05a572096c8824c9f94f20a8c5c740f581ea327c56c4de982a213f264fce6b01ea39ca63ac13102722da239dc1311c0906060a687fb11e605bc1338de881eb06046eb8c7517ce31d4332873b0302327c07a4e258aca59b264fc2110bc61e443cf8b991bbe05341938c9f17da1c4428b8bcf0272395c3d88fe298eb199463a4d9f8922304263ac73b030203d42f1862f0f22192c3cf8c750e261c441908517056229945398a6b029a1eec245930704ce525a39dc1811bae03d42f1873b1c2219946cf8c7517da060439d821b17ce377c5f3852b0f6e2cec098833b1ac601cc7b14c75830203d43178c749c231e443cf8db186921c4a6cfc1810e7603d4317879126ca0f3c1e88d9f17ce2fb40c086650e7603d42f185b11b62377e6ef8a749b631edc29583210f223d8c0398fb31ac6005c0248131163a36c41654d9f87a2199463ac64b1c820ac40d48a731823122c53541a985621824539852b2609060639d821d0f22385c07a85e30b5e16b43cf8d9f069e1c440c0866701ae3844712841708a2120a0c0ce6b01ea178c3cf87910e76385c1a787110a5e060428b821d079e0dfc19085e50c5e16d42d985ad0f4a1e643d180d51c223894039891500fa01fc713819b182200bc323845108b2048c71681a92b161fe446d8c751fbe090c9e24c7599062da463a87b10ad255626cfc73b1b3e03d2640c26704b23202735c7910e76385c9a083490f221cec10e83cf01ea178c2d885af0b5a4b8433380d71cd54b863c8873b043a0f3c07a85e30b620354735ce6b0f2208741e78e251c4e3ace58e867b162f2c5c640cc8125c2447258ecb1d220a3acc7e453418f221cec70b80f5069e367e3239340964b367c59253418f2208741e785b50b661e943d18e111c4a01f403f80fb016e02fc972802f29a60e8a99fc06709054b8617082f521794ace35a8beaa0a30eac36c95352b551cee9708ad9267e3f546db80d525c24acc03980f50bc61e443cf873b0e260c847eecbe7179e1efca638e35967620ae10c94648e774cfc6db92b31faa199406a92e101ea01cc3d2864b17862f9c5f683410f7e1cec5ec807d00e638d239dc52b0f7e161c10783a7029e1b54828958b10561fdc40b873b1fc538d67ee8e34a67f4b845db53358f6215942cd5333a98e2d52993c49f09f94c5699f816ea61b15a41c88e20a5c30abc7ea866525c203d27eec2191fba0412970c5e30c5e1e44325879f175a39bc9868e150e261c4429783210a2e2ed424592e0a61b3a0c304862f0c962ed4983c48b260b08441dc52f382aa12f2959d2f325663f546db80d501ea178c3cc87910f3e2f9c983871306424c12983d2b31faa2f9c9798db701aa03d43cc8bed06864c162f28103020e108c0f482190a2e2cec323845908a22fbc2a983912b223882979d2b3176d3d8e7b1826704b63c2a959c2af25654ba60f9831ea5c7053462d52b381ea178c3cf879125661c4428b871306423f543328bad0c5e192c5da848b0a5e4b82959ce150c123f543328bad25662ed2970cbb5176239bc3dd814f0422525c13383b8a5a3154c2a6818d27814ace2458f63a20209647b152638f7e51144294dcd8f6e3732922d43d15f9486e36a84fe9b9b08446e652158f76167a8a0c14d02d5444e3dd859699032c5c7e84b1b96363202834d3e5083d3f8e3238bee9fbb16d42d994d49b9b565c29594b491cf239c53a8dcd176d3f5671e8bb705422e2a7a2c093040131b62908c6c9c4f01347134efd817a4b92779c36f04010ee63dd83b90b3d03d62da80f49daf149c2958bd09d9f10143334e33aa3205aa1fdc20f02620e341fd81709c134b9418d8de3824a0802476c7bf1f1523660c9818b097920ae29587b70b5305bc98686fa856b3b5c5e141d78d661c020d2c2b914cd060e1bf837881eb03d40c181a5043a38920b1c16317b506d60928ec2834b069412c8257030603d40da8bb705422e2c06a8be70f7e041456c82191c6906d612c8257055e38f406a8bb50f7604145668219165e06b6a638bae83371e4410e83cf016a06d40cd4183830603d40d2824304b6075c0d682b50b5e16b433380d70f2208741e7839b16761e943d180bd179e1a34708813b28f63f9215ac3b701ca0a0c15a882b11b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3543cc8da9030651ac703418383d2086459d94050ace2e9c71082bf030536a632d8ad917ce024c5f6834701ea36dc60889a9275e2edc7948bcf1b5214c4703c3531b5b492412d90c89b53196c32f87990f221e7c0ad8d7d0d5a12bc350831f17c21564710837f1b5a36a45d38773280a381a70ac0930cca39bc1578e15176a2eb45d78e738a520d1c30482110916485445d88f30d721bf2730c14f1c4f149c19d8e4a835304e40d44dcf94d634b612c9110982308ac114888e94d71e643d18791289a24543fcce731dd11e2609c86090f6a14a40d4c6b922f9066e39d8ad102762ae2049c1a90cb6024c56c8be7179e29ac32d81390a4e1e4410e83cf06fe385c190866302e21fe4a0888050152066c9cc8b3a812703d432f866318221e247308093133e268c56b85cb02721e4410e83cf01ea035432d865f0f3e1c4435f86492822389c17d4093812639843c487911c2e30441a485271a5a14646e78ad29d174b9c2894dcf81ea2514331865f1286373a049ce610f121e4470b8c11069208741e780d50f321e8c0498ad702723a2c75789152822389c7e682431fc13abe06a821d2696389c77c4e8b8f2208741e780d500e609649a58e271f9939ce12d8eae81271e4470b83490f7634b404980f5128a198c32f89430b96196c3c8879f0e221afc3248c8a9bbf096c9584d2d8f761e4470b832101aa087433186651a59024e3c8821d079e03543d287a30f3e377c769814b0402144c96f80929cc31e243c88e1718220d243328ad1179a2e4c5de87bb029a122c6ef8521179203d44ca86630cbe264c6e7c5cb0f221e7c38886a11b9d377e10887911c2e0c843318e728f131e4470b8c1106920c8407a865f0cc619943cc879f0a2e14bc38687891bbe267c4d18ad7172e2f5c2e58e6102721b6474581710fee20cc44b91569d171e4410e83cf01aa3a2a6efc7911c2e0c8406a821d0cc619943dd8ddf1a5b122ca088107033601cc6968b309bbf1eec3c88e170642197c33187990f3e377c45d889b106a3b4c4a1894515922b4c2e586d902a2455e27e952b093a0adc3574ed38f22385c19086630422561c739d4971cae01cc39d819b26951e265688bcd17262ef45e482112b0e1eec24587890b3d30463c88e170cca0d3c7398c111da6435456d852717d14356294852515ad3b4e33287911c2e0d3c608832121aa2b6c5e28be902721eec2458d6304b23b4a86ac791043a0f3c70b86630c124444121915721aa0c2c91182dd20be4c1e0d8814298230c845688bcd17a23b5c3048c1122220c2c757c24322ad39ce3c8821d079e385c19080d50cca1e943d185170a62056c1008093061630447398adb178a2fa409c87bb0916358c745c07304b2099c9a58e271fa139ce3c880d5043a14c41e780f50f3e1824a0881071c4e105c58b85151c231a8436447ff8f6a182435c86fd11ee23c445f87ff105e377c56b813904da09640b84ddfa42a444c9f882110aca2ae49ca8adc98232b445e68bd1177a08443db86090916167c45d88f30dfa1ac47078b1715574e540a14a6b80e64db2380d2cd04b6445237ec7010efa1bf23c4d49711760934745467d97de4e5459d41d79242247c2e541a98cb63abc7398ea10a4e075c9ca81a90e76050c2d2d05f04b63f320d4c1d7272a196c7398eaf1d42149c1088665155606a432f866301ea1e443cf85a50a5e19f44d289a917b22cec2e5814f0266159c35f94ad26dd19f6332865b1556197c33180f505622484537891f0b96053c35f8dde8b4b4e5432d8ea10cca3abc5558e731c821edc1a385a514ea545459d45a5868e08449c488bb11e61fec3db93950a4e1e643c8864b056219f46f88a6b0e021bfc09985670d621e240b5877103c64c1a0ebc65b1ce63abc75085270cca2aac07a87910f3e16940eb87110e2e0c841a486cb0d42373cac38c1114ea2fbc03c94249823149c1088c109b9f143496f8daa98231eec72541d78cb639cc29382110cca2aac72087b7271222ec4798c11068e075c5ec8bef0d665622608c2110cca196c5558e41271222ec47987b70a4e192c1a3818103ae2e6453a8bc317de317c064856507ea21e22d2c65b1ce63abc75085270cca2aac608852f0b4a29d45ec8bef00f2053c19d94248b4b149c332865b1556197c33180f50f221e7c6e782b10aca2484537891f0b96053c6ef870d0d460f2c9b2837f03d6086c19d8139063616926efc7bb0a4e08443c8879f0e260c847254c118cb639cc7578ea10a4e08443328aab0f2239043db9389117623cc1a381d714ea2fbc03c93cd298e0dfca0c8b3a83af373c33e81d68353196c3328eaf03522aae6ef82b1182106a632d8e731d5e3a84293865f01ea19249ca862f0f22192c3cf8e1103521c4438b87670642050c39d8aab29fa2cea739ce7315b106a632d8e410cb63abc32f80f50c924e54317864b0351384632d865f01ea19243cc87a30f223a84a80853129fe38447b189151b55540632d8eaf0cbe03d432493950c5e192c2978e4103531edc0d48ad914ea2cec03c8347298d3abe7578be6a9ff1da438683caa9fb39cc6f887bb260a099ca634e419c822fb20d4c1a91ce53a867508bcea9e30a845c254e1831212f2a6bc3352b9153562ba85529b5f1b5c6d754c98d72383a9dac8bb117223cc46d86fb0f024ed2a5bc2a314d952d624e8554a5e7) (ReplayFast.packedGroup 6 0xd141c793cc8cfb06ac3c8821d079e0dfc33e8adb15ae1f849ca839715722b2c0ba90f715a11f8633e8adb0f2206ac70b832115ba1f8456486d715b62b5c3db85811c2a2b4462e9249041623bc7f08ab88fc319f456d8add0f2206ac70b86b515ae06a456c8321043a38544788daf157119f63c881ab043a0f3c70b83210352024c33e8b8d17da2fa41d686590b0208445e280cf0fc22e6c0a690d317e24e541cb8b3d175204c40ba87df0fee38540b550d38cfa1e440d58e1706422fa43f08b9b029a2f44567c7b129f91f86049867d171a06a45f68659178a033c32b8791035608741e7837f1c2e0c843cf87e1272a0e5c59e8ba902ea2fa41088581171a0eb470a8bd12712159c3bd87ff27ae200c41e87df06be052caa449a38f6204c42b493fa8fc319f45f48bf10f621e440d58e1703522fb410e83cf06fe0c8470a8bd10d764e246d78b3c8cfb1e440d5821d079e385c19081a9012619f45f38b890cb20eb45e08587019e268c5cb814d159e4e541cb8b39174a08140ba82b921a61f82567c7911c2e0c8432c8bc10b0e2b3c5f550c983f2041a567c7ad172e1b5c3c8864b1c2a2f3492488ef2b8e2e9460590c8934719f44d19395167204c40d48be70356087404986570f224f5c9ca83cf179a050c35c8acf1fcd268e33e80f5134606a45f3899f27ea06ac10e80930caa55c432b879127ae4df41e792b3074636be04981ab0cae4f5c07a8e150d8e4e7429891588cfb1e440d5821d079e385c0d4936f0cfa52443c8821d079e0dfc70b83210f6e1e44325943b181636ba9dac1f902094df63cc879f057e53fc18f536f83560874049879101ea06a49b7865727ae385c29583cf06fe4df49ca86c7273a14c4a649159a22a090c8ac539d8cae19543cf815b063e08b47258d7d0a220f7ca3593f5081a105c06882c1005e02ec081537d8f6e0c84a48943aa6df1e4470b821d079e19f61bf83210a561edc5e793cd271219f2958c62f0d0d43569e68bce999f0d14abf86b5199d06ae04981ab14c5407e1c693889daf2dfc1c08b809d3707a41e74d338546260a669c2a31301264e322876e83571e440d593952832302c1bf899325622b6a4c9c7910356086c9b2941906fe302c9ca8e1501264ae44c98a3b15a22b7456582150aca1c7c35c953a93270c847d993cd193d06ae70a81a90f223a6c9b283cb04060dfc4c98bed14ee2b6c5e88be9167a19642b38133178a12342cc937d11720e5c4028bf1035603ac66949938f223a6c1e581a913262f9c56b8bcd167204cc19f86b90286409c3638acf8ed21a1a4c9c7911d360f2c1bf936503d21edc70a81a901ea1e64325899315b228ec5688ab90cb204ec2b386b927e24ff456788bb02ee34cc44a8ad5084a52d4274499382861edc70a873b067e407ca1d85311326524459d4993a7f64e242ab855d179e26544c98bcb27ea12bc0a44e159c2a2b6c76b8be89c2b435470a8bcc9f6752dc5c24e9b81263ecc95c8e151bae39ac19088f12922327a478c7ad11e138f69b3845a8353024c0d48e9891e3082c9da482f8f321e44ab741a9812606a471e47ff82ea0e1c9ce41a9812606a474d87911c2e0c841a49493029a1ffc3dd88f1272a20bc9b794fd8422149c09c85652c8123c604987ff0352024c74d87bb0f22385c190834929260534a7e88f0a9ff07cc1be54fd98e24dbaa56c21118b9524e1528b7ca89b186c32452b197d22f445f88ba90d761c7c6914daf9dae08446d78bd325622e726d7c5810d6a4f345c98daf174143265e68b39172e435486452b1829a4ac2a1dced728762f4c9c48b3ea87708449e693b516655096114822d0631508e31287e6a7e74fcc37e53b587264ed29fdc2050b3622ec45c87fb100a437e86f816aa76b15a435a9399a76a166a478c2a5165120be1528b8e835306a404987ff854a2e220d4ce9b01261e440d4426d85522ca20d4ced70f7619a47ea8e17043a0c841e7837f26de4e6435c87ff0cf61bf40d488f1105e09641365399854a2e329c4c211026231c42b393f103ba4fea9b7c2a517092a4e3308a929d37024c74d52b18dae3f72924c7ad0d661bea77cc15b1df235f28bec3370861455e1c98b2ea193053436b82051fb93f863c8864b18164e5456595c715b910c610784309fbb04e435c93b09df31ab418f4e5f829a08441938e5e886304c41c684309dd32b442b28adc9da7262c4c685ca9d5f0f8c1ef850c9cdf586caf34e6188b2040a725c22d07c61ab42e54e358a5e1c5a713c2111c95385686a8ed715a1381e35c95e49b53250c4a285ca9b27267c4d185ca9903264c4ca85ca88eb3204592418385c242e2049c65b012636dc60880d501ea11d44d48ad9179e2f9c5db93af06821efc0c18b99029a38d4638c527042204cca1193f083071e6432d8bcf17ce149c5db818301aa524c7ee447598e2196c0498db701aa199473782af176a2eb45d782110a4e1eec2459215116e21dc23a8b9106620534a4b8e5700e604cc6c98b2e88eb08443258da91c4e078c0a7847517620fd462f4da9842214bc7308bb098e3196c0498db718221e643c88e1513522b645e78bed17ce3ca45db87b9068e08446d48b990dae060462e884b11762fbca1d8c7128164fc41bf8be10aae2cec9b1857908a231ba6d4c0930cb62b645f6834701ea36dc60889a9275e2edc7948be7179e)) (q (ReplayFast.packedGroup 6 0x17dc767478b87521b5c19482b90f1620ec42194b798b652d60ee835ea9271acc29285652a750b4e16986fc80eb0cfc29186d5029e01d2a43d32f1af9517e2b5945ea6bb1eb4295935ca7d74fac2e55485880a14525abc38707122d5a528c38d070229425fcc0c9018e2fe2a35c825106d51a61779052a88b085c2cf543b91b61d1208ac7b70daa147c08a53fd825212f29fdc6b50d722a8a530c38f071a29829fcc30d06f94ed69b281eb063923f633d88fc90171e643cf880a9d871e943d1879f063e08049ce8ec2a74b15a4a43539d8f4a1e8c0908de2a7332d4c60d838b1885487690e82d722094dbe86b920905be497a994d30d164d4bc6280841ea4bb17dc2084673a4ba19cc92d52cb8d460b2295cc0d7090542be8578c1d070e2d52959c7b70f7230fa645cc8b0cf619dc9654abd842e082c1088abc81ff07ac07f52b1988a2d541c58c1c9d173abc7454b4b87020e341c78b4aa19307ac86450f795ea08145a950df823a437c0694dc3871e370a86fc5c5059142be1c68381169109063d287990f461e4412040998132025c1004f458f4a1e8c14882931e8941963d287a3170e52bc9944fe3824a0d941624fe18c4a09f27eec2b92a5509069e582409f6704ec5614ee583d253ba76bc02d005652049fa4ed382b6392c18f48e186662382735c1eb2769384e1a28e12901320243fb4e138a5219f26f8c14b063d373e2c08e1312ad327e35a87b7273132062ae817725e12f761f195b314492e1e312827a95e3122c5f94acb829e1b54294833f1fb929ae36a814f2c2a1bfa470c7ad11c123b62948fdc91c3081429481330d66334a464c71d1191225e3cc87910ee211643b948318a4a2bc23f0c30b16391d360a686d710610c0e169885283af08ac114822d2abd06ae1ef83dd083506a66f88b3a82e7040c0b6c4570845024e0b98bcd012606a432b81d702e61e440d59445043a4f5c70b938d27a21954ab88321069203d46c98ad70f3e04e40b685170a3a1c444708bd682db024c5c48b97046205340d58a6b02da14bc3fb906517ad05ce0d481ab03ae1a1c31786570caa024c07a87910f3e05cc56393f91b522b44566938d1c2e08741bf8321069255c456482310c8a2b743d885650d761d3448288352b562b4c29787110d4214440a581f306064ea415c8aca82e706a40d581d70d0e18bc32b8655012603d43cc87910f3e08440b98e170e261c5c7f088970d621a8c35f851729361ec42b2859b1172236c3a6837f17560de495993a482e7075c0b9834b064205cc0d481ab0cae195404980f50f221e7c9c6821d2ae21f8428b85270a421c446408bc911c31a8435f851103e607e49d48ee502091f8604981a90356195c11d87e106fe23b45ee88e1170d2f7664f8bdc972b2e54ad54c9f84221a1c09c816b0fee20cc56784310c8a2e725eecb930db208c49e88309172b555cac54b8784221a1c5e48b95027208c40b587f7106619141848bdd0f021aec69148ed8356561c470c52f14d51f863438b8516fa05343228acf171d10c611895aa82e706a40d586570caa024c07a87910f3e05cc70b87131b461a8c44b4173835206ac32b8655012603d43c8879f06420d247f0889702e61c4435086bf2632526c7128b8682e703d404981a90caa195c0d58349112e3f8419086870f321c342978b87029e10c410c93d72ae24df404981a90a4e195c10c93d70fc2084409c816b0fee0a841d681a90432160432c8bad173e033c3ef817302fe2ecc85780bf0aee0e7c0e847e197023b5c9e888ec88633f8429384310a4e0a8486f87e113461914a4d443197022ca43df8430912f4e7476941d781264ae40498fe311c23ecc293809327f606a40eb8a6303561e443cf889726ca0f2c389821b06fe1afc7358c9f064e268a44bc52701264fec0a68211064204e40b587f71066225c53583210352075c2e385c50356024c07a870d0a5e4dbc36c952b256213f2470c0930352075c531865703561e443cf83491b461a8c38941a983522b645e788e11b9d2e2e05b810491c343dc04981a9171606ac3c88e1706420d245cc823117ce053409c82110a4e05ac3fb87fb106622ec18483030efa0ae49f888e09b9f024c6eb4b8797620a845c34a6b9b9e099c53553fb96fa0a8c53249938f321e444c9539d9306172c65e898093070a844c15389842a12342cf50df96520a8459749938aae264a790c2591e4134ce2b2948491c32cec6058ba6901305dc3ef46678b7216fc333467d8266083c1c8856b11c2212c42787fb1012437a0ebc0f50caa195c0eb80931a6619f29b7ca6f05462e1a669c14d0dae4ec233ec6570caa024c07a81d719a64fd20d5c1a90cfa06ac56c8ad715b62b449b7949115b94dbe56682170aca242c46188511d7e57220d5c67d012606aca3452b38fce330280fc7bf066e407a958c49d056e30320d5c67d0356524487b515987c60f7c6be8998a1ef024c7ea50d38d464f1a857c57b0c8a2962737c38d07022cb23f0c37f070e1f845cf41ab8cfa024c0d594449b5f1b148574da386360c640ab823c8fc30afc1bb8da306f106ae33e81ab1cde06a43f080930f6e0844a4d8daf1fc353c45d74daf8d66159462e890b0f0222e446d92b10e892ea69868b32835706a433e87e129922ea40d582191b5d2ea6a6486c71d7e050c39d8353204d1f865db8bef179e) (q (ReplayFast.packedGroup 6 0x366c72c844708753ad608f802e8877598c7688d9b1cb201441ee85870b0a1604b32843d087610d44fa8c4b18aa4b9cb338ec509823ad425783dd07e24faab33cedf1b3639642c385850b023b6c33884190826124c66d8e7710fe1f44ae85665acc63b7c2c185811db619c43438c8eacc7366c2248e58acc3161c2c0888d2c5e12526cdcdfd1b36161c2c0888d2c76215c44082b1092958ee2c385812c75595e3e283caacab024c14e9572a4c7085c93156539c86024c35356518d7e1b04549564f87661b843d450098cb655b27e1cfc305ea0b7c804563d8ff254f2aaec6e70a2542ce1b5955c9f873f0c17090b2946f196c984963d0531210635382c686c305d442083609423284450986b9146d284635d86b51421593600e80d9047e4c22b24c0791649591e35486a50f51439626590e4ac8b1384884c4cf22113f3e27084e71f9d590e3e59426ac7b036413f563b911a58bc2495639893658be44188588d3b1a7c34e87a8ac5b1cac1be562b8e3a157c3a2562786f204ac39a872f096d50be067942eac371b7436d85caa87b0d04a1e54158f8e505436d86bf0e25586636a85230dfd585636f9611880a4e040fc8486a6274bb49898d98a8a7084c03c82ad28a603e2b05c2b329e150f603c82ad2b1650f49aa521b829e148c90d56038f92385ab00c7290e4a1e5c2978a450d824bcc2058726abe31eecaf855ff8f821dbaafdc4052af557c610a84910b3d3e1e1a293549eef3ddc1708f86abd718d4a6180aeabd30864439876d0399579e35f8a44abcb1b7c28955d3896a15521fdc33707f55726ac39559aab2097c129906eab8b187c22255bf8bf61ea2961c4c909c24b0aadcd5c1005e503c032829c9643504ca008b20a27f090c12b913e853f08a414f55b58abe127c96055b18b0e0eb432995e9051956b6a2980f6ab4f178cb088648ab4b0f841ee85c10b66192422d559f8d4212daaa6ca6d175e0acc5e754ff975e0e045d05413a9fe4a4a9fed54d28264ff2a91d523238e47ec2739000ab33138c8e155958b5a16dc324558f891e570aac3d1a717b6425aabfc55f0d664fb2ab8d1c723d6134480054b58c3a1922183c84b108e20d441e94b5060d3d960ad8c5f26323a1c7b2556fa45246c201ac035001955b63e3868aaaaf067c0d18ff2a7330f7caab4ae986820cac5744c17969a305c1c58c2c96f70e145bd474b8e964e62aafc2912a49556e3dd87b118892bc61528af096a3159c2ac8b509a37156468d4db38c4a36ca948c5e125214bd60e292f4a5671ed495952e386664b8a77cc6eb1df115e639485789d0f17fc7434ce782aa339a90ac3992ad917d62c385f49e27019c7894cd399a64852aacd133048a42a275dd58f21492f6e124912482c72f6c0b18ebaaaaf17dc2e546f58f6e166a379c6f10de61bd48ff5135849244d2aa7cad1179a14845e4554da7fa136c26e9004aa972e4c1188b8495a714642938ad2aa93172c6d48d930a42265aaa1ca1b1446127c5074ed39da64c62a1acdab286954fe2028c5e961b2c3463d553da14a47c41249130986330cc5a7855d186154de9db845caa6b42948fa82f51ffd54ce8fd918f05c240029f4d3e929fd54960329518aa2315b445888589227182448954ffa58613448355397a72e54629f4c4cf09ce3f2c1249058a4df3f2ca888fd29f97133c2738fcaa28b49bc8a2824921c14d66a7f935927d13e567d482491f29405e80b91b6aa47548c80284e11fe9548e27284e323952ff615082af17f950d685091e3049244ba80bd0990492449a791cf23202e0984123915a980317e411d4b0d98022c34636c519162930062938c6c97ef2fdc15082af18013cee3dd94350cfd39ee73d8f3a91cb2394a7855179afa14c26d9c5f91b653dce7b98f3d9e7a09848554ecf9d9e2ed2a77d45711cb2394a7754fd812a5802a20cb3307062e827b4c4e109923da2791cf231e1e09247b753d189162cc280bd11704aa42027a6cbcf179a122c5de4e7ba7a2510473d4f258bba447278bd017204e133c80e4f1184ba3c5a77fc7a50f321e8c3cf802f29fa4eba128c2511e4a3c4477f82531e093c967a6825f048a3c927a6d5171e990946a91826904a209748415523aa4641cc12a90ccaa470984123913ea52317642e9911a8bb717542ed85e1252154662fc823caa2f092478d537ba6f6177c2f091caa48f142c2aa5231a462139c2689246a46348e42699230aa2b3f2c7e984cf1f855446268910ca82747d42738ffea7fb472c8e284df1fe93ceea098f3b27fa3c02a09d511282641baa88c261048e44caa80cf3b04be3c02a7fd3e909a6139c8e153fd84c2092478b4f1da7fa3d4478382491e394ff69fe90dd04aa41d29fec24704c2450a9b3c86b085d3cde79b9131048e4292169c60905a52fde61f82a517ed43de79b90a504c247c27f0c2911fc13a0e23c9366957b1ab49fe420984122af2669c7bb11c521363de884d28b130de1998cd2906330dc7418830957b2af487b42d38f720b4c1e15039a0ae133c81c54fd82461abaa78c7bd078520c64188af4a9df1ef433f5359a6b23ff2378d1a323e21bc48fa54998f765262767cecf1671532621a84829dfb2394a2b4ecf87062e92611c0b71df92d1e1ef83dd0839082655e820f04122b0a3a5c74b070a0e445a3474b98460e0c5bc41a78e3e05d40d3874a9087) (ReplayFast.packedGroup 6 0x21c473283e710ae220442a8861082e4faa438ccf51bf239722f4c49911a610ec2e885870b0221c42f483e710aa215c3e888812be6124c33d8ddd0b0e160421d85d107ce215c44084930cf633a42c385810ba20f9c42b8881092619ec68880ed082e32ba2f4c43b11a6126443885870b0a33cc6c58e3b082e32e472c887f1112129c72285010bd2347a438c44d10e239342658e4509ca34ac08f8cf30b0e16142c08cdb092a21fc3e895f31c76140425c843518a921c62e884e11a0e00fc1f5885510ae1f4444095f3285a105c734449991a610ec4418871089a12644508e4909c23ae2450c5d10a5a135c72648718ba21174650852d19e638fc6fe887110da229c43188811a3a57cc72c84df098a38ec65c8d2b1c8a012497585771b09220e2e8845908a222842968e4d09ae220c0268c471ad122862e885870b0639247408eb909c2347c1f3946310aa21842168433010611bc6e448838ba2161c2c0852d1a3a38fc72688a1114a218444188b1086612544678dc701ca065c31c449991a610ec2e884991c92340c68880ef1bdd1266469843b0ba214b468e8cf309322292650ce491a0637e474048d391a6335422b84491942340c7408dfd10da218c4408e59198e10546ab4ca1997621fc3e88861197e37f46504cbf883216147528cbe9977106498e886d10c6328472c84132be632ea650c4190b0a3284ae8841319e94c7620c931ca85b341c72c8ccaa63b4c749f5ce591bfa32fa98ec5870b02328424a80f119d13a96ae884131cb939662c385811d49343e2c385830b02296c3f3946325fe316266ac8d31d82161c2c0841919aa104c73895f310ca220c72c849491a710ec2c38581263a234c26b8ecd08aa111c6878e8d1bfa21b443188812be6125473880ed082a3352469d31d0876161c2c08d1d114a220c4698492a63b115c22984490876161c2c0931d09ae341c7428dfd10da218c44095f3092a39a4076841519954c7621d85870b02347445088a50fa2218444195f3092a124c33d8ce91bfa03b472e8415197d3b7e69e84df1d7134e626b84e51a713b6e30f85ca9da3220c4324ea581da12526a4c4251a9139962c3858110ae2204249867b19d137e601f8dfd10d60faa6f5c4db09ce133c6ec4de199ea328420b8d029bb316fc30f8e7d1cba3a04ae78d309b1757cc4328499910637642c385810cf603bc24c44338b0e160c04a8619086536162c385830b0a1604642840518b135fe440886c9adb161c2c2858118aa2afc32c95bc9aaf57cc73248cf8b0616044674d1d8b0a1604ac648d38cf637e2467c4d70add22162c385810ce2124c440888511a6233c31986350b461ad4305405587e20152671c4051989311e17a8d2a80ab0154728805507fd1736af98e3a87ff35a412d8dd880ab10ec02a83ff0b9917a621a8c468b9b17342c385830b02338c42a88570fa2218444095f3092617a433d8425085a000c04180951aae37742e68d9b0a5a37ac6f785b10b5e573c28084b728c609fc17a8d1c9aaf161c2c085cd19c6215c44084930cf6355a671c88d07ce13846c545e98bd235b4b1d867b1bb917a62e6852d1bc236142f48ea52c8a338c6bf4ea5808a58ec6cd867b1bd536166c2963b0cf637ba6f0cd732c7619ec6f045e98a0216c42d684b72782007c21a841087ff015421d85b10b9a17a41ff803f0a5a366c1f588550fa22184af98dfd1afe35b46b98d850a86140425b43ff887617341ff84cf19c7129c3ed885b07cd0ffe2f48ce308b20ffa749c8650fa221bc42a842d00060faa1ffc43b00aa17a467185570b9a161c2c285811d4a57cc29683ff09ce4c7442b8881092619c47588ec11ce2228e2808c6a8a5b16142c084db0dde0f9c451852c87ff16c42e685870b020ffc1f3885711023a4a752c5cd0b0e160c2c088650fa2220c437885509260fac3388003085a35221ffc5b10b0e16041ff8e93892619c47588d451d82573c73843ff8b6217342c3858310fe2204430885707d6000c2168e9307fe113c73e95cf1cb917a602a85e91d4a58ec33d845919d13a962e6804507d6598442a80ef10c237f42268de09bfb161c2c193ea80ab10ec02a8dfc9d27113c6984e7799fe337c67a95cf1a0539660788df89bfb17346688dfd1d92138468880f11be937f62e680391b363ab42d88d9127be35042738d1e9b23161c2c185431d12233442a88611db610b476a808b08b2342a02ac0550875347e2c1858118e50ffe26d84e11d723a9468f8e8080ab364444688550fa2161c2c282f51a8237f402a806707fe39b26fec5cd008a366c7568049111a216c459885510c2160c2c08dfd1d9213842b7819725d537f62da85b30b62161c2c18049023e4f7c0178543010610b47444d9b899e0fb4a1684a69a933b34687844f1d19129e2c185850d22129a688c5870b021254b1783e699b703bc6ec409d813a00ba443c09b005d025e04b809d25f510ee6cd8e59087635242c385831cee336c6fe887f110e21843f48edf1a2203b476893eb1d253b4622389031da13b7e22b8edf1db6112c7494edb8b0e160c307842a9cef3b6c6fe887f0fa2366c72c95f3082a39daaf9c5870b0a57ca6fecdfd1db54fae045842c9d8b067c2b7443b9db6366c72c843b1d263b1443f8dfd8b0e1604249867b1bf93b162c3858310c210ac216860f01163b7c22b8d108877)))) (q (q (ReplayFast.packedGroup 6 0x583c64c84de888716142c0824100062afc21d8b6f0b063214221838918421cd466444438e7216142c0824100062afc09c843b16de160c64284430d961a7c6644443800616142c085e70bc635b464484431caa351471b960f038e3ac42648ecc888719dc3388df4887716142c0844318760ebc09981970d621e140f081db0efe050c26f843b1919137e2c28581142e28642c18c850afe1ca4b28964f0f52303c38283271a49110e09981970b0a160450b8a190b0632143c2857f03c2076c3bf8443191a1ca4b288143066e326469287050f51110e358843b872610ea20ec3910875090612081f9088610742c1858119221b7c2979380883b16043bf81e503b6160c3c380030886101425380030f0e160c0ed81e50efe160458c841d0dda38446be44a78d62179c20d841f0a2e01cc58c833f0b5112663cb85091141110e221843529ed110e12081f90f3e11fc289852f0f3e09040fc847f0a2a12c400186a107c611f444280df01b607d4b098ccd08861b0c01785e708be011c20f424184821014a6444438b6a171c361443b8ad6544ca2f4241a8c2110c120851700061ac43c3858303b607943bf858107c214bc202843b143e324458c8487157a2a4c2f3841f00e612642d444438482000c3c3858303b607943bf85810d4210ee2978405163232446be841d98260ccc476424180060904a7d841d0d421014405441d8f3e1014979440987c2178c76d4241a5ba1e6412081f3086a491c24142418f3e4e0202ac7910f1e584201cc5b90b7a103c45240038072000c21d8409083a110c2c2858109be015422180390b0a160445340558886090401c80550b0a16041f1888b088616142c084de8813110c120803900aa16142c08409094e137c1ee85850b02222e63584af14162292253c0390886000c204843b094e222a453c80b18d5222e2c285810842137e2028c6a894f161c2c284152af639b475684a71116218c1fe93490bd651ec6dc4409916210ec02a80390482110c453800308123af426f8d40881310d41ee85850b02014408f88cf110a10142048a17005e1cc4a9348cf823e01442bb8146916310ec00188cf0072000c75e48a7888609042038661086a1202221c5870b02000c01c88a71162110c625843b1d7a334474484d71d9211542298d0b1daa03b40199312919f131475644438b0e16042218c4a919b063401744439162229c2c3858113ee27d42c28c55048200e4001805508763af421084c5081a102c75684b1095e150c2e58443005e014469c8ede916300e421188a78876000c01c8241114e161c2c08c4b083b107475e48a78b0e16040258ebd1896135c26f84c51d923504756857725d522965498481090e11040fc955d0b9522860fa847b0aa9090601c85870b0616142c08241190a31646c2880b8a1e14340fc879f090d14b6a5183be883b136c72842418b02160c639803900aa10ec2c085830b0e31646c2957b17fe16146428c5f1826287c1f18c690a5a07e49738159090e0fcc120841d009208c47ed452daaba4e043cf86e3090210dc2e540398876160c2c28581101600e42968c8490ff1204241879f0b9b07e428a40398b9a000c21d887f114200e424084830f32228e0fa8554914321fc2e688a30902173443f88a3110a15d445048a39016000c21d8413082e394466885dd09c2364476448a190fe202c02a843b0b0a160445086bb191922861f184af0a5e2a4c51586b3145d221624084830f32542a2a6c54d0a9e1e64a8e48838326522a43fc80b087616142c0858718aa14bc35c8c6090e315d42a6480b8b9a015443885870b0616046258a0b18e62834202886f101612bc54948718b0a1604635486f89024bec280840f03ea1cc42aa486d90161202398c72d0e62172a432c65925f517362c385850b02173421a8c5510ca173421a85870b0214bc63048658b9a10d421d85870b021ae462545cd8b06160463985830b02173464886b9087517a606b84868b9b14bc2b6c5850b06160464240398826105c6688e511d5a00e42ee8d9a8a5b14bc35c8c9089330c84219c3332646304a1ffc0190056050202bc01500ad000e21d85d1110a10ec2e888d3000639542968ec107fe138427384cf1d9a351475884330a0239c4af987d10b9a215474683eb007e3522219c11f0972150c97a845e87ff174472a852d1d8216142c083e710aa1f4444495f3094e39c44518eb08007234c001849907fe114422c85170876174402a85870b0616042f483e710aa216c42b87d1111222cc44095f3094e124c33484331d0a15b439c86491bb20bd46b944338b0e160421d85d10bd20f9c42b8881092619a442d88b310aa218402a8583085610cc3068d0f0c92372c39c856c8bd3174427084e7099e3a1469e8ea90b9a57cc73495cf0b7e105c6878ccb1b96233443584328b9b161c2c18e9280071264469843b0ba2161c2c185e908ba21b42e6887f10e257cc43287d110de21541f58003007e10b467c487f88761744267887f0a2e161c2c083f50a02220c33484931102215c1f588cd007e3782441c43b0ba2133c43f84e700aa220c6fc8cdf1cee047c2df84b90aea1922441c43b09ce01546f58d310c92047c2ba84b890ff33fc6fc8e7c90db234c2f4849910fe17366798e3f1bfa21b443188811cb232e420b85cc90ff17a424c843b0ba20f9c42a87d12be6) (q (ReplayFast.packedGroup 6 0x420c20b963d210e1bbc6d5867b19a9335e7c18ccd807e333266ac093179e55b45e8456d823a0124116806707be001c04081bb038615b2668c415197e089c84185d307ce215c4408dab0cf6105cb1e8067012609ec1b190711992421c1708fb900920204072849b0b1e59bc8404cc98c42178c3b486490d161f1c3634cc7910615f2113c415197e36ac20b963d04b6090c64c8cc7044e4484115841500ce0f7c665914319924edc0528363089a571489d95b305ba22447f24ccb801a019c1ef82ef05e20b5c7f2915f2276012458292d9023a0204003830d28393326310809304f60d8c89d82dd05be3f948af80490bc60204b3787690c92501cabb845c84f7188413d4227911a215c440885f0fd2215497c824304b601146668f9708a232ec08493a3054a0a8c1aa849b0b1e456c11391430eda07241d1422786ae0bc489d822722bd331e20a8cbf111a217c3f4885510c2090c12d80451b56119c66492fd198e32ec6659121199a11447cb4ccd81de5812665c0a52ae5331ea7e91212aee331c7cb4cc988ce038423d80db197653f4ab99120998f03bc9764cbf997e41dc12790ea997f096c121914a997732ec12d8243229d32ee87d824f20f132e61278f9089670f7c20581550a2212cc2e54caf993241cc12790cc99431f0c3454c9984b644fa648c6a1081114f62e980ef0a7932363c7879f0d1509ee237827b013e0a72642c459039d31a662b95b884df03bc01f8089015a1f943f492f910be09bc2d0c5a107d5316e87e867b2221315613282572221311e6ef90fc9843148c0a793152435304e32c925c981f035414e486581ae219252dc62114b52ffe32287c3268d2dbe0498684968b1bac9704b19a32a0b74802469f8d3e43ba589c54315792afeb118d94945f10142f44a2b87120ae4aa395a12a550d761ae93e4943f1a842a184bc942f0b7c17882f5200d1e0e3c182dd05de483a3c1d02f05ae404a220c49f0f0611024d0d487264523e62d785bf0d9523d65a58b571689238e35086ca91a7138468448cf8a863532466c5bf097922c62c594be914f035441548a58d4e0b32450c1432a4522661a9932291274c040a2489180923ad2445c59b09d6224c45c486f8192563a436c6e50b3b0d4c18e45418b3a53742a048678f960f2a431c2e1215920ee10e9478906f1f2c70b482d98021a2a40fc0930d15204e2d685b90d9500461c480108a9b1f242a6480b848a091c79648099e2244923f9c3490dc21c5a3edc2ab0c9e1eecaf8849111c51f662a284b68f1748c478b4787957a35f23c2c49f2b451dfe0b8820f29d91d763cb85148e8f540c05546f988ba5714232469f9f86484c16e903c8d37540c05746978bc2175491b466b8ba63c922f6c03f0a7b14f405745cd853a3f522d5c46902f115b60698104853f08ac14f435da6324b7a182c3b302a6378c17cc6e106350b4e15782d285ef00ec0ce80b08577083c1098a4683c314ac0a7943c82f7555c7bc81a11f3d04f609e8d8c82f34d9c446413d8d2e003202fc6910959004619482b90dae1c7c3d686b50ada20b447788ff05f20bdc15d86f90e921d1c020822109b2173c182883f19ae4d441af835d03be07740f0817902f6184462d878b106e20ec33585ed04c20924008813d0fb21fca008c52b0a462684008886710c61f6c02f85aa80230044448881300bf12a434d4011903e0044137805f0ca60ff2182c6b50e3e1eb415c83290ada1b5c47786f9105a0bdc41a8249060915b6419883d296d144e2b4820b2a7513f6af8935b2c15129e2af88f488831584a86443b8dbe1432219c77d0ef6127c27e853f083b22ac44c41e5901205aa0edc3b50cc61ea204ed3f50d1501560c888cc8073011c04e40038006161c2c08bc0800710cc01c805503ca10ec01c878d00061ac43c281e103b61dfc2c2858108825484664875d16de1b0c6468c6b0f9230ec20e8b1289331f1c3e186c2888310cc0f280390006179c2f184230f221e3421a8cc925f6117c06b80db2ac510ce0f2803900061c24a90875d0d8d090610e83c883cb00e422081e50b0616042c28c8506421e443c7840504822c6455e843283cb1104376843b00721e4400186b10f0e160c0ed81e50efe16142c08c85080a015424385171632035c37d85a91552129c47c80f10d8621441e187c5187911062b680390f22000c2c1858119221c24b0a443b8876000c35080390f221e3c2c185850b02321420282408877000c35080390f221e3421a848111424bea120c5cd090d00e6001851300721a84120840510fd090612085830b0210d463940398a2609042c0880b088200e4505843b152610d4437443b8b020904001869f1016178c9858c7b086a000c2f185e70aae1ac43c281e103b616042bb857508be2d9c63f80a9072610ea01cc513000600e42f394de8073144c4058441048215fc2c08a0b007111061f183e107be21b201cca930072229439885cb08824bec0fe84990f51202e1208d1e8d3f160c120858118e6144c21a8405110915361a48a048a2716142c0824118d5142634f86a11829110e0c988830976110a21dd51b2755090621d86ed00061b1c2c185810b0a090464280030aea160c2c08585190a1ca421a92d10d42153226fc19308871cd41bc443b848216142c08b1304822afc2c185810b0a3214001843b16de04e42218c8d1986) (ReplayFast.packedGroup 6 0x32442e68bc3874a589a0d6cb2f035a2b325c5c5430af92d2603385ff270a325474380d52bee09dc0798025082e2dec049945108de062c100821901fa087420a8b4896f7186c31094509693009420292df263212c4ae28313045212cc2f185cd0afa117233ecb39176a2b5c5f5867d1799221e12d910e8b9b29141a942779d0e01fc03385ff270a08a41ef802f0126514462b80a5090a504420b92df26323a1c1ef806700fe08a401785ff01aa4e14afb807328a209cc339821904ed1046933825b21b109de190841104ee40241a94411855e2cbc5da8acd0f7606b213bcad9174e2cec5db8be7280a2f3a079c415082e019c1ef85cd19d203cc03f827716f633a4208841701ea17fc9bb8c95110e33e4095488781ea10442ff8067270a2d2467480f301aa0ed4190868700e6048c10e821915b22f9c5db8b3b0f7e376a13bc0f5005e17fc9e78277270a024ca288c57014a221c2424b4996922dee67480f300fe0ed42e6841700ce0f7c0a18145030a086408f811915fe0d7407a4b499b82104417d80f504b64ddc16e9193243103ce0338081171603cc6e08411009203d417d937705ba464a557d2b1155e2d241c88c24955f0e0c5bd42b5856a29d2079cb8b08220c8434383f500e603d42ff93cf01e62abc1a48cf317ce55d456c848d18422f0c2028bd899e71a1c53a4aaf8d0e36da079caaf01e629225c5c067171633ca67fd21905ba413a679ccf301ea4fbc20885ff279e4ddc3438415082e36dc1a48c4702c64c6422f8465143e2c72679c06719e533e60c58cf5aa520d7213bc2770cbe5142679c047010133a674380f499bf1b640a7931529112abe108820d155d336e5a2849b82524c62208c4170822101407a835d25be4c8c0948e8709361734343806707be4cbc6db807f005e09cc668c09328a1104620b84110a3731546d6441188221a1c28d8cd099af1dac232451b8822095c6e086870a353346805851a999b23e42224ccba1ce441c2688fcc9913149c6444c858a3234ca208c49b0d0e3214208491194920ab457b441181ea3a1c033808101aa10442e6c22901e9104620b8c1f122210442e680f49993055411345cd882e307c24d868707be3a1c96f87790c5636dc13f807f1a9e4b9417c4411882e307c488849b0b9a104238bc7170f821b2a2e6c6870bfe1732208c417183e4bec24d86870b9a019c208841707be4b7c1ae9323025200bc642c07f1b6d244620a83df002a009407a85ff1d0e244462b90930ef1307e3cf87910e2d176e2ed929121da173c8754bfd8d7e1b042e5449b893603d25c5c0170101126e20b92df0936233e3e487f28937105c343849b1716233c5facad917ce0cec6d6852b17d9233e0248dc1119e402a5c5c0670101126e1d783df00fe087470b878f0f221e4c07a82291d0e4b7c06a941128a2315c704849a919f0ba417d4887880a4c64232845f0a8641fa42ec393183d19de3c894508ce7048c24d81048c7348a433946338dbe1bac1a745a38afa11922b6c5fb0dbe104224dc22b00ce0f7c0238886858708745c540f5882a105c07a963d1b5632fc24d85a30586090c2b686870c6518d620885b7088918ce33b8bce8adb130c26e910b1b4a3f42161c5a31b5603d424d8677082a32fc94884172c7a420c4468859264a18cc3078cbb0586130c26e84d509b6454c7f2915b119e457a161c5a32106326420a8cbf01ea126c6d5888d0cee4a4442c9325266244841158ccb228618cc3078cbb014a18342d388551112329c20b806707be18d47f28049112200bc2b6808122a6042c08d8119095a0b0c29994e48c6b0b74aea913a8b47093c12d84172c7a36ac20a8cbf01ea4a4424d8639210e19dc5fa83e710ae21643ea93250c6618d42d1885c97eb130c26e907d1b4a3ee242ec60b0e7236ea31cc67709b61bbc1f3885710b21f54992885d0c15126e24d824f04b6421224dd11b04864572161c2c3069e0d4c5a2821d15fe1042161c22708222bfc10e834b05471b8418f42278dbe144207ac415082e03d4b1e8cbf0986135426d8227049e090c88591170f3a4472113c22704b6454c8ad879d22bd089e843907d0f3a42020e4cbfd17ea0a9461a41098f8e027207ac109044e093c20b963d1b56072407a9091050a024c14c8459222e163c5c440f5808e363c006806707be08acabb809b14b600bc0c586390546062c24d829d278e03d416193ae8c730f7c03380470456026c0178a5b2aee363c00681bf06c634ec31c849b053a1da407a8efe8c73296c1b186392aed0726084824f044e105465f8dab082e58f47c8803f01de0fa442f87e9199a42440e491170b1e02b453980832ae60354b2a46398526332458b449b853a4c2407a944c8393042412782271b56105465f8f91007e0fa442f87e901de02b404586388213089c20a8cbf2106174c1f3885510be215c97c87e91102072483a90831b56164c6538415197e0424836849b1f0600fc077853d015a068c04590810c73113465d449b808e55dc04d965503ea0a8e0f680d529ea321431c4109882a32fc6d584172c7a33347c1849b054604242288cba8937420c33d8cdf0935072620a8cbf044e420c2e983e710ae220442f87e910aa4be46d584172c7a33448368cdb19ae1da4841867b08a232ec08493a305460d5424d83a30b1e07248404cdf8b1e11648404cdb844e))) (q (ReplayFast.packedGroup 6 0x26a44d88c990f5e251448989ac8cef087401485c1074609fc33b83ce9243172403a898d10e24e4c1cb80290b8209fca2887a301aa52543e28e17043a0ed401685bb032a325410045c9914e01d651585c900ea24844b2494d872a347a3c1ca170f05248649085c50af60bf401682c90b8a16cc365801b005a4f742a681452c912356106807911a901d62e4898d145601d44a24789862608fa2a6c5c50b6617042dd8da880eb248403a878927ba25344bd83490a9925ee00d802d146e04fc03c833b1dea3c1417782f51e921dac7a7494da72a25ea3c4c07512424e5419f80792c8625e43c489708a9b4e544b44075924212242e285b30a9a1bb436289b127ba261c03c86b507be0f8466c8f5d1eb63c5411083d313224564238846900e9153649093dd00f20cec2e2802d12ca261c4d683490a9a3c140e383951dea0b2c16e8f408b9326342e4894c99db2c64856494d832e00a400d80c30b6617041ee83e12c86192422f48a392b2220c4a645c9931a28ac49081970b9212242dd85c10b6617146c989a9040e155c1588d8d0b8a16cc2e085bb132226a46d480c92a1e4e3a2e4c0290b821724676886703da0e5c13f94328b931f1401485c107c20f8c2e483cf072e1d6413f8d69114650ca2e4c65b076a07b40f88d6d26121ea418985c89b1f0f7c1f1814d029e355e4e78d7d143134e64938d7d126528ce770891a923b159c2ac891d1a5624d2515c98d145634e2516cd57145a1eec5194d578f6a1edc5144d118022273a51bc21b07364f0a515cd2b0436171401180290b8216ec9ca8a2b0cb61f2c605936504fe1cdc51b8c950ef208fc0fa81ff1aad28ae51593951a56086c2e2802d004616cc2dd801b1a2208fc1e886c31b21344601495a90b6617049ca8649145634ac2e283dd07c21b2c6888d8f0386118a688c1f5043600b400d8d109457365419086b1272a34ac01680290b820f7400d83df07c628443e48349181605142e4827f2b520a640fc879f0a2a024ca9189db140e27245098a2b140536569ca821b26ca1f245084d91828a363e1ee83e3132a4fb44d8855f13393636246849113f525ce4b48d7d12e5362e3c683ce9b0b463c8fd82df214d35ce7d58f9b05be3e126b6c0290b821e64395827f0ef135a60168023005217042dd8a3704fe065411f943303da07fc0fc93651aaf0c4c98b4d4987c20f8c98f4d458c9a52626a0c7c5072e3a6c9e34d3d9a7a15ac2b48a0c9a7b25c42b289769a7714bc36f8eae9a7300a41ee801b07c2030c22e487187c20f8c3948870891319941ef83e101c21222699d2bb2512133c9644d318cb21202695c1892a6134961ef83e3029a053c68e4d1fa5ae506268ec9c91afa280a688c145039d343e17890b89a1705140e94d0995da4cbc09281489a0f0d241e54d0386921b8418d81eb07a133e62d685b9229133ce96f952e87f733cc6e18add07f62cfa679cbe917e24c3459e4ce9870a524a66ac6c9163932e665c82f10f0532e665c8fd305b63ef265cc2d905e64302612c7a90a9230923b0c7610eaa1ea2657c44d25f5326610e83d0990758bc24b4c358422085c57b4c25ac8e12f2610cecb06da4e82550c3852b75222e64c907b195d207e40f82431971207e7cb825b1f051a7e7e1869e8fe71f1c40f461d87be102cb10822681eb186c30e87a881e703cc07a450b9faa36dc0498c0e84ef102c0d6c6eb1da503ce13b8e87035a2ffc0798db6862b0c5498c40f39d0e06b45ff806704ee0204023801727de03cc2ff938525be57dc20b93950f8a1fcc285888b1d662a82445c7c50ed21d3cb2b831301261ea2285c7c50616594c1e541ad9d0e222c32d868b0f8e19a403382770102011c9f780f3082e142c0d6488b80ce09dc040804700624fbc20b807311162b645f38bcf0272149c2d2488b856228ec5398a7906761eec1088a6d0d7604e429385651116531c82f8f810a7a358a471c5e311c51c068318fcd05be403a33ec28f29a611ba339ce2114e5142e7438e150ce6590c9ca95a717da2f3c2858bee8ce7024c70a8db70d161f0c1a986c70ce619f475f8fad01de4902339cadb14ee19cc09c8cd48cfb29b453c850b8d661c0218ace4b113106b603382771d0e17fc9c284171542142ca948e8700e6105c03385ff270a09dc550850b2862038432d868b0f1e1e343d59643043e1f0c96f95f71c2a0c541d281ac862b0c5477941ad86f207cc18d8321184219f415681ac984329e433e8a69261a2932285ce870cb61a2c3c69643043e1f0c96f95f706ba4f9428588990d5a4cbc46c83a504020a3c1bd44998bc61a8424c4aa1826a09dc9f78417154216945e1cc7502762b12550c13504ee4fbc20b8aa115a22da40988673a09603bc7c0448596d230d463d930d190509de1ef8067045257dc2ff938500fe4b7c74380d5169203cc20b8277090a087470b94110f221144a2892ff0ce60d725a4c1850432080408280b525c912160a1827701e64b7c03f841700ce12145a486e118a52d2620b82770b9b173470a93208b9b385462a4485a5be3a1c11483df01265144242932326321ab4094802f04e60b2a242d4510bfe4e1411483df27ca1214a9480a508a2353c01792e519822f0a13bc0f31d0e035496f80670bfe4e14afb8229082e4ddc64a831304ee0094049945108de062c100821d04322d2424281430256) (q (ReplayFast.packedGroup 6 0x194c40b88b71282242a3f2c7b7281622dc34ad477102d0f4e2ac89ad11f6082c1e98956816726a4059899c8c0b082c2b393f107a722e440287fe816702cc1e944a1893e37a21e9c5c50b6617042dd8d92816728b44d688fb07a6128433b86050c9a193c4f789b51a36156403a89c5065e502c0b088bb0cde02ca302c605132919fe36a86d71a39181651683d30942181424586770e46160c1d489ad11f615642cb88b71172205c402892112e6082c3ff46058cee0ea44d688fb13de346c4e286d71b9e24844b744a18e46160c1d489ad07be0f841f189311a3624cc69c86d70942205c45b8a33091621fc49744a18c9a193c497848912450f4e0bf87230b060ea44d688fb042a1244af888b707a61b5434a84a087a723ecaf888b70b0626b41ef83e307a6280c6be89c90dae128640b864d0c9e1f944f743d391f657c445b88a9092208542c187390ab2150429f84a11002207448c83d30dae205c326864f13e212244dc43d391f657c445e88df116e12441e98ddd102e19fcb1f86d30c1e181499b480191f657c446188b7042a0f7c1f18ddb1bba205c36785150296200406380c913653776326864f1367271424489b29bb723ecaf888b7042a1b5c40b864d0c9e376c03a832f09f9376e1ef83e107c621fc4da4dd98c9a194c4df4dc788d2371a6e5c3dd07c649ec27392ac9b93414c26790329b8f0f741ef9041099e40c26e1c3df07c20f8c821904908d240fa0b2c165288936ee1088e56946f28dc4c649578f6e255a6dcc3212cad36b63e28e169b37246c33b894e9ad30f7c1f186d51ad136661ca81169b2b0e3c19c8852922f0f841f188172b8e1c7448b43038606562257ec14f15f9364615093e69b1b0d0c9864d5787be0f8c36a86d71aad28562c285831429244e06480c71225228e1f083e3114527161ef83e3138a35f44f84d3987be0f8c69c4cd987be0f8c0a7814d19b10f963db88fb07be0f8c37d83e51ad31b5c66c49b387be0f8c4d98d7d137125ce1ef83e30daa1b5c4b94ccba87622e2289c8fb0a2654ec4a0c211128131f672193c289eb25dc27a89e092cb0e9c1d680751379245e510888313c11a063de82a90d01244e4fb848913790ace15982ab00ea251a47dc5170355207615982ab103921ae3e49418903b01d44dc47e5891226da3eec0c509051f3e50d938d126515e632789fa885f09641218f1888531c743d9874886331b8418c442780ea26da1fcc4691a6a21ac6cc4117830e0dd2003c00706fe045c2e2802d0b6617042dd83e107f210a41cc839b0af215ec1658d93133a263421382d11c4215644ca44298b8a16cc365802d0036051421443f9800e0dfc08b85c5005a16cc00d8147085e1b2c68f897107f20c844a985c50b661b2c68f8a1313462832217c3dd000e0f8421787690ed6116a217c01b005a051c214cd1f13290fe62e2802d07ba0f841fc82eb05a24894953928b059622341aa836310aa35a48c043f98b8a00b41ee83e1085248cc165888d06aa0d8c42a92f907f110a6925920487f348ec9d19178800f045c00383f908520f8c93083dd24aa00b400d8147205613444ca442987c649841ee92550b8a16cc365857b24ca13244ca43f9805a006c93482f5028a40aa003c11707f210a417882d705de001c4468859264a10bc17782f10b8a00b42d9801b028e1b2c831442f805a006c1f08739028e418c82287671a0a4182214c3f9022e17142d980290b8216ec1f082d705de001c446885525f225944898387071a21c403a899d04fa364c2ae92a5274645fa003c3dd003648440039036884f0f841f19221243e14d490b43f9822e00b400d83e1084e0fe417781452089109e016801b07c60bbc0a2905487f3045c1fc82f105de171401685b3003615ec365814520c50fe669583f90a6a26721fccb470046006c16b82ef2442417447d95b727b9045e01485c107c20f8c87c910707f2423c08b90d904fa09fc03a8883071e0e344ce89b112ca14d42bd910e822f0f74873802d00361f9421783f9211e0f7c87983e3220e0f8487c83dd21ce00a42e083d3122e09f413f848911060d8c4c8899d217210a42138116885f00b41ee801b07c64f546658147038e443a1fcc3df21e60f8c88383e121f20f7487385c5005a0f4c11280950c321f7440e93a306aa0b2c85c835721b2363408b93d5221e332c016801b18f9045e08b83e910aa218444487cf085e0fe46df4d8d87ba439c016801b0fcb00fc0218f8f26863f323eec3e121f2186404a83df21e61f74217846921f9168601f808b015a1f943f4886110be16842174d6d8f920f2a6b4d2f9274530ae61582431e4134c699d83ec9a3f0f741f191472516418c26892bc99b3275c6be8a1c945715ec22d4a17911657224bdc7c52c952486438802907ba15ec05f86f88cef0f7c1f092b88b930f7c1f08d3080eb172403a89210cee2632489c393136119de2dd80d50cee0a74011823f1932201e1ef83e31afa14c40d5467781aa087400d87a3076a1e441e786770d1a3d143cf8093043a00b4011880707a205742978eae900f16cc2e283dd07c61b149ac89948cef0f8c1f086771106035414b891301521e4410e85bb12ca26c44ce8563100e4f3c0834807843a0f3c1bf8e17064232648ac8945135a053c29188069227035414b87911c2e0c8432d85bb269601cc9e7896522b2) (ReplayFast.packedGroup 6 0x160c4d687ad07a6031447d8a0d0ab60d5c45b88c310a2205c32989b71b2a01d20ecc3a7075a109a062c995083a11b426880c508d607641d485c50b661b0c02d802d00360f7c1f083e30afa220c4f084f513b211a40a0904088db031423581d9075217142d986c300b60f7c1f083e3253211a42be888313c227642e492b9094103160ec89ad0d6625fc1f183e100b6279c4418a2502ee107427384cf005a006c06281411b8503164bf800307be0f8423689fd143a122495c8483138224fc06283ad040e258466c889e88d7076420e85c50b661b0c01683dd00360f8c2358513099205049f64513805a006c1f192c109c6050482d446b805a006c1f184e1099e139c0a0905683b314ec2bc8a111a560ea42e285b30d8626b41ee83df07c20f8c28989651442117422d855f2afe56d40e1862f25822864235887f03b1144e29d8579142234ac1d485c50b661b0c4d683df07c6159494d92c108d2144c0ecc1d9093e27ca2bcc3dd07c2117405f893f2b4a28c424685c913f914ee50883a90b8a16cc36189ad11f60f7c1f083e30a764af494c84690a6213b443f81d88a7715dc20e83a90b8a16cc36189ad09a214ec37d849f0b2d14ee2ab83dd07be0f842348e75208207140e3845f0c5e2674235c46b000614ec24f85791ad228c43db93ff0d2915e600188fb07be0f8c3d6962b120e23fc45f88170dae355c246848b281634e44c6938d0f9e35f44e9441d883a15e42bb8a110b8a16cc36183dd07c64a1c1f083df24e61bec24f89ad0b2f165c2e481d88b2f26b42cb81d993fa27144fb81d9129d165e1ef83e107c619dc43f89330b2e286237dc3df07c20f8c4f986770b9221fc51089350b2f1244aa14579883a0ea42e285b30d860f741ef83e107c634ac508928f24e64a1c29a89f30a271724ad2441d875217142d986c3135a0f741ef83e107c6107428985790b2e1acc4bf8bdd0ac24a0c938849f08d2287443f89fc8b2f0f741f1928f250e14d44ba856b17b915e62e285b30d86016c4d683dd13ce277c359855f251d144e2e285b30d86016c4d683dd07be0f841f18883110a279c4ec86b324e510762e285b30d8626b401683dd00360f8c20e92870d6625fc0a08961026640d220ec5c50b661b0c02d83dd07be0f841f1841d24e615f444189d913c213d633b85c9094324ac24889e488db0f7c1f083e309da21fc4e289fd12de23844a7441d875217142d986c300b626b4016801b07be0f841f186b309a6279c4418a25093e287443f89fd0282371a1d4c5c50b661b0c1ee83e10752284493c43a98b8a16cc36183e107c6107450892a309920ea42bb85c50b661b0c1f08a11083a0f8c95184c90752134482381c507be4a5474888fb254e0f7422f862f000626b41ef83e107c614c46be887f09421eb427a8d57144211b44fb44f5935a1eb427a894b139a0844b15942b121513d64d687ad0006016c36b81d9129e228c236c46d119258aa0ecc6d703b1128647d8a3112c2275c3db8211186d1076016801b07c20f8c20e84cf09ce0504821441d8b8a16cc361802d00360f841f192a309a2050482343a987ba0f841f192772542133c95443578f6e165a1a1c3dd07c20f8c93a84cf25390cbe36b832f0df50b4e13e94ca859b0f7c1f189dd1afa270a140c34305a502ce550942b2815016e3ff871f09ea26b402d897712e234f435983890a25016e20e805b0ffe26b4059880700222722059c9ad0ffe17142d980b30d860d5401680290b820f741f083e30d66159425393ed100e01d41668281244e460c1ab926b038611720ecc3332959016e2ab89ad0ffe1eb438f83a911f6201c02d83d3141a27242c084a1100601d44f789b70ca6231c45f859b04222b4202dc5570aee076440389ad0ffe107402d86d7130d016e25380750aee155c02d85791376194c32789f30b92288a02dc4a7131a160435987ad0e3e0ea447d83dd07be0f841f188c7118a205c02d88bf11e623fc2cb92490e921d14190837f0c5e19c443f8a0508be1f2c05f82b48af3129c03a83df07c20f8c3f2887f1bb215e44da47e582fe129c4c6821b0aae1c7c2e487e506fe52e23f2c7cb0d661eb447d94930e920854482890711e622fc42292490b2e51b4190846b1c2e24ba253c71f042e33a2250c385065e388220ec7ff135a201c68841d9900e1ffc4d688fb03b21f9450c8d571442273c250841d094d1f963ff89ad100e076440080111395076650a89ad0ffe1eb438f83a911f60f4c5068a0714062724401817f13de076442788c70ca626dc03a83850fc9076645f889d108a166c2cb946d03b211a427f480391f6122433b85c9136e24c450795f10c9e4ffa400ca150ffe26b41c48d1b0daa1acc3d6871f29261d2410a821711fe24d403a95c70cee26ec32989f28fff02cc4d847e5865e214a34ac90b0422258227ac0b3136213d44ca467f93de19dc49844f587ba0e2c4d686b30b8a16cc05986c307c600b40cb801b0282495c1aa83a2816721c405943d3935a0f7c1f1867e8167267405989ad07a6355c32287230b061f0c1aa83a907ba0f8422d845f0aae15ec05487e50f7213d434a88028fcb0f841ee864508b615ec22f8a0d0052006c1f1898d018625ec9c6814301261dac9ac43d3932a19141ee83e1145615644d687b70b92191439185830f860ea447d83d312e625bc3f2807512ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c46908976835717142d986cb003600b40a382cb1639016e18488fb000e008c0d5899109120d0c49c89bd0556016a1a1c1ab132212241f083dd08ba02a422d862f00461eec20e8211075224c44db83431a8d0ea61f083dd08b618bc22e80a903562644244841d07be1204325801b005a05141f183a92789107601187bb1236251c10a84911a8d0ea601183e302720ea42488933126a247424f90568753008c47d807504c24c120d5c01b005a05140d58a191442256c2508a0c835706ac0114309804617142d985c10b760f7c1f092b91b2626440d5c48b00461eec1ab88fb133226544a2814f1c4d01d601187bb06ae23eca4b8d630272349202dc01b005a05141ab802907ba0f8c4ad8a0d26b204e43868ff08047016c0d584f500ea26a401487c7004616ec11f835711f600b41ee801b07be0f841f28309198a501c20d83a9131a107470b870d028a32eca1a846d1392254c50189ef042211a466f43a9804616ec11f940713050c2601185bb047e4f7473d407589ea06ac011805b0b7608fc1ab88fb06120f941d48075131a107421889271266248c48d815104622e52218c0290f8e008c2dd823f0b8a00b41ee801b07be0f841f18cc51c2e106c164870d286a05149ac89c9136e27bc58d823108d244b220ec939139e00a43e3802d07ba006c1ef83e31c2e106c4de870d046228340a28fde87530f9401185bb047e0f7c1d48cc5280e10c44e789bd04621072218c35711f6085c9aa884b0ff620d421889cb28ea252a218c3570b8a16cc2e085bb0a26255421889468a270d5c47d94d0883b0d5c01488fb07be0f8c4fb942f10461fec41a95ab14321b7c28a895b0296083c0b7430980b6274c0d5835711f60f9450d895f14521b640a8958b0fee1fec419884b083a0c2227ac0e50751107611889bf116a01d21d4d3dd0839016e02d81ab80e6107202dc02900b60ea438681aa87a71f1c38843a98052016c00d83d3069226341ab88fb005a05141d4846d12a6283c6928a0d041e40243df958b136e1fec15094ea894304e424f8dc288e30e047c5446d87ba0f8c235d359084f3f7c65f824f27d10ea600d802d0052016c0a293dd0cee0f7c1f0830b281a40244af83a913f6283c58b8b1b163a04e412d84691f8d0f4e014805b168e1c3473d830b005a006c0a28b2482cb1efc0b243a98052016c1a4898d07be0f8c6be895f1436053c1ab88fb141e28a409c924526a9016e1ef83e31afa0ea450d895f029e016c1ab88fb141e28a43df943d18e224f44bc821928ca00a40fc80d5281a07921d4c0292012503450b405b805226343e486e10b8a00b438983d30b8a16cc02d86ca86af0d5c4a242b3842a23ec1ef83e10f7657c41598491117a0ea43f6894f0fba03e220ec3dd07be107a1f2cd3b00510f4e1658d0287530324246941727110d5e190802906820cc403a898d281a1f249b281eb03ca261a169c80b10110b363cc877283cb1b8418e41d98f62166a062c3951409016e1ab898c805326b44a2805b00520d140f2402987c60f8402d888303b225140148211135a1edc47d80c512e225cc1d48e07121503164ca805b018a485447d85c5005a16cc00d83df07c61b240a282c92a2e347a02dc1d9128a00a410889ad018a016c47d89db12d60b4c43889df0ab2242c45d87fb1c9e251406289ad06420d1451b41d9935a00a43db8945018a016c47d81d913b64fc443888bb13be226c1698c7106661e1416642d3928a016c0a6814f059907664d6894503b20d14169899483b30f8c1f08883135a00a43db894511f601d40f282d303b2281c69289b71902031c067867e85a726b401487b7128a0f741ef94d9298d0796062898d072e36e2014c945018a26b447d8a0d12ca363c4388a2107a624e4106891300520cfc0f2402987ca01d402d89e1018a00a42e082d312ed0f961e98939128a08346c789ad1aae28343dc834511d907962c181e487a703144a28d8f00b627844d688fb277225dc1e987b922f90f4e06288711442016c4f093b912ee05dc4a28a0d0266081433b89f70b06363c4b288fb00ea26344de87c5072e087406783cd064238ca1d4c3a90ab2159c4ba43a992ee15845104357872e595a1a1c491091a283c2e489ee83cb04cc0f240c586ae28c41d489ad0d661eb41ab83430b0e03142e285b30d8623ec1ef83e103560f4c4b28d57139e256c199924911de4a7c94b8471122d0f4e1ef83e32a2d0d5e47d89ad018a0ea41e9856506ae230c42888bb11e6284402d85c5005a0f841f18d95131a0f94164841d1386220c4e69539129a25a220ec6d7065249221f2c3df07c635f41d485c50b661b0c47d802d003614c40a28d1e87a728441d480c500b626b447d83e107c6279c4418a250ab20d5c45d88f307ca0cfc4b04343875203142e285b30d86016c4d688fb07ba0f841f1834324fe4ab495a84c909a24adc6e483d30f5a10744ec89f711060d5c4f9857d1172071446d845f0c5e58aa20ec3df07c20f8c43f853087a70f7c1f083e313ce27f4441887f144a127c50e43438752031402d89ad07be0f841f186b30d6e0d0c4f389fd1462220c24486770b92120451289c1127e28d4325855905562a4410a8d671e750ea602d89ad07c20f8c1e989db1426220c3d68a070b061c740ec83a913de200c50643a983b2284c1f183e100b6276c4418a070e3a) (ReplayFast.packedGroup 6 0x1112011c99f02820dfc0eb822d0452008c5a289850462009ca27814b02fd009e0eb822d04522d144c28231108e2084a178ce3131d008e011802703ae08b411489850462052e15c9122804f008c0a0837f03ae05fca27884b106a265c4c2823102a20cac9964023804e05041bf814b02fe085ca27884f117e26bc4c4828503b2008c2ad899a82ff08b411589891b32262a0a5c02703ae171c2da814b050a26bc4cb898b0f621c7c3e588370b7620ec190894313561b144c78211029e1b5435a80cf0b5256c412390ac82970d5401383b7073e0502013c14106fe075c2e3822d0056009c2e18229073605fca2a898b133e263c32980cf03ce08c44c28b45050a36442ab814a850b001c1168229168a171c2da85c30b7a55220a5c645017e052c230417f82820e6c1bf81d70452262c48f8213066a0eec42787ef02fe22b4039936882ff1f0c4cf848d2896263a0a5c4452782330a0a0c29f050e0a340a082b303ae0eb411682290af619141c1899f298a160c0bf8359123e031c10a8285060202a41ad898f0ca61234a6d94cd0fd6052c410883d063e23a49a882ff13090d6e14f949f05650a7e14f8359828202fc180c141056600ac00c857b1a150a7e0a082b3272a0a342bc828703ae0eb411682290456247c4d2898b018e193c15582130f7a515c8b291271baa211c1ac835b0fbe0c0440b814b053e26122c3ccc12b6d160606b92fa87070acc3e181410c8a4d8c4cd428d82820acc9ca822d04560acc9fb89890702262a144c1d705420a944f44287856608b411593f71311079ea279371051905060a0822d04560acc9fb81d704520e0c4c48963133e05d410585810af2449c1ad8289050e0ae44c281e713164e4c2cb4581845a08ac15993f70b0d079e2c081d7075a08b411487bf289e213c42381e70b66205a1c1c1d70566024c142891f2726262c1548ca113490a160eb80e51529050615981d7004e0064142939301862a544b1802b045600648b28f99033a05047f44285845a08ac15993f713160e0c8bb908b0056006416e813f03ae08a41158ff31fda0a147ec457983ae08b4114822b22ee461c1429138870b02fc4b142b3856615e44c589af13120e1411481d7197a405a2d9c6cf1be10ace15985c113aa08b41158375030e25f40eb82310af227ac1508229071a449a159c22d04560dd40c38579056616cc1c7896c8b670e4c159c1d70b9208c41149075045a44e41158375030e0ddc38d80230af2075c65e898b1336258c195856305be0aca2bcc1d7045a00ac114822b003217144d782310af236644b185b3072604c409f8fd88af3075c2e28231045a08a44c48579057244e22e2c5c50b9317044c245c5930a075c2e2864f075a08b41148b45135e250c4c489970f5e1c7c2c285bb13561b5446288f30c120d1cb0c45bb845a08a42dd45c580424e344d245c1845a08a4115837706ea1e5c974454d8436533a010c021003202042a645bb86920c622d9c5c70b6a170c2de8da88b2f008411480192132449c04082471e5d161e4c4838712c515e64d78389131115361148e7a8a771e440f6936486030d6c17f83012779075e4c0822904564cf40eb442fac5a0e7214fc6cf063d075e4c0829f182215e40eb853b127612344fc41d7845a2604ae08799045608a414b81f506fa1e7c0eb8c110032507c9b4854d056224a449282b9085e42da2a6c22d1276278c4e8854d12b915e64c08c11045208ac00c8a27126e0ac429d941f26d1153615c80791e8514ee4c0829f0a9a14ec49b454d93020a7c248848f13e914ee245892c8707258c1c189888a270d04a29429f81c2199414f44f58262136e03c8170898b49ac86d82df241912862e385b50d95059e106807902cd12261ba81e91b160dda011c193004511c610885270b3d11b610585690de910c615e837c883b0de41ba86290fcd0f9600387c722910f8eb0c887524350f862908afc87bf1c0c38487a887bb17842e990a88613010c18443bd8f3e1e4438843a9a3ce3fec17a90a086af07b40fa8447089607321a1c6dd0c010c263fa83ec85671ecca5083bc83574b4c8dd417b89b61314941407589ae1354260928680b715842b58567192500b60bd940880533ec492c819f2051008e116822b0e6a0df200dce531221001e47d8007005a006c1f2805b0aae05142a680231432280c0d581390611008e2a6801b11f6001c014805b00ea00b40a283e307c2220c1ab83dd07be053c15989e1141a04e418483430f16107c039802302e226343fb834910663f744e7402380460d5c47d87bd08e10d0e0118357005217142d9870d0d961d9c811867120490c261ab802907ba0f8c824901b0e1a3722159c54d11f60f9402d8557004606ac159942122250ace47d835707ba0f7ca6c958a80eb0f9401683dd00360f7c03a8a19144228340a2895b0272127c6e189f70cee4f7420f407580b6155c1f288fb000e008c1ab80290b8a00b42d985c107ba16ec00d83df07c605140d5841f00e601d4159895312aa25646cd849f1b8648fc3868dca8357008c1ef83e1091612446cd8309035624c495c89ee861327c433b89328357008c3dd835711f608440a781392c81016e1f2805b07c60f846a48d2b07be221444180230b8a00b42d9801b028e1b2c0d58309091627bc4b78d2113f90c262e285b30d96006c0168147141a)) (q (ReplayFast.packedGroup 6 0x44a475c2eb04ba3372089d6371b0236746b58113099e23aa16ac2d5124a3862496c92d1b3a0bb468b492d85d20bac6a5492b803a55ca492c2eb1ab90b5616a82d11b39248e277879b2bfa36fa485c327181121be024813e90a716dca3d479b89de4d222cac6210ed21922097c5890b16023cb18812f1a6d135e348869309ae3602089c68f0d22044c6c044d7acbe357202cc059049f00d4127800c87df162c0b1424f849e09246ac433982622d9a183c67116190c0e4858c4a842f08bc1f781fb84aa32a202cc0590aae1e6c3c9858b0b1216343b783072b8a112401284b9060607ec75b84c91cb507ee26581fa80b3016419c82171bed0ce62c4805b067215642af8b788673162402d8b750aca2dca183c05906060c1c19c84d70b291c8e2ac855f0ac22de43228b768b2b16542b0872286733a5426583388e4716242c68b5d0ace316226bc46909ae132c26084c91cf23b1c2098e5a867339fcb1b833889af1c8c26b84e1067258dc7538e630826391a391ceb7190e39e22cac5890b1a2d7c2ac8b5c860f0c1c74b96371d460ce6272817c860f132c751430380b22ccc2c48bcd0aba2f2a10bc0590b12085cb148b66842f16242ca41fb89c2391a02cc30703f60c0c2af821700b20dfc2ab87a303e207dc2c681cd015202fc5398bc117d60e6c5da886f19422f9a183c21700b204b40e19637124600046804303924a085e0fd80590b1215942ac8303042e2f941cd8bb28607162c2c48bd4842f07ec28c87bf0ab201641bf8589042e0c1c5f186b906720c0a183c5890b1a2efc3d183071c3e122c5f086318c8a56f2183c589066e2b5210bc1fb0ab215942c48be483f716245e5863117a601645e6837f0aae07c40fb858d07362ef45d787bf03f6073405480bf14da123406482ad1a8507ee02c837f07362ebc2c58bc9179a1efc1cc8ba10e46085c1838b9303f61e84096892b06360adc9a8883d108e0cd4429492b8b162f24190885310961fec1f08ad08c63156c5e640598b120164318892712532f4c2ad8bca924f15942ac8be48c6318c4491c58b0b122f5c5ef849f179918c6318855703e207dc0e796371d2d18c602c855703ee56dc318892512462f32492c58917bd248e2af8bea8c63163431885590ab631442468aa28c6316242c686d9091a18c236cca9d0aca2ab202cc1f70aae07c40e7879b0f2601643ba4323891e312a183c6d906460ae418383be92430aa4a7740598f361e4c096800100b257d4675491f8bc61b2248ec14f1b7504be75b82f51b01023e097808f1a9504be09789fe923717442ea8d9c923314949f84917897a1a843928772922718f432185ca922318fc3238834802b00549c1490b891a123c63d4907808e53ca0d6c1ad1d0e317a482c5290a4e318247fc7291881148e291948e91bb462c8f382df214121f68d5909705be4612413cf012aaa3caa3f8c215018e0aac3dd864f10fa21dc41387f111ba4d7a47dc22d026223b68028fef05be3eea25ac72d096a3052470d54f15a62b5c28e8bd680df15dc05c843d08b901ae037806a91bf1eeca2d48d983261cd4ad984bb06f11ffe3ff81cc91a70294315827c9193438417090b0918f037c01748c5842a524a439c0bf10e522e63b586a111b24f1a45ac491042a50a2200d61d0801228e08884ac889f56cc2278882913f1e7c3c887128bef01446d041098bee56fa003c007021122460038b4890ff001c5fe4875800e33e2438c007112100e600380388e63001c3984055800e015204ec0070139218e00395b8908b001c9b94185800e061241dc0072c0120de0039414906b001cb0d4823800e594240ec0071845202e0038a929013001c6064807800e31ba069c00701a5201600393529007001c9d74801800e353a3ffc00729f11fd600393f48fd7001c8aa47e5800e4e1a0eac00703a91c9e00387268fbb001c98147d9800e4b923ebc00725cd00be003802e8b97001c2e547cf8a4e393a1b0cc4316a60d8460d47ad9982029a3a6cf771f251aa6003807f18d2041225fc6a90a8a12fa3a2c02b00321d143a681451f751d36250822d0e9a09248c882df23fd1d362508229045a448c16f91368e8b04b4250822d0e8a2c5c124874990c64252250c229142e171c2da86c9003208a40a084a10ed6075c116802b0e1a58f40a2874d04621d243d690a709b2271c5058951168a148450047ad845a09243c2c2dd23211d361168229224641bc16e8fd68e933eec12490028e8b08b41148745210e0b7489e4745845a08a417a8eaa8e070c9419d8948804f009c22f46fb8aa21be2379c7990d150a8e116822905450d66105835882f7135c0bd46818c9e1a021fcc5d907f11b6e06b8cae8d870dfc65c46b7807e0fa234ac243101513f610b84fc8cff14bcb0a46779e8a0c02335ccb502810a1e2e382868863062c21846538f7e51122eec7c91a0d172635487d88b8b1ca4a6a45c18bba234a2ddc5e10cd50aee10b82ba831b0634ae945b38db6579a2d4c7bf2ab5165e65e81d68b07026c85945798006379a1ddc0031d390e0e0018d7886b7001c14181d7281d06061988180834f0e2c0d343598f624e92194c3290e990cb619086f28603189483242ff845a437a159c7b3199d0a7e1c989a2851b161482842878dca34fa142c20526b9079e1c08b5682ff0cb43eb414ba86242fa013c4650aee) (q (ReplayFast.packedGroup 6 0x1f0414181d70e0a076c43f49778c4e04f24bac8990a6125ce382870b027909ee13d829892e318842e5415d804a05724a8c28303ae0ed4310829112a10da614181d7076a09fc3eb836892df131c0dd81b112b10da61b4813691fb23f46e6496d98ea2f0c568496b8eae1d8c09e41fd8e0e1c3c09e41ef83de07f40834507883e141c21147898bfa1e224a8c9510c911dc63e0877092d3062c09b4967847e06143ec813692cb007c43149618f2e1e34389495f89da14c24aac45125fe3b9486480b7017a107c211807127ca00bc2808955025525767df82f321a1256e04d862b276e113c22244959da2125a1f4c58f09aa1254b1783e892b3057409b4957a45e0bd480a4955817a115c40092df083d24d649a925e92a7096c12c8f5092a320d40fd494f8eb615fa49dc57f0b9514fe10e810485db0bb487044fb823a00ba27cc73d0e8646ea0eec8bb116e226c45484f909f61e040ee853e8e9324ec3a4494b80c24cfa09dc94b027204ec51c494b948204c452b49498e4e1dba4a3c2e905da42b24a2c731126525063b19594927f07bc0fe8104927b0ba4176910492770bd458c45a78b4e18342568533088924e631093a6926f02dc01743db87ae0f6c8e6493585ea40a226bc4d7059124ce313844486e70dcc13f49318e62154a0cac729032924be8528fff125b0b748c6492588d24c4a491c2ef05e2401248dc70105ea0b749124915a1fe067c7c649079f12432c0cf8fbe85a30b448cb88eb85de3fc2168c2e305a2461a464c18b005d22960a9812a91471aec292856525910646012819126361552449ccab06ed2246770935b1f0d210610c84aa8f071e0c7e048298f0623247e0481b8a4e407a0c7c273031e52a43bc48198ec2096412d8f74900b0d8c997406d80da01a409b47ff8916291a3f2c1290d5a360a3eec06300fa018412747d386de04da0aac51102aa05120bec04902f91ebe3d787d320b6138481a47d38992132c81e47afa072419a3d4c72b072e1dca3d1c0e127351e8605081368f371b846d846fd8c120d1c37e47938436061c1ca81ca8ec342b4399d1ff04c23cfa38cc137030a05f2353c6df1c6901ae375815b1eca336c01780d3031e04da000c00100d51a9600094f28d3b0004483410980020422346c0010ffd0f7e00083de8cfb00044204675800219f207ac00101e919b60008c248b2b00043b04593800222422c6c0011125162e00088a483b700040ed430580020c122c4c001160d026600080988aff000434e44f38002593a277c0010e31135e00086a6898f0004abc44ab800255f223bc0011009048e000812287df0004a7a43ed80024f6a1ecc001262d093e0009310840300049e541ff800224520fdc0010fc907de000873283e300043ee417d80021a320a3c001260104f600087a8826f0004100412f86422d6c414950082272bd428c8af2800b003c00280ac811f0004114874f0eb618fc9e585ca80f716e4352947b063d01662c7951107cd003633893308003000402c813d2cde01ec127800106fe04bc04781131b3a345c0a3800d12361bb42698059027a07fc0f8858d026e35ac22a8419088e33946548d7b020223ac6ba4137826e04442698c9b09ae343442a885b10ae222446587d5114612ac35e860b09e635ec3d7871d00b215fc33686712919051e9e9807a8227044c17a817c8227093c006825b1bfd023e03d858b0b1a051c08993e5082e164c123808e828f01ec6b783d9082e07ec0064113849e34bc17a8e78811f093c66e82f5194901ee0008059027a59bc0be824f00f61e4c3d0871107dd01ee1278ec705ea361a01ac5e30b2900062c48035001a092403d8589000211dc6c3808f1aba1a8c0a381131b0200d40068059027a34541f684c7025a359402c813d0f461e4c2c581f103ee163422a95ef0cea33942778d7b0d0606743e98c6a87db365c2e78d8108ee361c26381371ad61e6c02183ed2cd6215c2d687d52ad635ec37686710c151e6e6c08d6f1b2e35ac3cd85d9008634c2000c08f00b204f440c8cb7195232cc1778ca5023a57640008ca2903300342c48255006916262c48d9d1c720bbc0478e191a96047402c813d2bb2000468945898b12023c7018d6505ea34a408e8059027a0004aec8cf08b13023c02c813d05e20bcc6ae8d17023a0004aec8ce4842f0474b2e4113893a58d4b1b812e80f7044c10b8e2b00f6386c1788d6080f7044c10b8e2b011e380402c813d1ac20bd4693811d038e01ec8a68e1c80f7044c03d8e290f2607c49b288191b8a016409e82171c56358417a8d27038e16242c5808f1c0258c471184cf124633bc40d83550739248e0898d61011e380410b8e2b05ea349c08e80592bb204f203dc11300b204f410b8e2b1ac20bd403d8d269033044c10b8e2b1ac20bd4693808f1c020d8c02c813d038e1e4c0f8936507390b56012827e842f044c006803504923582047c08f05b20b5c0a3c059027a05f400087a719c9023e15b81471032051c16e81131ac2051c16e812d056e016409e800d011e356cb1a803513da36042638923042e35bc0798d58828f051c16a817c91d703b4aee42d580b259bc09e41479a52016409e80010f4e33c2089c113001a094c01a4113925a0b54089811d1411044e49682d5023a0cf402c813d11d636741738d65038e016409e85890afa051c39c803100a2) (ReplayFast.packedGroup 6 0x501c161834b271a08744e4963d286a39ec297815d0c8a024c386806f005604fa17fcb9717d62e245e682310d7644da037c419082e01fc297870d069608749c686590126195c32a87a5268a244c03782ff074652044e6836512b10bfe9a694070cd2039441580d101a60bfc25a93592a96278a037c65712264d1420b807f0a5e1c349c68659012619a40728809144e0e8c415806f01a621c425a874913d904fe00c89430046258c09f88fa894f056442242c3905a145c3e38687191a1a2c50b87110caa195c04985e309420d2c43f87f511c2238c73d82c30a190cbe3e180932c9505fe0bf83b715420d44150c7c317fe2a4a0bfca37094e0edc5508351152a05fca038b6b2b364f3c2d685b915220edc1d286c507f505fe54a817f1542129c1db832f0542526c5c68d8d16510cbe54a817f094e0edc1048aa115220d4451b83c302c2212c42388f310422a8c662832f154b0e948cb4aa3a5be285a54acaa11c2905fe55084a7152a05fa416c7c7284e20b2550c7c7076e402441688078696285a253c807094e28dc4d19407076e3854484838f2935268e10c89c9114e08e2403c4a706fe1f1c0a08a37076e40244d1868b0a2e14bc0498659100d129e51b8aa1076e0d2c0bf8e151c42086425383b1030e229c4d98a1695430edc1a58aa08b232b5c5cb8beb179a083c0a687b302721642550c7c7114e2a4e4168a16946f0d041958ac8894f155c5488ee9114e20ac05f81f50206129c3b280731525129e1db82a129362e345c284a716fd05fe56b8be9172e05fc1178231280e2e224d1c7c713461a2a48cc7b70d724fcc48c4a359d0e107a484c37f071e2fac5e981611756155c4848926941f1ca409e432f946a0cbc5c78bc7141e2e72197c3910e820cbc5954a35971a2e6c1188a36900f201c5c48bd7172e2f041188a352b55201e0b08557017e201a25ecabd00f612f254ad15117d52a4e096877e95231ee43d98bf08efb0e3c1c68b3e84d3053c1088c7102661df4717425d948209a486e825d1ea109a612f82691e0d290691690c304c23d22035c3b300d510be21783a4946f2e34a178bc4946b51aca174a33ab6612ec4dd4a31845e08ec100cca7040128b65a28e871af928ae5f58ad717d22f347098b3894532ed45dc8acd17764f345d74a2793763b5c25c4a258abe2f7a511d1652362449c8d68095235d288615f834a94330de41398800942b105c2ff93e506ba172c257857c941b08e415e802e83a305040e881d3009206124bec40b081a25f2503c0550a9d016e02d8a0d186228645b68a0716c91c8e5a88c3080b71c8c02d8a1514191d1e01f87470d6d28760a08453100d27fe05a80bb139527e63708ce10e251cd639a89fe93970ecc3ec802f026e049418f42c380fe01f420b8c1313f20b0c4e54a1b85ea47fa25ac44d096a571250cccfd261a31e250ac56516e9284e5848b0b0ab62c42508c7c7191a001c2f1871292b30fb44ac4a0f846250ba506ca0d0e46016c5b94a0d98fe281c6394a0b825e566a503c55b0ac61c8c5b34a058f960d3c70b4a038ba603341f34a0186760cd419e8af88dc71f5c745955d0dc6244a4ffd3c10aa927f632d952493f752941d249f98966034a4fbd1e71ff60b848c549f59f2a3e124f9d09b23960b7c8c449e3a25a44ac4f1911e93e30ec409b49ef921a3cc24f6cff91fee278c7f449ebac7234d24f4cd350bde03324f3c5ad28352796641938a93c711a424b8d7f29f910ae24b8d7f0855125689891cf092a475a119c52b0465125639084690929278610e93d6812b186404a84692c4a1c820fbc6eb035a07dc7b249df8b260e923e9c3b302b61f4c99149dda13246dc1308f2e93b7028413f827d0316196c43149d9a3760b847f949d7a13246ec17a8ff28b5718642d549d5991a0c6a49ed011127a0bac82949b9841a2972374c6e9063506fe0239383037e26e24e9c27506c62746374831e939f317c0b149cd8b96520406949cb98ee12cc67349c980fa520a37fc7b50dfd271e43882cf0245126e24d9322937b1e5c4de47e38fc60b3a4e2c8350e21270e27287ae8a0715f42818882886310c4069415da94e05740fe49c18ed2178c4dfc0f50c91211605a8844937b18b437449bb8e6a3a3a037c02508321c34297806f097220224dcc0471d3e1a72464c6470c7e1ba21bec18b026e04841be45c3843a0ebc07d881d016e02fc46481368603170c2da864882bb55cc180801d02b926de21c92fa8de71e34379479b8f921e6a464c8c9074526d62988420936701b411c49b19dca01b23b2c21903991d663ac87648c7718ec3e186410eae26b6374813c93531e5c1b3831a91270e7c15f889280d30ed414c877900d211b2380c01d0e0126764ce841e93470d2c60f499d884614bc92e499b8f8213ca4b2c65b0506075c1da87c7106a04f2236c201047d060623681811175246e27187ae92171ebc27393ec9163242c57a470180262592373c8b10dce172a0c1c7011236060c88a49998b7e09fa4cbc113132b2b4461785211865264654f851d1549263e20586008227044c293851d187526362818136931354a49f246d98db215642ad8aa2930f2a342458a9e930b150c587498382464f023b2c765027926065c5845e92ff25fc27184e5247125fe91a84e7249d1ba637486e50b9525f639880550aa525ee28293e492f3)))) (q (q (ReplayFast.packedGroup 6 0x46748cd888d011611a442a885702f21f4444086130c2e0ff4249828d02c230123f8c7c7046e244c15f89748f071b0c3c147dd803a1f72047c647011d00362e7800c8a47148448e4345868a148a3e7c2110f9d01ee356807a8fd712443f8453d807e14f2046c03f011909164ea87ea827f091409f40bb8d5602ea0c7c20b26e9036606c818e8f531f143d4491393be244a396c48f28850636396818c93bf008c01049d598220082100c22f0401187630e95e49393062cb1349b1855e2bc2339c7b5286d09de13b8c5e862b1bac7b2426f882e0c52059c02300ca02041f989fd0d161f1c3d594a527de1a1c32286f30c5e19cc226826f086a50c47438a6308364e6c28b81f503da26c40e6837b005a280459c8b3f01662cba137c6870ce61134011806501020fcc01889fd0d161f1ca5293ef0c8a1bcc00a95c5135e106c4ea8a6314020a0c4e4835113b6096c921923722f609bc7d749dba19a43148638f89120e14f24ead3450de627544ed943303ea57b437d49dba83608f24eaca0106a627367f8909705ea46aa4e4c023004250cc11b81f512261bec4e2c4af0a6126c60fa81ed039a0e924d7c023004217fc9f28865095e244a339c9fd0ce612044d5d2ff1d0d19ce011806501020fcc22e89fd0d161f1ca5286870c8a19cc4d58a63286607d40f685170aae4fbc156837f03960e2a156ca01055a28a24d5c02300ca02041f98673082e27f434587c7294a28041a985aa9347476c9df94fd22e919ce011806501020fcc4fe868b0f8e5294343863d268a106c18ac5ff27ca0c5496f42ad855a19ca4a2cc0b198d1a760b1899e838311344a286fa836f07040db869c933f473c8b791df23ae0254898411b90de046c1f7405b85ea016c80145aba12e3e748cc919b233e458c8ce80890b55263e17782f1204d262e8cb88eb212d254e07181368fc7011c040801d01521f8c0df43f99f3a467c8cc919b23520fe48ce4943a13a427c83790a1012a422249acff521360b748c4491ba12e3fc4485c2dd230924260b191a29083472c84d82f51fe9139e92f925309ce40a241cc839071e210247dc2f105b642ea458c9531e0e099c86e4887863650943ec46e99a5a3db218bc6e904520c5a43ad1b121ae096c92d47ad805e034c3d64873899a246c943486d9e9609648634865882e0d7242ec25b2045211612d924290830e4c5a9483996f20e34621482d8fea13ca400cae91161092e0928136848b329c122824b1aa91ece1a0832b15c904fe09f8ca68efb03cc20d452d8f6614b20f3c1e710b91d263eb85108d0b1f0c43a86850caa21fc1de44b3805612ca373d3ed1216500c3d746bb84b2445a34acc2d184e2bbc5a687b1298d19ae3438657113e20dc3b481408c031b9c09e45978f8e21d2250c22f194e01944d84499825a1d221b3c36715ad0e2e3be915717750d661c583588167564498680b316590d9e5668add261a2ae2160d39d0589093616090971e0a093483942d38cb63002160c2d30d2a096412b8f1a82bb20d44e2874f027904fe6e882431abd02ee1b382c680df01b411e4023a922008a02dc2491fad008e02d802300de196c32b89e11cf501be02d865b0046432409f806f01763a1c0ae40bb8f3e1672011c07d00b6196ca9280930f321e443cf806f01764e3470b821d058203eca11802307464df476181f327f1008e01189fe858302ec02d806f00fe01f432d95250cae19543cf8e6b0a7e0c7c068822d005e0b049a285ca817704fc03784991cd6056c0b180bb1039126602d865b2a4a1e7c09f806f10da0c7c11693450fe910c67b5910f04b247ba1c2c5310afa12c46be40bb931626bc4d5899f1b1a0e1205ac0b5017600ba1fdcc2b1e6d0b0e49a90d6850b099c12d8f0c82bb312420f405b80b604fca5280a394020d4cacd405b81465294218868b191a04fc03783b300fa01fc0ae828500b603f407d881d016e04dc017812506a6275202dc5ff00de1a1c2dc813f14021bcc3348e6b03a20b0c20c84530892557470a92d100b50b0e3d58a010d0e01cc20d85172ac20d4c1fd8acd176a2eec14f8b2e83a3330403e821903a221cc50e857727be545c20d42858c02263c161415d80fe01f405185b7294a10c464686f3027e01bc142823702b90f4e5148e211455028ea5284310d161bcc343806f00fe0f4ca3d944916f6276c2508a1914b651eca24868700de1bcc03f8b7b13b628649db80a3086201f41d980d50b2604fc5008669268a126420c84531c2a24c402dc05b23de221c962449984121eac039845d0aae285420d851709320d4c1fd8bab176a2eec64f8bb889331264a8b40a390ca54a4051880106f1128603f807d076651ec06a859313f510c62cb874487a704fca52836586a6285a161c4170543058cb1e4285876616740fc89de835b0e94420839e827f1a1c322813e82ff128443f413f8f8e1a2c32c8687201201bc09f852f02fe040c22b90691cf505fe03790090d0e04fc29785170f8e1a2c04986e1076603d43798c9900fa01fca92955902ba405c4848acd176a2eec5d78e251761057633583b3074a0e7c2c994af086104fe3e3868b0cb2195c37083b301ea0f4c2f188e3035a2384b1e835d2a4a1082037c06f140a01bc0bf8acd17220d445dc82a1142e2eec11789a32b2e2cbc41c88bf050a2ed2037c7c70d1620b450b86f30d0e) (q (ReplayFast.packedGroup 6 0xdca4e1c7c10ee526be09a82af106126b61d989ac934749647da819d2099267e679957a932b42bc170497f8f12557c09e4975927e119422f85e9027a151c22247bf81263f546db8bcf176e2b645f385e928a2119422f87bf298e2c3c2bb8b3a895f46a47ce9199233e469c8cd85d90ce227a2242c045095d0fe606a8fd4801b46a47ce9199233e469c1fc919b007e4e2c2ec86710bde215c42c89eb13ca1f5499284670c16003495991630c562c3c0528465004e15d42ab848512fe058499947438e86068caf5432b865614b214dc04b00ca0a6c04048638126218c6eb4113822625d24c6d1a9233e19c48d3432b932e2ba41a0832b0a322b9a4c2ca3717220cc4566497f958a4ca457b411382260abc4bf8c6d163d25fe28e8c8892eb2c341578994808300f40208f7c92cb0b7c8c5495995b224765ec851d179d244e36f95e51d1639ac00a47978f2e1e34388490b8ce2224e89a90aa900f2f345d48bd28fe32f342488bce8d3b1a74473478581263f546db957b08be1e14a2847b981a614fa13cc0150102018413c47b38f3e1e64357880a8f574cec2524785a76e137c587474b976e05845f342e1976e2fb456c82e117b11bc622f898508c91b8e1f78a968d3b07dc00a808110c61e7c76e469589924af22f6ccbf103e16ec2f6452d8f66301c1988ad089cf097c1b044d1805a18f21dcd1991fe213448d04361a136428c2688fba86b300540fb886311cd04ce104835902662abc3a582af182e122c3268e050772096c7e590e282670d6427392570266155c4e1413386b20824099852d055e19eca0083608a5b30fc2968c96826716a47108695091604ca1acc485055e30e46198b4f06b230620aec7c102b918f65b38b630a422b02191c8110c7a1244191463d9506058454f46178b621922309c7c100ca1e249e785ff2b9607fc388957b0e561ca43aa841908ba1be49db822100290d161a291c8865b0cb437891a70dde46aa2cece8b0d3916465b08a5f091a2dda2a2c2b10569142640584868a07200c14e403b9f4200ec7fa44b3aaea50d2257c03f1f090fbe30482b4877f15242a2845c834f1e7caaf8e6b063904ce57b8b55188a307410281330ad6069a1a2d1290492426a170c7b906890ab650b9321053739ac48781628443573403295cb01aa0a6a04ad1d1226602548f1420393b2461a04ad173012a47620fbc01727b1052e74385ff0295072e8fa918d05c23ffa0bcc415139d046e8018785215102ce08d81b107dd02762f78a0280bb058c3fc40078046005434386430c7a1bcc64680b303ee1a1c02e8449089a02cc64686f30c7a19143218023002a008404e87c7000e1a2c32c95c502f2072c20d852f1466201c10183cb113e14241d1420380461a1c059805d089a112404e80210c86001c3e3868b02f2005431e86f3191a1964ae281cb083614bc519933d051a1c3432895512a4627dc5e68a6d091a2ef20e5c6590f8e008c0108067082e304c38884af0c3a07cc37d4179813a008c01087c70d161a1c321800701664cf4146805d089a3234379864508024df4449865103a600b447a9016813b02cc343805d08921bcc3228023002a088420d809d055a529432b86592b8a0efc224844d03961bea04ec0230d0e01742248221083602cc321802104061f2c0bc809c877f07a476594b8844302cc99e828d0d0e18f43218417077e54f413b816280bb02cc64686f30d0e18f43218023002a01740fbd5730cb6259498494a503f21674156405d81661a1c011801500424cf4146805d082a012c20c899f0dc6238202ec0b3267a0a3434386430046008411080070d1e07dc20d894300ba01141ee83eb10aa218432884931ff63fe47f48fd7012a3fda249c2e905ea16ac38689a283ef323405982210f8e07dc200868b0cb2008c01086870c86001c2dc86ed08ba4cf414686f30c7a19143348067082e35c404084b32a7a1c4401880492596238c30e81f30aaa15f40cb849320de3eec84d90a90be213745014493926a0f741f5885f1f2a1fa4aef80b1011645a2200c349276907de11086870c8602cc32288070046008400387c70d164cf4146937d073e07dc5d58a22851b008c04994a514c50886059828d057d017611091c9237a46fc8949167238217541eb85ef08d2017430c8400877f02cc15fc34f142d0ab61a88a16851b02cc99e86870c86008c01082030f96529404e81f702f2106a0fbc6590cae019c20b81f724b9080e059836482f33be429840b3991a1bcc3438023002a4fbcae689fd016604f4ab9846f051e1f1c0bc939b080e57ec96f80f3082e244c0b182bf125d05e63438179089a008c03280810096005c37995cd191a27f409e87c70f5600540599573051e11bca5293ef0c8a190cae28193135e56cc20d8517039616e411b835115c609bc101821f131a2562101c35115c6064c00a802100e6074c346837f04061b141568a29077e16444258ee90ff63e2c0b8814d12fe2e4a137d0971fe2262c1b1890a839757144e2891282f3008c03280810096005c37995cd191a27f409e87c70f56005434380b32ae60a3c23794a527de08bc31e86450c8619a422e92fb0aae09bc20d85170fe208fc1a88ae30b7217ac0bc81cb043e0a340c9857c851b256428181368397145c2ab8023030e14c45b882ad0a2a0dfc0f581ca82f3425c8cf8f9d2332) (ReplayFast.packedGroup 6 0x28240a18025023a086490a810501aa257cb0f85aa92bf0864383834b063e4e5c2ca896b0b0d1e0e4f090a8833b0c8c660831b2bd2011420b819d212e16ac7f882ef232e09bc1ce419d8646011420b83ef063603943868841090a4dec1f5885f0fd221543e883a9069611743b68735061627ac4eb89f5033a02ba39ac4990f050c6e1918e6b07de0c6c19087351412050c08e821905f2041406a95cb142d1cd600387350fcb178c3f24735864601141f7852f06360c84735800713da4d6425d82f92ab20d9eaca93ce86370c8c07283ef06360d2c1b38045009239ac1518707127e001c03e8a09028604742c9831f01aa10b6aca947a86cf0c8c1f780450a5e24fc072831b0e1e1c3420b834b0e0e03d428b80070c9211742d8842d26b212ec25b8577074a0d9c39d8782885b24fc387870701ea19242d8845d00fe14bc03e8e6b05461c34660842d004a1cd4095830b057a11bc1cf94ff14451cd609488ec885b00bc06993c10b2606b42be8735032253fc0d5432387de10b43e083230e431c843b3845c8e430c8444f89610e2613cc36e93cf2ab10c8e022865106461c343b4898a8c2f0bbc8cb43238ca22734022865107521f0420b852f03ee145c003870706960ecc4ec845d0aae15d42bd876d0b2a12e49ac8323090655ec33094af28f62ccc5d7838d144510b6328842d0c2e238c67086a302361944273c4e713d9185e00383ef008a1944216852f03ee27b49ac93c10b7f16fc30b442d808a0fbc32884170a5e07dc376895f2332467c8d38f9d233a466c2d5831b090a0f741f5808b0bde11a442a88570fa221843ea8721085a182c89285330922557c25c84810772312a4afc00703ee01141f7852f0ca21c34387834b13b211742ab8417002a145c4af4a0d83b632541ec495f875219242d893c126b20c8c240957b2ae6549404a441181ca02b21f7c045082e0d4c500919f2332469c84b888d10aa1f448cd85ef233a11a44af83fc8637466484b8f9d233a1214045950511190a6eab985aa840708a4ae58a0d0635011614d83ef0406105473595e5008a1044a0888cf2b961c0647087f8882301141f7829b127e1c042084a2793360d2a380c7c1000e0a240498fd50e025144607879d275a18a43cb834b046e21fa208c04507de39ac14d8203082a57940038fd501aa04140d6821911c20e2c2084a1dabca12ca50dc0652abe1e724efc7530f2d2496114806507e208043ce947b0cbe172a3cec4f308d901161f7829b0406105473595e5008a039447091df1f4a475c85291cf23e600f449245b391c254f2022c5b3040617941f78e6b05361054af2893f000e011425946db84321d9434695b7023a32c2022c229008a54940ae86488b67080c2f2800707de2dec49f829b13aa19241b2c5b310060572101c77d0836117c22e829b07de330410186db28aa1e641de87670f3a42d2101c3ef0536019c101800700fe0d944ef8d710b6e24fc22e925d0b2a16b432449df88ba39ac113879d0e2a0ef43888a45181e1f241a582a3063e01ac66d831504321eb41b189de86cb1e7c2c0856c84070fbc07282031f4a475c04591c51f4a00fc8f885d32a0d080e1f782031cd60a6caf288e0857f3fd47bc8ff907ba37b2101c06504520a6c1f78e6b127e4b7c74385ff00fe1b8406a92ff0bae14442c982bf045224fc032807f25be3a1c06a85931cd64bfc2ff85d70dc2144464c845f08ba1e7438a8a4506160e941c58202857f047c437429b853658f414d86ad057d0a6e1f7836501e60afc14d800707e2243ca08947b2b9616e436492b90a360c2c6238a1d18b619ec50d4a1d943a43cc87c911508d2313435c8c64943b096c50dd2cd05be488a4c8c96b2725243e1a98a012641211662f890e893721148634365857e0d94356963c86cb0fbc15f83f105360d94a08947b2b9616e436491f523e2429412f932106160b7c8c64365a3e242941a9825f23450a6e0bc829a857f0fbc24d963d08360d94a08806700fe058c10e82bf00d701ac48ec22d1689126e24d841a8e8f022c09881390e8d126e032822907de4b7c74385ff00fe504497f8d7106a6219424d8899005e1eb4139932e87df001c00a81f707de247402588628d33207c34c80ef0ffd252e025808100ca1ab248ec77d07dd1a6634c82b112391a6634c89908fff29243ff8a3e8d33148434c44018f921b8420046ad82f20afa1f7c6ad082a012c0108007010201944a583ef1433244c259c8e12c79025604a894300b7092402d913687df385425991df07de47c2356c6ad08bd059e3fd8166942b27a4501867121552816314862512e527fe92e865d273127deaeb845c8d5b1ab420d49ed86762b424f5cff71ff21c847eb47f18fe229b241cc8390922122c5308a8093d309247eb82dd22451ab622e80070d5a278e2f187670fcb23e432446ef86ba285a356c6ef00ce0204024845d0d5a101447095348d5b1c540338081009207dc003856d0e2229143e495950696175c98c88ed0fca1ab45b883a513bf0e2c80b46ef80ce0204024845d000e277c1d4800708ba277c0338081009255d4a9a86ef02c6101437189e19436400a196c32d152d277e3b395a68ddf42a437790ac93b30ecc37080f4939f42847fd82e905ba50d48cf9377231523b624c88ec938b2d34a5e8b40808b16dc5bd947a8083011402043738c52))) (q (ReplayFast.packedGroup 6 0xd1418f803f0d6e217c3f480e9005e034c04180ab035a00b2074c2bd19b60e842684037a7fa4ddc0e595330b1e0e940168b668007106c033834b06a6006c003801503ee020401880490006119401b963d01d2287c98c88e082bf106c31a85d70a8e0422074c5db068a0fac42b87d50dda01ee3c1890b00b6182c2f8906e806f11942ab841b06a60d2c370832126ee00dc23c867f11c2046c3a5867123e500de232835d143e1bc43cb8a4519621cd2001c02108360d4c1a586e107660c84226807b2c7a27d41a283dd07d6216c45981cd03e2119c21a84790cfe101c25c8997006e0e9c15d8b0d29e2211c0ce83452c7a00dc1ee83eb10b622cc0018a450f06080c02d8fbb214e428c50983e90a72057c07487de83e327d4b1e844d0c3e008420d86e10766571429982030bc61c2c13b81f124ba16e40ae8ce08407548c3c1805b1f76429c2c78ec4839b187c01086e1076654bc0e685e306ca09dc2eb85b919c10736a97844d0f2e0ef4522952311da0a7414c881103ea07b437d81cd100a20e480b407b804217fc9bb807b08f223b40cec4090e1615fa03dc5ff00420d7464888ec808b04cc24d401b840601ec6d580450832117422f801b033a5044003807b075e08a4a3d95cb070a5652101c19d00360afc70b878f2c0614fc068804500f603cca08807f00fa39ac44582032b96268429842bf833a006c022841908be117415f876d27250afe0228419000e006c03d819d2822117caca947b057e1c34ad3419d808a10640ce831b000e117c22e865113c624f218dc19d00f60c6c24d43859192165218dc19d03ee011420c801b00f60ebca1a806527de1e241b3845f08ba165418d43678e1a0d2458e93cf0b72360a18dc34f0d8e1f820cec007003601ec079831b0642067419d85450ffd0c6e022801b00f603cc18d819d000e106432882b5056219ec3ff92371f5e48f43a390228637011420c845f000e011400d807b01e60c6c0498480863707dc20c865106361bb4297870d06920afc9e785b90bd6360c9e08b170d3e19ec12d926f14050c6e1a789f7057e0c2c3718b16857f0fbc077881e820b19ec12d8bc32a2901ee03d8045083204148f18fa32382475401f808b0ba60fac42f87e908220a6e85082e90ca23fea082c01b00f60c840228419020a580c120845d03a33d9cb3781a7928e3eec1759004820b006c03d8321008a105c0ce8419000e07dc19e8a9708be11743e48651079655643b687e50f920ebc3cd8104833b120c29d848080f7011420c807b23c63e8c8e091d5233e174c01f83eb0116217c3f48411008a05c60b8834f0e1a19441d44171a14250d404ad3ef06163fec16e918a80f7011420c845f012a006c0228419082e01ec29f80d128220a6a03dc095003614fc068821d2822011420b841900f61f2464c870d079e572cab98171032359bc22e41719286210444688550fa2218424989ea80f7011404a841900360d3c0b8845d2cde01ea0b8c34f00360254022841908ba575c29f807f0e8a034c20c80e5082e210424285311afa04a424c82be80f7504473584170a6235f403d853f00fe05040e89393070a034a04ac0450832117c02284170832001c04a91a7212e3e748ce919b0b5646642ea8d3508d221543e884a5224a4fbc7f882ef139a00d48cb409583ee0254022841908ba1c349bd8a0900360d243e48417108212141f588550fa205c43b6861313ae27ac177818d85e642b20b8d37b10820fac42a87d1075e04144f58499269a2514162410583fe1e6426b88ec812b011420c845d0ca20d3c20b801b000e14c4aeb84ed020a120c240957b03da1e44a9283cf012a2d12082d37b152e1e0c42086090c0612141f5881110aa1ae43e891d3277e0ff204ac9390129006e0228419020a067400d813384ca095c880401b820a001c0ce80f300360394132825721ea3e4487d90eb08d2168200dc33b0035041618d80450832067407980450a2e001c039813309360634096865102864ae410c810508ba03542ab857b02e22fda0c6c133000e06740d385c908ba01f449f819d111606343aa87c101261e720c6c19d1116155c07992b9008a14bc00382890a2e01cc0c68bf7039226c40b88139162a2c9c6428af6831b01fc03e8e6b1982035408282190afa0d9c29782f9097606442aa818d0f1a27e22e4d54d003604e442e8fbe834f001c0ce81331b6e24fc22e888b034e4f3c2fe85952b29069e099804508ba14c403f807d127e001c0ce828901e61bac6be93231342165455e81290f9a4d3c0d387ac8267001c0ce828901e6011428b807306a60d2c38683b3026604b402486511412050c735807d257204742c9895f01aa2fdc22e85572cde05c443a8e050b530b6c17890b682e316a44d88c350b3622ec46187fb10a205c459394d715ed16560498594897f553400d8139163a372425d904882670d4c022852f0e1a001c0ce8db701ca01f403f813307dd06461d9802f01a606442c9857c87df32fc65d881f0b765422099c007008a06746db835308ba39ac660834b07660c2c19185c9025604ca191c09303f904ce0ce80f325720d2c1d9804506a61c34387862f000e0a2428b80730f5a034c135897f0b261c6c25f87550afa0e944418132833b067418dc6f700890676022841907de0c6c3e0872106360c8c1f7819d008a105c735893f00fa) (q (ReplayFast.packedGroup 6 0x1fe201bc1f70006017c1a4801b000e0414233899f2b9604343868419082e14bc059843509724d64568803726f623b442082c507d61e4c42a87d1021e04c47fb84a51fad043e5b48a5709222d9a086c00300be0d24082899f2b960084086841500962862086c6510006017c1a4810503ee00843e483af0036106c23c840709ae10dc21a88ed12e615fc0bf8737081225342d1410583ee0054001805f06921f241d7801b000e041438684190216282422280cd10220084476878309ae0b14164934d263619c43338663032616c40ff81c11125041600d800300be1f241a4865103ee00540108105082a012c040891300ca12ca082c6ed006e106c033856d25be1c44b1e834525960f741f5811b13d221547dd909520de222426e82d9021e17c484c8a150c6e1da4ae288e30d1e14cc25690a280bf000c1a7805f021a01fe00d80f300fe0ebc7358cc1043a2bfc0828531027714fc079801b000e106c0bc8449088e322c09d8143272a1b1c5f38bed179e228c5f7413b86ae25b42d2410d80be03cc003810d025755ec6eb410d80060d3c02f8007025610640fb801514122a5c079801b0a62056c37585150396152c2a1813b0d8e043209dc3af0f8a024c336410d821a0c2caa9881f0f2603bc09d93fb1fcd043658b819d0cf604320e5c8cd0889067658b869f04b61d347e99119033e14f2095c0f30836252c02593e30ff103a60d8868c80bf000c074805f00d7035c29f405f83ee03a40358417069e006c21a853102b61bac02f40b383ee0ebc024886f0102086c03080b3090e1e44a0c41298a62041629f80d1282239ac375851502521ee4114891c81d3006c074800300d60d3c298853f01a2504403f8e6b082e1bac28a8105025312c4094844510a62d12082c7450f7103a6035841708320d3c00d800703ee28242988a9702b61bac28a80e9143e1a8448f846481d31e0c30488112a461ae45898cec80d70d3c03580e9003601ac0018067080a11ec29f80810092058c082406b80060d3c00d800700d6106c02581790892111c1f891f11f4a58f48f991ef00ca19c404080e5282214fc3a1947b01a246cc2db85b9078e111436488ff17da04348fa406b869e019c095807f28220874743806b054104ae033808100923854082d63d214a3ffc9bb892c81d3106cabd804b02f258f403295250bd20202066c0e92a45000e0038003051203cc1a583b306a6006c066870d0e16106c62f804b020a3304735807d022658f418581f1033a012c01781cb025610d4acf41f1814a073604994511fa9072e02583b3005e01ec09586a10a922492082c0071b6d033600180f306a60d2c370801b000e033402584190f2e0ef45228c5f06b217a466081132c7a111c18581830bee050c2a88587161e32c2066c00700060a24079834b07660d4c20d852f019a01f403f8105033b050c1fc8592820b000c079841b06a614bc0668e6b000e0d2c37081050bd255ec0e49525033a0c7a082c00301e6106c1a9852f019a01fc03e800705120d2c1d9801b03960094068843d014a164c25c835306961b84082830b033a0a5c0e4410587660414232857d01261d643c24105889a041466881c8820b041459041cb9cd6330400d835306961c3c0038289005e01ec0e582bd061606740e480d52929072e1d9812b077e0c8a066c3530696000c37680070ca25534079819d0d3a2c6c34f8b17006217bc2dd83eb0cf603320cec30b0976109a088c72b0d9501ee4998bfb09e5017eabd84bd0a29000e1a9834b0dc20ecc00d80030096017c3a286511cd601f403d85e70e16050c504859328aa009408e80d5063e51ec2db85b90402111439486ca80f7006c1a98651198217dc20c834b082a1b841d98797077a29142f48447028628242a88025161e1b6a02fc00308320d2c20a8c5f00be0c2c259405f882a317c01dc8e1125d000e00d835306960ecc001810b007639ac660805f00f6050c5048219004a2bfc013407b8e1a4dec376803700f5042e311862703f9017e1a980030e1a0d2c01d8e6b054601fc03e852f0dc20ecc376801b000e017c0a18a090b26047406a831f12be10b202fd37b1982039401b844d0eca548c476830b097627d41a286b710aa216c44488cb022200bc085878300b642b47dd90a72146067c348805f16ce156c35e41118d6e217c3f48dd281d3150c9ac403b86a6000c29784170e1a1bb41a5801b002a194401b937b0076113403dc8ed10820c2c03d83ea8087150c25c403ba6f6548c476830b097621043c183db07d6016c42a909d215a3eec83790a30fa222242f784a50446044434884670b4e205201bc03b008600fc7bc4003800601fc735841b00ce0d4c1a586e10036001c01b8a09023a047c0a1831f28aa219201bc34b06a639ac1518cc101ca106c37080370e1603a42ed8465033a27d41a2831f007e0fac42f87e91ba61a8c385841b076600bc15e8cdb02be10d423c8407086e25cc0bf939f0b9506762328e6b054633041d993771d0e03542c9819d004a10e450f835c833b0a8c017812b0a86567c202898112662fec4cd40e985461b841d9861f0bc61874074831f0d4610249cc810902ba52d2074c5ff27ca102423c857e806f0d4c376834b26f64ff401b88ed061627d41a286b700f7215c3ea807a806f4ff41a9834b0dc2291415180e5089a1d9401b963d13ea) (ReplayFast.packedGroup 6 0x4d940d3821b1495016619e9574808707dc00a8021089a07c41d7886f043603a49d94041aaf601ac23391991f3a469c8cd803f0ba60fac42a87d1094a44949f7947b2b9654942d685b7090e07b40fc936507a20c5c3e288af139900360018009001a0104b018241008607442324043800a002400680410a7e03440018e170f1a006c6d6960319821134ae286fb0a621b1c2588a09034d0106001801b000e07dc504833d152e1f2435383cb00821194021819e8083067c0d3876911c500360048003003646647ce91a7007e174c1f5885f0fd20034072941111a6057a006c0032332469c2e98f9d007e0fac42c93250012006c003801503ee28247f8800d235219c499891630c5600de013896c801b001c0fb8015089a571402c87c90d4e0332004c007001203cc085800d000e002407980371982000c00d80730156043422680a5008102ae00480f30006001c03980ab021b49443df40ab8036000c00480f3006e39ac6608005089a01042988a09004a047c3ae86fa8083039405580410d2e096c91b8faf249a408c08683ea815743347c490c5120e14f2004c0370012001400184172af617a4a928a168013003400440a59412050c012811f096a161c37d863712c10036003833b066a2bbc57b848b15e9002601b80e5000a145c001801b000e01cc8cc83dd090a0fac42a885f11121fa40af8009082e0032004cb0f0a66029411591990156113402491a500fa00bc438811d234200248c2415f833a3e72055c26f276d00de00281f70006105c0558467000e00dcabd815f141214bc376801b02fe12bc21a84b9033f27b4273836105d2400a0bfc1f7082e119c0af8a090042001c30f819f034e07040bf8661068505fe0bf81a6838357340e0947a83e304fc50b89ed28f6548c0e0c5b9011e33820cfc1c128f616e44c586371399057e0038073140246647ce91a7233600fc2e985ef07d6215442f87d10fd223041fe84a5001613b489293ef28f63fc40f885b902be0bdc8cb415f9ee22732055c0071b6e02aa0aec88b00ca4fbc040803113b6096c34b92371f5e493481183eb01de04360cf869a8157001420b81f7002a000c00d800701561bb42978a09021a12bcae2844d019b46647ce8ff11236469425d931b09c6067c60a810e8157000c5008059a34e001c37140058efa016400283af0006006c20d806708f202ac3e493ad0f3a285a055c41b00b2101400180ab02c63aea055c41b080a242202cc00500b2000ca08841b1d0e285a02cc00703ee000c00d841b142e02ac9f780cc800b0014003805901e6042eabd8fd480b3016408580051cd624fc6608aff04320394001801b02ba1c5421b843508ca119c20d815f080e072c1518702839721fc2be415fa3323e748d491a7007e19c44f2415d8216001406b8e6b28ba000c0af40598efa006c30f810b000a24fc23380e50006001c02c87150bc619242f187690d7e0504405815c80b328048d19199090a11341f491a4800b1df40858003003601f4002805903961192101c33b066a2b320e5c41b0e2a15b462986ef143e150c0128ccc80b3042c002807d1cd6000c20d87150ada314c02c93e5142d01664718226800b042c0728003003628048d191991f3a00fc02c91a92716215442f88890fd246647ce803f01ca58140029163161e1bc429991a102c6130c27684a880b33e7401f90970bc2223442f885b0fd222cc02c819dac0a458a02ccb0f089a14cc8d2858f09aa01642b78739032e068c552410b833a001c085803703ee000c00d841b00ce10140408049039507c650091a7212e46a47f8867105de0b820e5c4650086072c0f890a505d23ffa0f8c335132d072e8d191a723520ee418341c1a332425c8cd91250f5622320cec01b0006042c00380370836101c202861f0042057c38a817f8bc621fc324415f94022422086c33b066a28f457b848f15dd042e0fb80030036001c20d806701e6020402480ab019b1bbc2328a1f0167069c4e640ab80421bbc50b85ff19221c54196405f8f8a283a01bc0f32af6239a001c003075e006c02f86ed0f920d2401b94112b9602ac07980b30e0e1c3420c852f021614fc06883af1cd6330410e8aff088a504446980e5021a050c066809312e903362268a332aa20332086c1970bd90336066809c820b0ebc0498990819b2c5c34f819d04b63f3a059c00300be00dc05580f3282239ac1a495cb2bca1c02055c037000614fc06883af1cd6330410e8aff0036017c3e494110692572c1e788d30166042c222852f08321c3428b80e5064202ac01388ff02860bfc0668ad116660a7c5e940aba6f614cc2268a332aa223b45048143023e065c0828d7313e600fc69a885f0fd202ac044916d22e2132c8ba40b381a201f4735801b000e02cc20a8a1c816739ac6608aff083615b438880b3088a043431b846502be150c113410d8cce15fa082c9f5068a00fc1ee83e710aa217c44487e92c0a45b46a891608167188c4bb40378006017c1a48007006e0414059409d962e2c6c34f867b013902ce02f80b30ca2006c00183af02161064386803703ee00541a487c9000e11140bf8b170d3e043433d825b0a8649bc408417f875e024c26b410d962e1a7c0ce867b04b63f3c40840b38006017c01b8349000e02cc082c99f1bad02ce02f803701e60084003841b0096020448980650d32))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc5008041069e37440018047010206fc3ee898a82431e1c29841118b6a08b42e386c511d903a655b8c97091a319a02dc78300b603460c68fba8083000c02380d101d2044403e81290006044407d80fd00fa008c04980f30766011c0398a011faa142c14494510d52315c11b89670082054c09b86750316402c4ca41118766044403f40e981a2000c02380e900fa0484094ce171b5a09043c794250b8504860908229142d04860018a01212e03ec07e83b3008e164c0be8ff10c2e0ecc00180fb01fa011c2c9839d016e20744b4802e82171da405940e981a2000c1d98047010206fc07487dd1402262a068c3b306a6042c088802301a2044e0eb82a5134903461d9800306a6042c08880fb01fa01f4079841b0152034401289c7011a14c2088c003008e00540fb81bf2ac652ec431410b86a60ecc00180e900fa03f407d810b021b051c0be81c3028202d2085c74506a603a403e800301f60ecc07e80a9021600944e380ad011a058c298892e82170d4c074807d01cd03a600183b3008e008400a81f7010206fcab187d900c21f74a0c821b09561e3c76e8aed265e3c4c0b185312a69039e0688002806303ec07e83b508ee00c2068c047126d033674c8ad8815f1f5c28884170a2902b6090824a8157242ca1a40a588ce467c07d80fd008e08a496f8221005e466c091846912b6467204ac6712351023698c84171af9021e05f8002810b011cab188632b520a32041c3b315c6374203fc003008e0204032806100d736dc9848a6280b308a4188871880971b9c3d784e510e5011601883b50e12024c2bf8c0f07be4f3c31485ad022209fa021c09303fa0dcc3bc40418fa6268201fc8c90e9e024c09e40379fea13247fe40318442223a013d463265d006e96586a3001f049409089f1058d00361928aea80170bbc0024007811a458a002c2dd230d000e0068003000e50440558007000a003420c800b193204ea003c0050832001c00180050016003473584151b5621140898c46801b002c03f80048017002c20c80048017000c002800b23be39ac20a9435108a2382005c04b01020194a1a4005801a000c022800b000a003ca08800d0a7e034403580031b56572ca3d8c99061616b42db85b9004e050c66a400f801a000c022800d01e6002c0028003000e04ac0418dab01e6106c0fb8a090bb60054032808100620fac42c9325001e44048818dc11f92578c3068036801f07dc020800e80170034021800d0006002c24d800500360034001808319820ebc10e83ed2822039402c91011f1a174c01f83eb10be1fa4b0288d3211901661d78dab2b9651eca928789193201642d685b913221b12005c00d0006126c00680050006006c0038dd701e6106c0fb80152af65714504844d0a66002c041d27d04b6438a005c1f701e6002c0208dab001f0d9c1a7400ba20235dc7c690f11f9243fc2e9803f0bde245427183eb10aa217c42d87d10fd222cc05780b10ade15c4073800b001e021c3d884031aa60c22020cdab04b60c2c67f400d80060104006919e8083020c020800528220394001801b238247942ec8fa3007e0fac42f87e91f465814469916a81070104002941101ca000c8e08fa3007e006c850844d0bc24784042841707d6217c3f480ad012a020c05240ad869202aeae59434814b006c0358129069d02564818fa2810b000c00280412822106c74394348083000c020829b233d020e0248ffa8083000c0b880030836019c0408049139d001602080050087000c0994041800a03cc001801b084a001c24d835306961bb41d980410e1e1c3402180e50106438c8808d771f1a0e0c87885bb007e17bc1f5885510be215c3e887e90faa02b405796050c16002c0438085032e4234a1a86790cde23042018209143617d4a38871b09ee5272041c00300b350d412d8e0506160b7c90c40438a5e194425f40418efa00160028003001b428412f91e2800b000c85080051cd6467c1a58cc11bca003457f8219286a0c2c8c582dd02863fea006c003233e0d2c1a980050036010402190a10dc203947d191c1007e223442f94350fd20c2c05696052316020c8b5800d0c56557c378870b06ba25d2020c0032142006c02080438e1a479c850943506162592020c61f23c639ac1518249225e0c2c8c5800d0bc6106c30e93e4801b0b7c8f34005800a000c14d40058006467c1a5800323c6000c8508249012a44ba001c043000a000c020800d00b2580c70a841918a901660018005001a24fc735805880ff012c003801503ee218a020c00d0086000c03f94112c06010203fc00d1cd6001403f84190086001420a8003000e5794089932080ff001420c8005001a000c1568179121d010e021800d1cd624fc002800300b2580c70a84191d7501665008a1700ca10641f88c1f0e2a4eb43ce87c10d9616e435182f9279d010e0068e6b000a10540018a170832211447091a2801b00140258003001302040328a16800b0024002800d0086001c02c82570676370456c4059800636b4a0880072b2a51ec4454043801a0014079800702560cec13282570ffe03bc7c8400d801200340358007000a03cc095400d8006002400694112c060014020c07f2b96222a006c0070006001400d815d089a494415a400580060024006800500d6105c020957b0036001c21a804308ca194402c87c90796) (q (ReplayFast.packedGroup 6 0x47f456c40f383d64f0a074d565005d039e7438420819b262474340af93564f92055d31925be143428785fd1f8902963279498813b0354a57409592ae430a043c2eb2131021605682ca810749b48cb4081ab664d3426f406b843a1f241e6400d86760cf4006406790161202031c14104e600bc3ec89c880c3482416e902880bb0bc4a34405b81d2016c559848f18c5016e24584911531016602481bd03661a92023c52f2bc901162458d4480871b0c414403b97a62ebc1c88b328063199492e4015a5fe4f92004c14103860ffa001c059083200ec07980150012010c00180fd00fa0ebc02280fb004600c402380930226303c06680b7017e115c017873b02460bec3fc843b12b1016601d80f3002a00240219603000603f43e483cf00fa0ebc018840108361c340798003008a03ec07e80230dda011c04981fd017602dc089802f024650d4213809c8077005400480432c06000c07e807d075e011407d804700761c341d78745016e00bc05688ec8077000c00a807d001203f402183af008a03ec0188047016e00ec3a2802e8077580c3e483cf075e008c0568123199223b438289c10075011607d80fd0219010e0218031142d010e0048015000603ec07e807d0062011c1a586e1017e02dc4e5822b045a0504151839d074a07ccb16403b823624bc0558958802b000c023808100c200c4004804300d600ec20c8045002a1f746538df304a6374200ac003008e020403181e500c2010c03580152ac607dc05487e3059e06dc02c92cb0165016648d82d1126a14b47dd84e3214d01160048043007600c41a5870d0006011c0408061008601ac00a80630766093c0df805b13ad010e00a80032ac60ebc3e4821b037e0f3a01dc003008e0204030803100d6019c00480632bca16ca018c0090006011c032808101fa00c43e483d1079e07fc2c182208063000c0238065010203ec07e80232b9a00240188fd501261aa462b8779028e048c056803b0832010c18293cf130a16b42db85fd04fe01140c580410f16402c5e740438006011c032808101fa03ecae680ad0246051c0118fd50126315c02188a5069500eeae68003008e019404080fd01f6008c0188fd501261aa409180f30012106c664845700760c144c2900b15b22f645f385210a3500ee001804700ca020401180311faa024c079841b01f603f435480092b9a048c05681470f120d2c664877918ae08a411b88a503160fc413f88e103f623e40c140318012000c0238065010203ec07e80232b9a08a401884190a5e105c01d95cb04424f3cabd809b2abe16b42db85b90bfa00bc13f8983015a062c227895b017e010422d857d0eb24f1a020c3f712d64f1a01dc03b0006011c03280408077000c0238065010203ec07e95cd0e1a0d2c185805911d900c60048003008e019404080fb01fa008cae68031083600ec38a8c1f275a179c3ce87c100ba572c11086a907ee048c66480831d76468a041c32b131a256202ec00900ca00ec00180470083020407d80fd04520c1449b403b8006011c0328081001200c407d80fd2b9a0d2c62f830b00b200ea018c0fb01fa0194ae6804725be3a1c018831102a6307c35440319d0e08a404c8137005e062c0938cf4801300c450b834f0082106420a8c5f0062017402080310832000c00480e5082a112c22b86ad010900c602084190062173401880410832020c1d78003001203ec03e8415008e01cc1a783210452008c62f859302c6115c6458db4806308a404183af0006002407e807d010e4d946d6878f012a572c9e780310b5a16e436280b2812b000c07d80fd008e02dc01780ad110d021e04183af0006002407d80fd00fa010420c8415008e021c1a740838012008c041850b2b9a020c001800901f603f403e80230082106420a804700e63f540498a010d52115c04a900b17e90256056812300463f54049845728a211dc144835118be164c452818b132a26bc645408386a6020c50b4085a3be47c48f986710929020e11483530106000c00480fb01fa01f4023808515c6572c110803101360294017408586a6020c001800901f603f403e8041083210540238c5f016e0a1c4c18084810f08a41888099026e00bc093808598be0394225845508ae058c8ef91f123e6473c8eb91e923de19c430784690a6a10aa004c0090006011c040806100ca07dc00a80850082002420c83af0006011c040806100ca018c00a8021082a06fcab1821b2832112c255878f04f21672004c3530006011c004407f8f3e26f2020c00300fe010403e8095010e03cc20d80fb069e385c3c8824101fa011c44595cb04424f3c62b85b706d214c2043c34f1c2e1e443c68003048236b41d780fb01fa021c0be83a3022202cc68c89e7279e303c07387e706f90296056891a812b01fc01180950512280400180fb01fa01041a780470a163f5404995cd04424f3c3548c570b5a16dc2dc85fd024602b413f80af031602949e38dae814b142c9e7807306fe160c17081ff1282402a04aca01000601fc020834f1ba203ec07e807d008e425c04a9197014a05f447540a5828237440c280b5026e046405682d0812b01041a78a010006425c03f91a700fa02dc05f83a517b6000c84b9199111a215c4408dd101f603f40be919f234e0394052810b012a125a03fc041069e01fc1d78015000606fc9d9956280ff) (ReplayFast.packedGroup 6 0x165a0c2c62505cd05f611684fa82db08ac4b8410f88ae2552053c22b13a5016629082688053149448c4027804e000c0b68027000605f422983f30052029c70a8b2314e629345368567086100a60be84530bca016422483f3004e000c50583210c5e0d446db8029021e480c8ef92fb012905f6013815b8006108a090cbeb17be158c59c40a7875e086c090402980524bac70a818b014e239caa692ff012a0b52053cfa52366068c8f740299c2a062c0148095014e00b2087c1632a7e043c54b824b0085043e41881350576193408789051606149458040439022010c4c34121a40616340e94117894611ba087cafb1896224462740c1831216c49e440a7a5fe239a04ac2b51b3e29cc2478bc0811b4b7c73d4065868e136a02ec1f303f2029a02cc221289900a6014818a809716440c684910b22081c0c6404389220c0a013c095069e0bb41d78021004e116402c80170a621bac021864704421f1402f8773122e1c9c2058d7c808714c402c8027002e3b8c9c8845708b202541a7841f080a1404025804300ba0c2c02d8249021e0e4c8a24059804e114404a834f05da0ebc01080c10172086c3ec85310dd601640d786512cb6095c0a2828904f219d408b93950b7e067c124881903560bec14d40598a62030422b8459039e061c0c28a5b081a07fc03281a6804f02541a782ed075e008402c853102861bac04680270c8e08843e2805f0ee61c9c20581210085009e0468059028602541a7815b08261124013408d812a0d3c02c814308a605f42ba853100860c2c55e808d08d60baa0bec45302b7050c02e8321000605f202cc095069e0bb41d7821b0a62056c375805903a6480c2a684a3028e597416194850df10b0e9ef85bf0f8a245a02cc6eb02b60ebc2bd85770b7e0be49ef8059290a0b0c1248819215a447417dc67b05690b0e7b182c285f3086c3c995830596010a04ac2ed2766050c04a42ed86a636dc04141c18f1e50620d3c1d30182073c0c2840d083d00a601489a2804f010c013853081e303c40778eea8233046428a418b965e2ce459d84fd149905ee0d381c1031605ea175cad116662f3c5368bd100f21824776411184220442092c2c9058e04949dd42e7852652ba172c5b90dca368a171c8030ef1025604a82e305ca0bb47e042e585ce0b947e94095812a263c4ae42e98006282a171c2e905c60bac81741678f7a0f0c289884b03c6059a17bc4070cc21202179c2f51e010a2697f8e8705110686111880b25f500a60d0802885c33ce40768fa6850f47ac80084d323f50626b198189050d0b6e79f8f3909963cd2156c6d905590b668f391e10996477216ad2af256a132c95540059fe6001484c42c587620b12168c02f044626da129c25315150aee09a82bb10610b3e244837b0e5e0b22123d0ad226e091c79f41ff83fe0d3a125c5250a52092a0cac6c70329094e1298a88859b084456541a18342068c7bf42bb85762392161d1b123ce0bc4850406180c20bbc16b900c8583206488e92f71e290a56b03867d052a0b0215fc47511d905f62118517083e1b1c29884050a022a5c02d824902fa0e4c47891bb1ea6495c0788a9e82fb043c2c8860902f9009e6be802702410ab654f8ab30abe2aa2150c26704b63c3a14dd0bd21ba0b6c88e40eba3c23ed40758f60852f4de414e4015802a107a0f8d571099a56620d5c1ab03e2425416d90ac80170b640059094851b30641c38b4e8513120c24080df2a310a1e9e496330b7224c213cc06d0622254a13bc50127c909ce26091c284df3d8c132d0a123c609847994263a14e47dc12fc2611e71095e25181450fb2047418f41e791ea2d2c0f3425389161244540424f881e317a126c48f1851092e3ff8b01091e2c7a124c05b0d6a2a5a120c479083d088e06d88c6833f0174065819e84431e441664207891629520cfc19f26dd06de5a281b7263107fe2988b45036e35f2053c0a70fad07deaa086cd0d562ad20e8c7d9063d069e0d381d083e30b5c1788f4704c248aa0d3c1a703ed062e130818a83833d5c0e88261038105ee96181f080eb01d40bd41f7a1ca43ba0f8d28509964a4a0e8d119221243a20e0d2cf251a133c95f418b9ed23d542658f5880eb01d40e084e10315070603a8695251506fe98c816282f734cc0bd928f09864b020dec1890a9d06de55e9617265d06760ce84c4834f1384264910c833f16a490e419d91f6446416b9226832b06540ce82db1a1d067691282d722290656934920b05be43620c6c59114ba123c5af400f801e0b220c5c4cb2501042608485ca80bb0b0c02e910505e63f220bfc23b04021cac1178ca7047608e44d98201003a007c0ca417da826500482c84cf207505e6314837105aa162a0b8c09f0f41005e00b8e0a82bb04742c4400d82ba1fcc006415d801a057418c87c70dc21c4c35180230042057e508868682bb05744c2958682bb1a1c006802300420ebc433815d0cd620dc36e896a82bb1a1c433800d0f8e4d9410d81ed261207a41d187c700460084646868b14221c4c32c93a9125626720a9c75307bd04ee3d88ccb03b104ce59c8a4d091a2cc2095d1bb23721cf48da412995ae2b6c55c886915a900361268a010f96093464693b50019048e1038a46822308541058a38821b095c1318f0a82170804037408788aa108a041d26d0106021c8dd40fb95ae))) (q (ReplayFast.packedGroup 6 0x2934248807d019100be10880930046015459d8b3d0a5618241a380db01be2cc406b840528c2532459b8b330ab200ba06fc7bb091650fc33940db966a036c9e8811481b72cd42c2864b0cb2199459d8b29075a2ce43dd80db0922293406b8ab900aa2cf436a8609068e586411983e311ee23bc1fa889d102e5324ad18537166d036e59d80db0daa147c55c8ee1117623cc30483470dfd036e59e8ab900ab015459940c99572083459886651652196459d87b529563b8203ec093042a01f49bf8079157101f63f688bd1dc22ae202ac07d0a4e032459d80db149a122c59880d70f761e644b1814301de208c07f85570ab22cdc21a8885263e154c06f9461097601540c180bd082e3c0a07fc33b01ae149c108859b005e22eca3087fb166a053c3e740ef86761cec06b8b3f049a59b40179461166903260118659026501f6293809301de2cec0118659019229345988b3f0f6201f2077c7bb0a4e03bc2978b3506761cec29140ef8126477a072c5271665036e10887bb092257c445e87ed012601e4a55937f1652199459840c99672149c108809312c6008c32c86550cae29340998b310192030c59e887f00f203e43f688bd13261662061c023149a1edc03ec0790be500be0018435166e196459d87bb0cca198432e80d7087209044698425157208443cc896307e20fcc223844b08922ccc2e585270b3622dc454947d165a5204017807d01fe3c0c080837b2752087452c81ac812f2ce404b8435166e030c0398b3b0f76124452685e9145e2ae41fa8b35042214842cd81dd093e2cca061c435166e111c22584491666030c20985e9149a124459d95bd19424c2c59e8b3f0f961c741c588c481872ccc55c85271f6e4b1c06185e9149a03bc8f740c3882a3dac96280ed0ce2051204bcb390b024bec2408a4d01b6124459d840500e62cd41f98413082a2ccc061851916b101ce55c80230266293459c80e5012e0bdc03940e58a2e008c0998b3902de10140728b3482df1964a528b2f1942008c52684810f4610d45949593054e0e2c9f340e5804604cc32c94a5165e2ce4526956d03c22cf2039c6590046293410a8423294a106c0398b2f07ea101459a8521029e502c45d87fb113605bc27f921b06421b3ca378b3c812f196407280972ac6030c1f9842285ef155c32c896305f610d422e951f05ee0fc439842fb966e156459941459676008c526402b8006040c6fd802b043a0ebc2c681f5028a56dc0a142f98006041a179c003020505163d3800326c100ae02680490205006600c802b02890aa61548efd0d0102061ca808085db1acc9f9933485d709847dd42e7a3223cac130909485c3593423742d79f0a3b9c1308fa885ab4b7c4d981f32bc90b165d6848b176d0b0e2bd8776856b1edc15a42bf817e050a15dc30b085d0ad63dd8bec8537145c70a829b11c1021e043810285430f4c514824d100d003e185800e810b0c34042813685371b7c52242998f32160ca2842978b8a5654498425384a62cba121ce6f04850a16978853084f31d0427c920084e347e439f91fa84db18e4ab742698e2e1c52133c5e70e16281449d41cd80460732129c26d1675093612685670aca2cfa126cbeb0ad62ce2124c72925a102860a0872713850216050836f13320212121cb9f070e2cba0edc2a103b5081e87b82850dd106461d78f03269626ca090d5930241048e102812282af0c3c277410993de243478482431e3d03d616b8fee81bb3bc41798f3e819b024c47383b502790236202806680c7094c13884910499018616284d680a7299453b8a3b1b9a29ca018c0f50211000600080310e1a056a01fd4ff1e3900c600180530946050c01f834b0002108c387852f083e57e473d93e502960334743831101c23f840c381370d1606ec6db803080a70004211852f007e107c387834b2bf239ec9f2814b019a01c474380530cca0dac3ce403f883e00041a4808c806339ec9bb81aa8003000c018800115560d4a000c41f000200c43ad876900c6108c2f1802106a60d3c1d7956b0a62101401f809500c24282018c0632b4e000600180630062107c04980010846009c1a9876d0736228429884050286010c1d440318002018c010802706a60d3c3b18757075e081a000c0dd0126186c3cc87910f3e018c20f95950846009c0008843081a39ec1a983c51b12283498382488003018c0138353078a0d3c06e879f083e16fcaca826700020c7c0ab80311d060afc706819080031e9418681b51d86000423f925c84cf325433b814a81bb018c20f8423004e0d4c1d783c701ba050c1ca853102ba1014125809511b9092e04a8f6281bb018c013841f2b2a108c06e8e7b083e01c46c4824881bb0d4c1e383af069e375c06e82bf0a0a0c2c09e827b06d60a6206ecdd701ba0a5c6c482be8493107c2988501080a4d6402188dc840f232409e40638042018c2f182070cb61fd43518003083e3a1c1a7879f168a0c7c0ab8c12840f018c65086c680c7000c103405386163a1c03880af02960334031845100a5081e1a98423083e14c428080210c8639ec9bb8809294907fe0a188ec821b043443641db8d763dba0e7c87f106a076a078cb23055a47ba075c0eb01e20b8208cc1451b4204620d3c25b04ce3bba0d1cef7205a09847e0419f880e14220c6c9d50a05037e06f94e880bf0ebc02f41898b7a) (q (ReplayFast.packedGroup 6 0x469a0fbc287055a3ff426581f6859b26b403042b982ea0d7a091cfeb204240747bd812320310ab614384cd09ca47b20d6c1ad1e7104fe09f858c81ff04fc07f4145827e0512070c13f01c1021609f808484cf04fc1334031827e00c2037c13f00dd0a9e09f863a82bb04fc0ae4153827e054a04dc13f0135042e09f810a815b04fc05642a1827e26fa14ac13f14090a4609f896a84f304fc4b74277827e11b2139c13f12e507f609f81fc84e304fc4d9406d827e01b212bc13f07bd026609f8098849b04fc2bf4241827e131a0fdc13f03f5051e09f8146827b04fc09e4137827e04da119cfbb200609847784219824a4fda047c13f011d081609f960d01c616320ecc2052281073e15b8d02835b155c79f82db09ca138477885f71e6103963b7872901c9068e9a08efa8317000c73d4183aaf6234c0c5417d8006068a020c13f008105e61c38a7e82e308a43fa865b05ca0b4a0b6c47d08c1059e1118482824718649d192ef195902ae055814a8193083c064407d8ac201f204dc78d013501c62b28070821f082c091401580460052074c23f0b7208a42d682e3047102f615781668033006412b40a7867613d204ed6090529002e1bf800a81371e640bc40718422149c0ec404182e209f201ac05125d5005600181cf002a188404e9357020e07ac0d6864704320e7401a80410522029a01ac621013a4d5c0384015802a4e4c310809d006a01c61a58a0a806b005408381e9006a040a020c29d046e254405140358456232432394a7006a55dc52d809b017a225c02082bd01d1005600a818307ed005600a800300e208cc1da810326da024c52d872b05d207f41a94015802a01c61158233076a0bcc52d809b08ae000c772824d08a202f497f816d0522107c087807112f605f4020416d84660bcc01a824102da296c6078143112e0d8c476424d8c8e0906120824d04bf1164179424da3ee429c001825e84830fdc2f285570482296ca9b4241846605b411580030206000c73d8143021d073eabb810282db229c11940358006178c1fb8035045605b4081957714b63b94869880282db178c1fb81cf0eb61d3ca5386210456253c09e860102da17ec4da418d81aa06320e7c22b0bc61f04310874f039e08ceabb82f2846315ec901420d805e09345e985691799010e021805b0aca157c1568c59091e323a0fbcfd320d6096c802402d83a600b2095c12b04f209c20f7c1ef04e647120f7c4c909aa47a20f1c1c50eed04feafc813e83c3115c00041df924e28945f541dd83ba138c26e91ee83bb3ffc26a900083532a7ca238a82830f061c0fb8374831712040c2848283071794211417b8c224ce4998416f87560e9c5c841698a4e18120a2c5e3296a51344b995a682671f143e18db681a3275c49180d0822b040400ac0151bae0454a18812f8006092a08ac0030b7e56540b685e5002a00045054015ab2a16fc04980bf0006040c228845708b2160408a816d2aee178c607936d025e108c20f80150a2e09dc297817b00760a8208ac00303de3b94aca8e7b01260734a28821d00dd02fe05f82f28203024ca5240ff827a0f7ca7381d48117022c68294c3296503be2db85af29ce2522072cd4d27be1c943b74007a3523e74003919881c3050425392d481bf1c34ab540c3abbe530c76c402d805a00ba04bd34d2b66554203ec1772871019604995bd11cd0156117952e805f2ae40328b3b1672030c59f87b10422015459780c9109e22fc017809708e22cca017cb390422019459d80c3167e1ec402a8b2f0192213c3f782af068200bc526818b092201e49bf852b0a422cc459e867f166901560328b3b1672030c59f87b1042200bc02a807d149a06a4248807901be2cc407092fb25ba109459b95930e3a15040ef88b481bf2ce40618b3f0f6203942f9407d80aa01ce10e806b81aa0be202ac073167a2ce40618b3f0f622ca406f8a4d012e01ac5958055029a01f439d8dba80fb2ca40398b3d01be29340358b2b04622ce403e8097043a0ebc28b8521166a0b54897406b8f92030c59f8b39005e0d24279879b00d61c6c3588b3306fe348a06fc0651676030c59f8b392ad22cca04bc0651676030c59c802f0916025a039c0651676030c59c8211005e14ac3048073165201f43ed864f01be293466980979662025c06b92dd2b2501ce00180c3167e019459d8b390a5601cc45d88f30d6a1bf2039c06516762ce4af8936d1499019601780652ada2cf2032c06500462ce4017896300e604cc1f9809729c60b4400b82f680cb008c5268b3901862cfc3d8852b0422167c45d87fb0e76019206dc14d064e1f3a061c0c301de293403c8b391666149c10880db167657c445d88bd0ff61fb446a81e30e7605a206dc0c301de036c59e802f0c6103be5268b39005e12446508b3a81b70d1c0618a4d00f22ce43db8b330a4e1cec6b140c39672008c59d87bb1666149c10880db0b3e230c42880c3165e032615783410785030e59980c3167a1cec0a180c881b7008c59d8b39005e122c598809701ae156496e8b36819308743e283af005e0f3c64c8003072e2cac596867d05723fbc9b5807c818700bc0618b35145e2cc459c80231ce62cea061cb3900462cec3dd82cc80fb2ca471682a5028901561988b2a805f2ae459c802f00aa2cf2017cb39012614ac0178b3b0cb2030c598402f805e) (ReplayFast.packedGroup 6 0x2e3a9875f0016005c27980890dd614c200bc75f0ed6005c3a98769001602fc01a81430046000c01c85af0d82107c142853110860a0c01d8093006d00e6351822d1016200c06f800321921e7c011831d040238f201ac22d0bce106406f80ff1c2e024c1018286802f1da401a400b80721a8c00b87690ed6002c3644039abc20e5caed86a30592005c3b48363007200941cc83550ed6025c9a692d90ea6095c0cd80ed024500e6af083971309005eaf0839706c60e643b5809725b21da43a9837f0152005c4c295db0a2e00e412b819b01263fc201cc02f025204c40e68ff0806b00d400b8cd6806b005c3b586a3045a179c01a82cb058e342401286c900f6118201ac0350d46179c11687f50ebe1a2201ac6a3006a04741b185e70ebe1d4c01e822d0072022436480ff03aa1c143168437012a066c039904a80731a8c01a801f004a0e5c2f3803d045a200c40580e3043e02b201ac6a30bce005c3b5875f045a118401a87f500a900d63b580170d46118401c85e7036a00f4116804f0126202c0768149006a045a027c76b0d460b242f3875f0ea608b427980ef135900e62f380170d461dac3af8753045a062c10085cb087e118200bc6a3007a005c164875f0ea608b401c804f0d8220b2027c0390d464d143644039809e00f400b86a3059213c43b5822d03160c2c505803908b5013e01e80f5002e3b8c35182c9072e0d8c3af8753045a179c225804f00fe06840668117833602547fd40f5807a1a8c00b82ca80f71d7c3a984f3104601ea076c6a3045a11945fd85e71015039628b81be8107008c01087f480d30a0c0eb8802807b4e540018a0b06a600f4034872b01ea09ca034d3950006039450583530f8201a40769363017e00f401086851b6e1b04382834b01ea04f40fd8751022e093c04141178042108441d93e5031503d60768069105d03b605f9395000603945058353007a008435f86c10e0a0d2c1cc808910062e1c18a84210296062a072d395007a399c1744069807a1da43a7875b0ece02fc010939501ca074c96a82e906960d4c4cd89d912f221fcb0680692a322c14ad740e58006047c505408391c2020a065d5e1000902c6109880e8143084c406409f84261f7a044c75f0ea604f2041d1ef174646ca039c6a711c1002e2f38464800b001400580f51f7501a6a6584a32ae500f605f80e5007a0784072803d017e000407280730af6480c3ab876300d200f40fc81ed03ea02fc010939500a20d2cb2d88c9028e0c7a01ed3950406039405f815901ca01cc0508399013e1d8c03481c7010602fc0108197234a458c84b91ab1f3a022401e864501621fa442f85c1233221f4028811d02ba032c1ad82230ccd0286041823100e5020e0728069017e4e540e18159010501ce034815f01ca02fc9ca8159022e039405f939506960d4c370807301da0a44001835313861c9401086450c8e02840cf809504c903b60768220822f4e541019395017e045c0998069032e425c8d58f9d22c6177c0448083048215ccb2e9198826736dca198a62822f039403480bf00424e5431081170e5648541cc811d010636dc04981330c820b3208bc0e5022e01a204fc09f08dd057e02681b9027d051e1ec810a81db01a40dd80e5017e051cb2e800081cb02fc9ca81a505860dfc00180bf272a03945e68baf14da513c423883d02e2209c03c8ad081cb01a416181c714b20e6417480bf272a039453983530f8257fc0ae87291b0a156453840e580d20ba400182c3038e06b41cc8081272a0d4c52c87c101ca05746b980ed05b101a60af8399017e00849ca818f1b6e298c049813316de1d5c153829104f601a42fe82e0834b36dc0998b6e831f06940c78bcc834b057c1cc81a5265e23b20d2c57b03ed063e9ca8baf02be0dfca278847107a23b40b8c39917420dfc15b932f26a2330c5e5415f8586034405f939502b319146db411f817e078201bc1f1006e55c2040c1c303c50156224868280231edc51d852b0422053419986d700aa047c45d86f50aae004453c9395005e04c40b593b10fee1ac441987a9034a4b8a008c6f50aae0bf40c7855b005e29c4040801114cd047e3db852b04220ca202aca69023e29e43db852b04220ca442588bb1f0e194c1978054823f1b5c29582b280ab29d4473809500aa23f2069cbe7055e2ed205ac7c906fe0f3a006c0d3004600840af80b50bc61f1c22b80d3049a1a8c0b880030019034e01181e0816b115c011956d0002227a004c11f009a4bac00481af037202d40698159026d084e1dd838304b615e20bcc2132b5905960bc8a5282a70724aa6828300750326743818a80e7114c000403f86722c2a01dc07303ae2e1401f802305aa008c5e787bd15a2032442587fb068203541db8bcd02a620ac01d820d07aa498c47095fb1e99054e0118153179a3d3414d816482a72f3406a8ad12bf62f241f0882b033500fe0118bcf0f7a2b44064884911b60d0406a83b70d6200fc5e98bcd105600ec106842924c62f2ca338f4c807f1ac4568834100462f3c1db800305021afc3608bcd100600fc28b870d04ae054c1ea87290e562e8c12e403f8d7e1b044018a0b0e0a09cc1a581fb13be1cac11b803e85032b441078023179e2f4470a828085ab0abc5e742d3871a00ba168d0c913a101ce0398b84855b01b413b407380e62eba143cf2d2b3a)))) (q (q (ReplayFast.packedGroup 6 0x70c02680bb0372021c05c83cf0f1e05043eb8da1290a0812043c1c3035e0134b2d80bb083a00f40a081c5037202e46d0960d010e081421a8a0681770134b2d852f0176078401e8053038607140dc94b9002204acafd805b00b902f605c87d6817722641a640ad818206f2043cbab0d8e021c020926a806700cc06140a9868202a2044c387011100de28e8036814707ac05140ab844a05ea054c20f0179028e0fc80e0814308ac133409d873e00f41ce409b83de47ac8f784c3238d009e2298026812f050c01e88f88127149c56c408d812a0a240c5408982ea5512043c8d71c1d01fe16e8ef080f712040b3811d0f6501ce01e819480db1a8c00586ca80cf00f40a1405d800609ba029c143007a1e52027c0a1104a0a2a013c06d00020144b2d805d00da00042f28449004201fc2df8067296a51341fb807300a2050c6d08145094606f4043841903fa009c0dd8cb1040a0f1c122807b0542013c117831300a60104075408780ba0216001842080ff01b400085e500ba000c0288217084232343798021023201ec29887f50e1a3684357407b83fa14c202ec06d0002104c00185e500f60fdc2df805d279202ac73d405d80da000420984490042179403d83f700a201cc02e85bf12fa4f7c319851080f701b40008413000601cc02885e508920084008818b1d0e02bc804897d1c2a03c2039c1e100db0afc179406b82862a9c00e40618336050c00e402d802200b202fc12729c101665138352809f013c22b8423083e1414150404f8452040c00085bf0892023404a404183be24a45e6401d9fe2004600e8039009e01041588a3b008219a40278e41067a0ac453986090f6a007404982110a560044532805914f200f43e2802f026229ac53786eb027a017c3958a711486299a02cc04f00820ac453982110cd2390419e8609003e3a82027c01d043a01ac0c58041054a2e2402082a51d0e000c04985e91706122c7b14041803a00e4020804f17da016419e8395005e0e5c5f78be71ebe23c202cc01d007201040278bed00b22e64030965727662fbc0178be704161edc56c8f290301018602c801d00720d3a02cc01d007201040278bed067a062c02c96572766000c5f7802f0726290202ccbe706163ca46a0894d17de23c4017404f803a00e4049804f10ce0d3c02c81571a810166049801d0f960162027c01d0f96024c1cb805880830104017804f003a1f2c049803d00b30454344404f803a0104017803d00722fb45d38bef009e0c841c48ad921aa2f9a027c041005e00f45f7801d00722fb410d83c917ce0dfc19e90d515b1010602081010039010656c804114ea007401c8e411bae0d1c03c952917ce04d404a87b71c6101060118be700462e9c56c801d00722fb43db803b82d22f3a00ec01d00463f54141803b0082013c00e802301a6000c7ea8da7103600ba027cbb50406013c00e800300463f546d3802f00820a0c162957b2bf60fd45d880590075013e0018f62808300740118acd055e2b6200fc52505d900766db80932ada000c0514013800639ec0018a0b003e00e43e483c500260e54020806103ea013c00e88ec80c31f2400f83c50082004c1cb839500da08fc409803903fd010605d8fe3055900763e4801f078a004c1cb8041003a01b403d401d8e0a0e5c1ca8229000600e43e4836d032604f4100865f039604841314013803e0f1401c87c9013a018403988ed00061c34103870d0e0a4b7c114807f0026007474588e080ff00f403dc813047d01ce3e48039003e0f14030803d036201b411f8813003e0f143e4803900c206c4036823f055a000c04e82e704e2070c16b92df0ec21e5c16f8693213a0f5c039852f04f101ce85485d10bd616b41418799007a000c96d9089261e3cf434594b480c3027411483a302fe07fc02bc70501121afc3608802809f4cac02b8277216603a200fc0390f920f3ca0c81ed003e062c027932b00ae08fcac280e8809f032c068401f8f920f3c0f4818b009e08ec11c85b7003a007c13e82ce809f35b40c592df0f920f3c0f4800300720364039823f003e0b3c7f08061009d01ce6b6818b25be1f241e781ed000600e42fc82010ef2026c027c4210e1a06aa020c23b04e230845184039809e1f24020936503da024c01c8003090e3a1c128404f8082024c01c87c926ca07ac1e5899f09e626a4a944041812600e41a4956d133e375c01c800301ae4d5a01cc7c9008208741e780390692000c0c581910942013a020c7c9008200e41a4812f03124d1c11d818a80ab069c0d1404f84ee0a6411c4041812655b4001811502262444082824a8073000c3e48e1701261a2c04a810c806f053c993403588761a84979403183ba3fd426c91c4804b07441a54017957a22e2007c00b2726003c3608352801f002c00786a30e5618540c682cb004a52c41638b052726005c1a9400f806e003c00587750006037c043400f801e002c351822d0eb61d3c00a8125061e00c49c982f301fa399c210400f8006041c35181f50016003c9dd8b05024a0c2c01a400f83f21a8c0078041052a55aa00dc0850035003e0c680d5001d00de3e0956a806b1b2400bd393007a1c340cd81b7039a23847ff400b8006005c0058422802f002c35187530bce1b2400b88d105924d34113801f0006179c351822d141609cc4ff8420802f000c505830b1cf5) (q (ReplayFast.packedGroup 6 0xf40448b4f19ee2d9a064c037007a03241698b4e81931afc3608083071a011a037c6bf0d82005201fc03f006f01b401b403f807a1cac3a9803f28821d3c3cc8ca100dd00fe0a1803e802b016c00a40c591622772061c03d012e1b1c13f916510d62eaa023c037175d00ae24f802a806b1b7c02380b90a5e07ccaff8553006900fe553828d02f9005600a83e4801f003c01f4029801e00a201bc00f006d0066007801880cb003c0324057802a015a060c00f02c902fe00781a880c7003c03140bd801e1fc2025c00f009502ee00a8748812b003c04a40b9802a20ea05bc015106902d600a880a815b005439340ab801e29b2052c00f1475028e0078a688133003c5334093801e29ea047c00f150102360078a8c8113003c52b4087801e2a0a042c00f151502060078a7c80fb003c529407b801e293a035c00f14b901660078a3c8057003c5424023801e2a22010c00f150d0056010800f817e0ba400a83530006004400a8023001e0e2c4ee400f8046000c7728011002a27741748001048600ac00793c680470ba400a839d074a1cac02c834b00063b9417980b703163f8415d401585e6008c001936d000600540c584551469008e106806b004600bc5ef8561179901ae3e2800326da0874394818b1dca042a011c21d000651fc02e80231e9a159c017403980d6058401c402b80560e2a03cc67100e701b40064071802246da037c26d001901b602d868680c3179c036404f875a013a02dc00105d10116338800c807f42bc767805d00c61244528402b86fe00ac3b840398286007401c803e808302940228bf280770e540c3403982723eca01bca6d006e050c0178ad1026200e201bc7c9006e4f8201cc03900f2000c77840398072054a018d46328e60e72013cfbb04c2400a000c00100b900560ed8262800300c400a80110002112422986450de651cc001804104c5005600a8001089202340008645004e00ec2298457005900ee01886450002114c008818b007627f41068262807700c432289fa806300540008449011900ae121872b071500a60878111137100960ee8031238d000600080158006282c00a800326da0bcc22b80c9083d00560018e610052191c00a8003004a08841798457083e01645708e7a802b00ac01487570ec6000c00a835306960e7402c89d90c8e43247728103054658b422b8a212732107a015c03d005302fc00180110052097c131402980460c040018557024200a420f85e508ae1124781829680530484001801500524db4064402980220e94b0b81e713b900960018173004a003c001870d0052023c3508353069e14c49b68a2c80530094001870d0ed2050400785e30c7e0b441a740258046051200fc64f1241006654f8a570aba2a72006cad9003e2f645f38211001a1edc5658bce801b007c5ec8ad917ce14840a78bed00321f24012802f00522fbc0158ba7072e00ec2ab8575179e2f840bb843327e222ec45b889b1152003201dc72b005e2b6400f8bd90ee61afc5e7873b0286236425b8a9b17c100ae5f68025005e007c5ec8ad917ce1484108814f026200ac3fd833b02d500ae5f68025005e0e1c015877b003220fc04482b9039e2e62015cbed004a00bc56c803b17cd00a65f68025005e2f9c00f8bd915b2148419d829e804b00643e48be7003e2f6456c814f00522fbc0128ba7018a0c84015402580322b645f3802917de009438f805b064e2e64903879a80b72b6400f8bd9029e00ae5678bce80534e5400c40258032086c05a4019804a00640158bb6804b2edc00f8bd915b22f9c290801127ce006401e802517dd00665f3802f219e2edc00f8bd915b21484008801927cd007e00f8ad8804b15945e7401f80c2016c04a840503062f9c53a8025026a2fb410880290022269c1a38079000600f47938bef179e31742b286b3003e1e0436886d30276181c055406180b629d40128bed17ce08440088ee1117a1fb41a380792a5a560202dc0bf005100965f38011179e00943e087c917de2edc1c78ab0804b2f3c2978be700521a9c190803d17de1594038802511762edc3fd88cf01b62e62026c52f263100a60178be7179e149c0a18131002200a419f8bed0a5e3ffa014c02f17ce2f3c40d8bb700c200dc0178be7179e050c098801117da0ad401482eb298d00de1a48012804b00940498bce804b38840128c9c80570e3c01e8bee804b388401e82d280330b4c5db400d80fa1e0401b4009801a00240e1886a80130034026965b0012070c0a081b900321b740158099010a17fc012402b83f204fa00cc009001a070c0a0804d003202f46d08226803306e40d7801900de062a00cc009003200341de81b9035e000c0158043826e325414e40198372000c0068009009a00f440987051b4204fcb06834b02aa006411e828f02961082015d379084100360268da1009a596c00481c3001a0d340728072801b0024026965b001a058c0e18072801b070c02681c102a90026004802b001a14c2015c0090a62070c0e281af2b6e0024015870d01020134b2d81c30282071402d844b08260fc406080ad00f60174021819c80b706e40e1802b038a116c3868081009a0044001812b00ba107c02d847b027d00ae0e181c5035e56dc0f04009838607140d781b9009a596c04380a3001204dc06a802b145a0d2a043c52f010d00360068686810f) (ReplayFast.packedGroup 5 0x6640198023013e0534601402b807a00a435f86c100d22e2400c86bf0d8201a43b585570b3222ec3fd80db0bba2df2011c34901e60792002c021006200f40148019003e1afc360801d010601a405a864b0aae1ac439c8023071a018c00280178b3222ec3fd80a6800b1ce4358803d0032155c00e864b0d821afc05a80690106007c018802100460e3476780630272050c3b58575002e0014400802b009a30ea015c575187a006424f9048800b01a40418bf7028600e43868004804700a409c804b04a6008c5a98b4317f22ddc1c083370f7a1dfc67d88e502f201dc55f402384a604e42cc88bb116e22f444a88770fda13ac0118b4d16aa01044e2808b29b50086018801f0d7e1b0400e808300d202d43258557003200f43588035004201f4025806b04a6008e19b8900804300a409c838d0046021403180c10126023c3dd85991cbe033c45d88b7010221e444a887707ea13a4239849d084a220c6be802b004100d6018803d0032007c35f86c1003a020c05a876b0aae00dc04c8387006900de35f86c1003a020c05a80331b66062a01ac029009601ac2cc88bb0ff6036c2ee807a80671d443b586bf04320ddc9dd82bd069207a463e4031814a007c35f86c1003a020c03480b50aae00f407d803115862b1455d82150b321eeca5540318d7e1b0400e8083001a1afc360801d00d22b1c00c956715ad007e018838d007a007c10486bf0d8200740418069016a155c031803500662bda01ac01f0a2e00f40a186bf0d82007404180690ed600642938bf7000900ce57a805915be1eeca604031803e145c01e81430d7e1b0400e808300d21dac12980058f3e09a40c5834b0616001200fc01d0a2e233c35f86c100d230040c5401d8ed61d44139801d0f820f2a00ec03d05a61b043a887c1027a02dc36f84f30ece1dac00c86bf007a090c10c826b0c5609d42218065005e2e040b780a304122e445d88bb3018e05440bb80b1009e22ac2204019807e1f0400c803709e614b401f801904ae1f0401e813d0dbe09cc99081430c7a00740988ad080331b0435f80b500b600fc3e080bf0aae1dd41bf803700d2020c0e4800d170a192c01e873904123d345e687bb006a00641e0801f0552022442788470b9e031cae187ef104203e4019828a80330dfc2ab9459109e21ec0438019011a52f42128030810f51644238821109e1fbc42688ad04aa23a201ac6bf0d82020c0068bcd017e155c01b8069170a02d402d803d010e1c8c61387eb0e5a2a3c21283f5006a092205fc0370d7e1b040348083039200345c280b5007a032406582091e9a2f3405f87bb2956237a065c0c9006e1afc3608083001a))) (q (ReplayFast.packedGroup 4 0x17c01284630a9200a40118378805300f45d589dc804b1a846de401b837606c40e38011007a0024029801b013a4ea436585e7013635344dd80238122062a010c00300a62384103401b807a1b1c38584a304d600840e380c300464b6400d8371030a13ca011c021038e09ac25180c3007a06cc04b881306f21e64251827d00860a3c0c5402180da00f43638813000200842f3805101421b2c09f816d0526199a010c00108c9007617a801c803f19c4007401da3fe02cc00cc001001e01b4022805c802f000c00b82df1416062c173830b00270d2c009834e802f1ccc0298a0a801f000c7b94005807a0044002814301a10016002800f002b233c009400f8006003a002c003000a003e3868a0a800b019c0378003000a0064360803d002a1d4c39580ad002200b4012844b0842101c05c80af001e3c7200ac0150006039c0c54015800a000c02d87c10eea015c50540058d7e1b0400a80050ece1dac00c803d028605f41368bc2800b001401e802e800b1afc360801d010602d404a8021006200f4014801f0aae005c00e86bf0d82020c0068021003a007c0188005070e00ac00c81390d7e1b0404180b50ed60aac01a8037172e008c6d98033174900de19381d8806b031c1d6803d00520074325876b0fee1ff441087ed051623a407b826b045e) (q (ReplayFast.packedGroup 3 0x31417882c0800b55ac00296588003003c009800b001e55041b1934d25b2000402d8019032e070c0e3803b00ea00342968006801f002c000805b00060ba4004830b003200f40e38f2302120fec26a801117a6003c39e82468033050c005c15b002e002c17440178006004406e801d004d000600880030002282a00ac67b003d0006000800f00ba005403c90a8802b006400b900305de01c408d87830017002c3ca400d80da054a004c143007a1b1c029801500da00f43638009001a04b405e804715a202a40554009807a1b1c38284a300a6008400480bb0a220124028850680130004004801b002236946a685f70d42) (ReplayFast.packedGroup 2 0x4402d80730002005402e4001a1520ba400880050012000400182e705be0b02002c00704b2096c00240078002000c00382e704c201fa003c0010235001600080030469000600080070bce00140008061000f000410b80168003000c00082e9000e002406282ef00aa08ca003c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38627 : (runProg 6 (evenMask 217) (s38627,get4 s38627 0) p38627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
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
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h76 h82 h86 h88 h90 h100 h102 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,(R Z7091 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R Z4650 u106 106),(R Z7566 u88 88),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R Z5503 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2645 u116 116),Z6404,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3690,(R Z7184 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨Z1075,Z4851,Z7754,Z1075⟩,⟨(R Z2024 u104 104),(R Z5850 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2884,Z6611,Z2884,Z2884⟩⟩,⟨⟨(R Z401 u104 104),Z3874,(R (R (R Z7275 u82 82) u104 104) u116 116),(R Z401 u104 104)⟩,⟨Z1356,(R (R Z5032 u76 76) u112 112),Z1356,Z1356⟩,⟨Z2217,Z6080,Z2217,Z2217⟩,⟨Z3097,(R (R Z6750 u82 82) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z643,(R (R Z4254 u22 22) u86 86),Z7482,Z643⟩,⟨(R u26 Z1501 26),(R (R Z5316 u22 22) u86 86),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),Z6896,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3536,Z7114,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4696 u112 112),Z7623,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5694 u112 112),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u113 Z2733 113),(R Z6468 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3725,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z237 65)⟩,⟨(R u20 Z1187 20),(R Z4886 u106 106),Z7804,(R u20 Z1187 20)⟩,⟨Z2089,Z5955,Z2089,Z2089⟩,⟨(R u113 Z2946 113),(R Z6648 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3988 u22 22) u86 86),(R Z7304 u116 116),(R u65 Z446 65)⟩,⟨Z1394,(R (R Z5052 u76 76) u112 112),Z1394,Z1394⟩,⟨Z2249,(R Z6116 u88 88),Z2249,Z2249⟩,⟨(R u63 Z3138 63),Z6774,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z690,(R (R (R Z4299 u22 22) u86 86) u112 112),(R Z7506 u88 88),Z690⟩,⟨(R Z1549 u90 90),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2510 49),Z6242,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R Z6949 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z7144,(R u1 Z43 1)⟩,⟨Z969,(R (R Z4744 u76 76) u106 106),(R Z7668 u104 104),Z969⟩,⟨Z1911,(R Z5748 u112 112),Z1911,Z1911⟩,⟨Z2790,Z6540,Z2790,Z2790⟩⟩,⟨⟨(R u102 Z291 102),Z3763,(R Z7226 u82 82),(R u102 Z291 102)⟩,⟨Z1277,(R (R Z4914 u76 76) u106 106),Z7839,Z1277⟩,⟨Z2137,Z6000,Z2137,Z2137⟩,⟨Z3002,Z6683,Z3002,Z3002⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4052 u76 76),(R Z7346 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1411 20),Z5091,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2319,(R Z6159 u116 116),Z2319,Z2319⟩,⟨Z3196,Z6806,Z3196,Z3196⟩⟩,⟨⟨Z712,Z4368,(R (R Z7524 u88 88) u104 104),Z712⟩,⟨Z1630,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1630,Z1630⟩,⟨(R u113 Z2535 113),Z6292,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z7042 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z7165,(R u65 Z115 65)⟩,⟨(R u20 Z986 20),Z4767,Z7718,(R u20 Z986 20)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5833 u112 112),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2849 127),(R Z6576 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R Z7247 u82 82),(R u79 Z346 79)⟩,⟨(R u26 Z1298 26),(R (R Z4959 u76 76) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2153,(R Z6034 u82 82),Z2153,Z2153⟩,⟨(R u127 Z3051 127),Z6712,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z578,(R Z4120 u76 76),(R Z7398 u88 88),Z578⟩,⟨Z1471,Z5169,Z1471,Z1471⟩,⟨Z2355,(R Z6188 u82 82),Z2355,Z2355⟩,⟨Z3217,(R Z6865 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z734 15),(R Z4500 u112 112),(R (R Z7548 u88 88) u104 104),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5409 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6371 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3345,Z7063,Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3456,Z7097,(R u1 Z7 1)⟩,⟨(R u15 Z761 15),(R (R Z4657 u106 106) u112 112),(R Z7581 u104 104),(R u15 Z761 15)⟩,⟨(R u100 Z1798 100),(R Z5604 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u20 Z2665 20),Z6420,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3697,(R (R Z7188 u82 82) u88 88),(R u1 Z200 1)⟩,⟨Z1142,(R Z4855 u112 112),Z7759,Z1142⟩,⟨Z2029,(R Z5857 u112 112),Z2029,Z2029⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6619 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3879,(R Z7279 u82 82),(R (R Z405 u88 88) u104 104)⟩,⟨Z1366,(R (R Z5037 u76 76) u106 106),Z1366,Z1366⟩,⟨Z2229,Z6088,Z2229,Z2229⟩,⟨Z3109,(R Z6754 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4266 u22 22) u86 86),(R Z7491 u88 88),(R u79 Z648 79)⟩,⟨(R u26 Z1507 26),(R (R (R Z5323 u22 22) u86 86) u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3243 63),(R Z6905 u82 82),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R Z7121 u104 104),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4712 u112 112),(R Z7630 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,(R Z5728 u112 112),Z1886,Z1886⟩,⟨(R u113 Z2744 113),Z6488,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3733,(R (R (R Z7212 u82 82) u88 88) u116 116),Z247⟩,⟨Z1191,(R Z4894 u112 112),Z7814,Z1191⟩,⟨Z2105,(R Z5964 u82 82),Z2105,Z2105⟩,⟨(R u113 Z2955 113),Z6659,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4002,(R Z7310 u88 88),(R u65 Z452 65)⟩,⟨(R u26 Z1398 26),(R (R Z5073 u22 22) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2258,Z6128,Z2258,Z2258⟩,⟨(R u127 Z3153 127),(R Z6786 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,(R (R Z4304 u22 22) u86 86),(R Z7510 u88 88),Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5361 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2520 49),Z6252,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3263 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R Z7152 u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z974 20),(R Z4748 u76 76),(R Z7679 u116 116),(R u20 Z974 20)⟩,⟨(R u102 Z1956 102),(R Z5818 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2801 u86 86),Z6551,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R Z7233 u82 82),(R u15 Z309 15)⟩,⟨(R Z1285 u90 90),(R (R (R Z4939 u22 22) u76 76) u86 86),Z7845,(R Z1285 u90 90)⟩,⟨Z2141,Z6012,Z2141,Z2141⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6691 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4070 u76 76),Z7357,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1427,Z5135,Z1427,Z1427⟩,⟨Z2338,Z6167,Z2338,Z2338⟩,⟨Z3200,Z6818,Z3200,Z3200⟩⟩,⟨⟨Z717,(R Z4444 u106 106),(R (R Z7528 u88 88) u116 116),Z717⟩,⟨(R Z1653 u88 88),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2539 113),Z6331,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3297 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R Z7170 u116 116),(R u65 Z126 65)⟩,⟨(R u20 Z990 20),(R (R Z4788 u22 22) u86 86),Z7726,(R u20 Z990 20)⟩,⟨Z1978,(R Z5838 u106 106),Z1978,Z1978⟩,⟨Z2859,Z6587,Z2859,Z2859⟩⟩,⟨⟨Z357,Z3847,(R Z7253 u82 82),Z357⟩,⟨(R u26 Z1302 26),(R (R Z4987 u76 76) u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2159,(R Z6047 u88 88),Z2159,Z2159⟩,⟨(R u127 Z3062 127),Z6726,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z587,Z4140,(R Z7403 u88 88),Z587⟩,⟨Z1481,(R Z5175 u106 106),Z1481,Z1481⟩,⟨Z2364,(R Z6195 u82 82),Z2364,Z2364⟩,⟨Z3221,Z6873,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z742 79),Z4542,(R Z7552 u88 88),(R u79 Z742 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5413 u22 22) u86 86) u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6376 u88 88) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3380,(R Z7068 u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R Z7104 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4668 u106 106),Z7592,(R u15 Z765 15)⟩,⟨Z1817,Z5640,Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6436,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3706,(R (R Z7199 u82 82) u116 116),(R u1 Z211 1)⟩,⟨Z1168,Z4878,(R Z7766 u116 116),Z1168⟩,⟨Z2050,(R Z5864 u112 112),Z2050,Z2050⟩,⟨(R u49 Z2920 49),Z6625,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3883,(R (R Z7284 u82 82) u116 116),(R u1 Z415 1)⟩,⟨Z1375,(R (R Z5041 u76 76) u106 106),Z1375,Z1375⟩,⟨Z2238,Z6099,Z2238,Z2238⟩,⟨(R Z3118 u116 116),(R (R Z6761 u82 82) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4284 u22 22) u86 86),(R (R Z7498 u88 88) u116 116),(R u79 Z659 79)⟩,⟨Z1516,(R (R Z5341 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2466,(R (R Z6223 u82 82) u116 116),Z2466,Z2466⟩,⟨(R u127 Z3250 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z7128,Z35⟩,⟨(R u20 Z922 20),(R Z4720 u112 112),Z7646,(R u20 Z922 20)⟩,⟨(R Z1896 u38 38),(R Z5733 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),Z6512,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3745,(R Z7216 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨(R u20 Z1201 20),(R Z4899 u112 112),(R (R Z7824 u104 104) u116 116),(R u20 Z1201 20)⟩,⟨Z2122,(R Z5976 u88 88),Z2122,Z2122⟩,⟨Z2965,Z6667,Z2965,Z2965⟩⟩,⟨⟨(R u26 Z471 26),(R Z4024 u106 106),(R Z7315 u88 88),(R u26 Z471 26)⟩,⟨(R u20 Z1402 20),(R (R Z5080 u22 22) u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6139,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R Z6796 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z703,(R (R Z4312 u22 22) u86 86),(R (R Z7515 u88 88) u104 104),Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5367 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6268 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R Z6985 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R Z7156 u104 104),(R u65 Z70 65)⟩,⟨(R u20 Z978 20),Z4756,(R Z7685 u116 116),(R u20 Z978 20)⟩,⟨(R u102 Z1960 102),(R Z5822 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2820 63),(R Z6559 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3810,(R Z7237 u82 82),(R u79 Z328 79)⟩,⟨(R u26 Z1290 26),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2145,(R Z6019 u116 116),Z2145,Z2145⟩,⟨(R u63 Z3019 63),Z6699,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4094 u76 76) u106 106),(R (R Z7380 u104 104) u116 116),(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5143,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2344,(R Z6174 u82 82),Z2344,Z2344⟩,⟨Z3209,(R Z6836 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z721,Z4458,(R (R Z7536 u88 88) u116 116),Z721⟩,⟨(R Z1657 u88 88),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2543 49),(R Z6354 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R (R Z7050 u82 82) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R Z7175 u82 82),(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),(R (R Z4794 u22 22) u86 86),Z7737,(R Z1048 u22 22)⟩,⟨Z1989,(R Z5842 u106 106),Z1989,Z1989⟩,⟨Z2871,Z6595,Z2871,Z2871⟩⟩,⟨⟨Z372,Z3859,(R (R Z7258 u82 82) u104 104),Z372⟩,⟨(R u26 Z1306 26),(R (R Z5005 u76 76) u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2192,Z6060,Z2192,Z2192⟩,⟨Z3086,(R Z6734 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z591,(R Z4164 u106 106),(R Z7407 u88 88),Z591⟩,⟨Z1491,Z5180,Z1491,Z1491⟩,⟨(R Z2373 u38 38),(R Z6202 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3225,Z6880,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z746 79),Z4628,(R (R Z7558 u88 88) u116 116),(R u79 Z746 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5417 u22 22) u86 86),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2598 49),(R Z6388 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R Z7083 u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7110,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R Z4680 u112 112),(R (R Z7615 u104 104) u116 116),(R u79 Z786 79)⟩,⟨(R u100 Z1859 100),(R Z5656 u106 106),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2719 49),Z6448,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3718,(R (R Z7204 u82 82) u88 88),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),Z4882,Z7786,(R Z1177 u88 88)⟩,⟨(R Z2055 u36 36),Z5883,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2932 49),(R Z6636 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3950,(R Z7289 u82 82),(R u65 Z434 65)⟩,⟨Z1389,(R (R Z5047 u76 76) u112 112),Z1389,Z1389⟩,⟨Z2243,Z6106,Z2243,Z2243⟩,⟨(R Z3123 u116 116),Z6766,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z679,(R (R Z4292 u22 22) u86 86),(R Z7502 u88 88),Z679⟩,⟨Z1536,(R (R Z5349 u22 22) u86 86),Z1536,Z1536⟩,⟨Z2476,(R Z6230 u82 82),Z2476,Z2476⟩,⟨(R u127 Z3254 127),(R Z6932 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,Z7133,(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z4733 u76 76),Z7651,(R Z964 u84 84)⟩,⟨(R u102 Z1901 102),(R Z5737 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6532,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3759,(R Z7222 u82 82),(R u102 Z282 102)⟩,⟨(R u26 Z1236 26),(R (R (R Z4905 u22 22) u76 76) u86 86),(R (R Z7831 u104 104) u116 116),(R u26 Z1236 26)⟩,⟨(R Z2131 u106 106),Z5991,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u26 Z2981 26),Z6675,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4036 u112 112),Z7321,(R u26 Z475 26)⟩,⟨(R u26 Z1407 26),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2302,Z6151,Z2302,Z2302⟩,⟨Z3177,(R Z6802 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z708,Z4348,(R Z7520 u88 88),Z708⟩,⟨Z1617,(R (R Z5371 u22 22) u86 86),Z1617,Z1617⟩,⟨(R u113 Z2531 113),(R Z6283 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z7037 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R Z7160 u116 116),(R u1 Z101 1)⟩,⟨(R u20 Z982 20),Z4762,(R Z7714 u104 104),(R u20 Z982 20)⟩,⟨(R u102 Z1970 102),(R Z5828 u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2840 127),Z6567,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3817,(R Z7243 u82 82),(R u79 Z340 79)⟩,⟨(R u26 Z1294 26),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2149,Z6025,Z2149,Z2149⟩,⟨(R u63 Z3037 63),(R Z6706 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4104 u76 76),Z7391,(R u79 Z556 79)⟩,⟨Z1464,(R Z5165 u106 106),Z1464,Z1464⟩,⟨Z2349,(R (R Z6180 u82 82) u88 88),Z2349,Z2349⟩,⟨Z3213,Z6847,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z727 15),Z4484,(R (R Z7543 u88 88) u116 116),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5405 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6363 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,Z7057,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3684,(R Z7180 u82 82),(R u20 Z158 20)⟩,⟨(R Z1070 u86 86),(R (R Z4798 u22 22) u86 86),Z7747,(R Z1070 u86 86)⟩,⟨Z2015,(R Z5846 u106 106),Z2015,Z2015⟩,⟨Z2877,Z6600,Z2877,Z2877⟩⟩,⟨⟨Z378,Z3864,(R Z7267 u82 82),Z378⟩,⟨(R u26 Z1311 26),(R Z5010 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2210,Z6071,Z2210,Z2210⟩,⟨Z3093,Z6743,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z630 15),Z4180,Z7429,(R u15 Z630 15)⟩,⟨Z1496,(R Z5189 u112 112),Z1496,Z1496⟩,⟨Z2384,(R (R Z6207 u82 82) u104 104),Z2384,Z2384⟩,⟨Z3229,(R Z6887 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z751 79),Z4638,(R Z7562 u88 88),(R u79 Z751 79)⟩,⟨Z1783,(R Z5484 u112 112),Z1783,Z1783⟩,⟨(R u113 Z2633 113),(R Z6395 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3433,(R Z7087 u88 88),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R (R Z7092 u88 88) u116 116),(R u1 Z4 1)⟩,⟨Z758,(R Z4652 u106 106),Z7567,Z758⟩,⟨(R Z1789 u36 36),(R Z5594 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u20 Z2656 20),Z6408,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z194,Z3691,(R (R Z7185 u82 82) u116 116),Z194⟩,⟨Z1129,(R Z4852 u106 106),Z7755,Z1129⟩,⟨(R Z2025 u104 104),(R Z5851 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6612,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3875,(R (R Z7276 u82 82) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1362,(R Z5034 u76 76),Z1362,Z1362⟩,⟨Z2219,Z6083,Z2219,Z2219⟩,⟨Z3100,(R Z6751 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4256 u22 22) u86 86),Z7485,(R u79 Z645 79)⟩,⟨Z1503,(R (R Z5319 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6214 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6901 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,(R Z7115 u116 116),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4700,(R Z7624 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5704 u112 112),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u113 Z2738 113),Z6472,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3726,(R (R Z7209 u82 82) u88 88),(R u65 Z238 65)⟩,⟨(R u20 Z1188 20),(R Z4888 u106 106),Z7807,(R u20 Z1188 20)⟩,⟨Z2095,Z5956,Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R Z6652 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3992,(R Z7307 u88 88),(R u65 Z447 65)⟩,⟨(R u26 Z1395 26),(R (R Z5053 u76 76) u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2252,Z6120,Z2252,Z2252⟩,⟨(R u63 Z3140 63),Z6775,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,(R (R (R Z4300 u22 22) u86 86) u112 112),(R Z7507 u88 88),Z691⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5358 u22 22) u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),Z6244,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,Z7146,(R u1 Z44 1)⟩,⟨(R u20 Z971 20),(R Z4745 u76 76),(R (R Z7670 u104 104) u116 116),(R u20 Z971 20)⟩,⟨Z1917,(R Z5749 u112 112),Z1917,Z1917⟩,⟨(R u102 Z2791 102),(R Z6544 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3764,(R Z7227 u82 82),(R Z294 u86 86)⟩,⟨Z1280,(R (R Z4917 u76 76) u112 112),(R Z7841 u116 116),Z1280⟩,⟨Z2138,(R Z6004 u104 104),Z2138,Z2138⟩,⟨(R Z3012 u106 106),Z6684,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7350 u116 116),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u20 Z1412 20),(R Z5098 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2326,(R Z6160 u116 116),Z2326,Z2326⟩,⟨Z3197,(R Z6811 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z714,Z4424,(R Z7525 u88 88),Z714⟩,⟨Z1631,(R (R Z5394 u22 22) u86 86),Z1631,Z1631⟩,⟨(R u113 Z2536 113),(R Z6296 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R Z7043 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z7166,(R u65 Z116 65)⟩,⟨(R u20 Z987 20),(R (R Z4784 u22 22) u86 86),Z7722,(R u20 Z987 20)⟩,⟨(R u102 Z1975 102),(R Z5834 u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2850 127),Z6580,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z3831,(R (R Z7250 u82 82) u104 104),Z349⟩,⟨(R u26 Z1299 26),(R Z4980 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2154,(R Z6035 u82 82),Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z6713,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,(R (R Z4126 u22 22) u86 86),(R Z7399 u88 88),Z579⟩,⟨Z1478,(R Z5172 u106 106),Z1478,Z1478⟩,⟨Z2358,(R Z6190 u82 82),Z2358,Z2358⟩,⟨Z3218,(R (R Z6866 u104 104) u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z735 15),Z4502,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5410 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6372 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,Z7064,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,Z7098,(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R (R Z4658 u106 106) u112 112),Z7583,(R u15 Z762 15)⟩,⟨(R u100 Z1799 100),Z5606,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2668 u36 36),(R Z6424 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3699,(R Z7191 u82 82),(R u1 Z201 1)⟩,⟨Z1153,Z4856,Z7762,Z1153⟩,⟨Z2038,(R Z5858 u112 112),Z2038,Z2038⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6620 u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z406,Z3880,(R (R Z7280 u82 82) u116 116),Z406⟩,⟨Z1369,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1369,Z1369⟩,⟨Z2230,(R Z6091 u116 116),Z2230,Z2230⟩,⟨Z3110,(R (R Z6757 u82 82) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4270 u22 22) u86 86),(R (R Z7494 u88 88) u104 104),(R u79 Z656 79)⟩,⟨Z1510,(R (R Z5324 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6219 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6906 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,Z7123,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4714 u112 112),(R Z7631 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),Z5729,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2745 113),Z6492,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3735,(R (R Z7213 u82 82) u88 88),(R Z269 u38 38)⟩,⟨Z1192,Z4895,(R Z7818 u104 104),Z1192⟩,⟨Z2107,Z5968,Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,Z4004,(R Z7311 u88 88),Z455⟩,⟨(R u20 Z1399 20),(R (R Z5075 u22 22) u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2261,Z6131,Z2261,Z2261⟩,⟨(R u127 Z3154 127),(R Z6793 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z696,(R (R Z4306 u22 22) u86 86),(R Z7511 u88 88),Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5362 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z6958 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z7153 u104 104),(R u65 Z65 65)⟩,⟨(R u20 Z975 20),(R Z4750 u76 76),Z7681,(R u20 Z975 20)⟩,⟨(R u102 Z1957 102),(R (R Z5819 u106 106) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2806,Z6552,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z315 15),Z3774,(R Z7234 u82 82),(R u15 Z315 15)⟩,⟨(R Z1286 u90 90),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z7846 u116 116),(R Z1286 u90 90)⟩,⟨Z2142,Z6015,Z2142,Z2142⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6692 u116 116),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z512,(R Z4072 u76 76),(R Z7359 u116 116),Z512⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5137,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2339,Z6168,Z2339,Z2339⟩,⟨Z3201,(R Z6822 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z718,Z4448,(R Z7530 u88 88),Z718⟩,⟨(R Z1654 u88 88),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2540 113),Z6335,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R Z7047 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R Z7171 u116 116),(R u65 Z127 65)⟩,⟨Z1023,(R (R Z4791 u22 22) u86 86),Z7729,Z1023⟩,⟨Z1980,(R (R Z5839 u106 106) u112 112),Z1980,Z1980⟩,⟨Z2860,Z6588,Z2860,Z2860⟩⟩,⟨⟨Z365,Z3848,(R (R Z7254 u82 82) u116 116),Z365⟩,⟨(R u26 Z1303 26),(R Z4989 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2162,(R Z6048 u88 88),Z2162,Z2162⟩,⟨(R u127 Z3063 127),Z6727,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z588,Z4144,(R (R Z7404 u88 88) u104 104),Z588⟩,⟨Z1482,(R Z5176 u106 106),Z1482,Z1482⟩,⟨Z2367,(R Z6196 u82 82),Z2367,Z2367⟩,⟨Z3222,Z6874,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z743 79),Z4550,(R Z7553 u88 88),(R u79 Z743 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5414 u22 22) u86 86) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2594,(R Z6379 u88 88),Z2594,Z2594⟩,⟨Z3392,Z7070,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z7106,(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4672 u106 106),Z7596,(R u15 Z766 15)⟩,⟨(R u100 Z1846 100),(R Z5643 u112 112),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2712 49),(R Z6438 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3708,(R Z7200 u82 82),(R u1 Z212 1)⟩,⟨Z1171,(R Z4879 u112 112),(R Z7767 u116 116),Z1171⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5865 u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),Z6627,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3885,(R Z7285 u82 82),(R u1 Z421 1)⟩,⟨Z1376,(R (R Z5043 u76 76) u112 112),Z1376,Z1376⟩,⟨Z2240,Z6100,Z2240,Z2240⟩,⟨(R Z3119 u116 116),(R Z6762 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z7499 u88 88),(R u79 Z660 79)⟩,⟨(R u26 Z1519 26),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2468,(R (R Z6224 u82 82) u116 116),Z2468,Z2468⟩,⟨(R u127 Z3251 127),(R Z6916 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R Z7130 u104 104),(R u1 Z36 1)⟩,⟨Z943,Z4724,Z7647,Z943⟩,⟨Z1897,(R (R Z5734 u106 106) u112 112),Z1897,Z1897⟩,⟨(R (R Z2776 u22 22) u38 38),Z6516,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3746,(R Z7217 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1202,(R Z4900 u112 112),(R Z7825 u104 104),Z1202⟩,⟨Z2125,Z5980,Z2125,Z2125⟩,⟨Z2977,Z6668,Z2977,Z2977⟩⟩,⟨⟨Z472,Z4028,(R (R Z7317 u88 88) u116 116),Z472⟩,⟨Z1404,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1404,Z1404⟩,⟨Z2295,Z6140,Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,Z4320,(R Z7517 u88 88),Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5368 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6272,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R Z7017 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3620,(R Z7157 u104 104),(R Z87 u82 82)⟩,⟨(R u20 Z979 20),Z4757,(R Z7690 u104 104),(R u20 Z979 20)⟩,⟨(R u102 Z1967 102),Z5823,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2826 63),(R Z6560 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3811,(R Z7238 u82 82),(R u79 Z331 79)⟩,⟨(R u26 Z1291 26),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2146,(R Z6020 u116 116),Z2146,Z2146⟩,⟨(R u63 Z3023 63),Z6700,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4096 u76 76) u106 106),(R Z7385 u116 116),(R u79 Z550 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5144 u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2345,(R Z6176 u82 82),Z2345,Z2345⟩,⟨Z3210,Z6838,Z3210,Z3210⟩⟩,⟨⟨Z722,Z4460,(R Z7538 u88 88),Z722⟩,⟨Z1659,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R Z6356 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,(R Z7052 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3668,(R Z7176 u82 82),Z141⟩,⟨Z1063,(R (R (R Z4795 u22 22) u86 86) u112 112),Z7740,Z1063⟩,⟨Z2001,(R (R Z5843 u106 106) u112 112),Z2001,Z2001⟩,⟨Z2872,Z6596,Z2872,Z2872⟩⟩,⟨⟨Z373,Z3860,(R Z7260 u82 82),Z373⟩,⟨(R u26 Z1307 26),(R Z5006 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2203,Z6063,Z2203,Z2203⟩,⟨Z3087,Z6735,Z3087,Z3087⟩⟩,⟨⟨Z618,Z4168,(R (R Z7408 u88 88) u116 116),Z618⟩,⟨Z1493,(R Z5183 u112 112),Z1493,Z1493⟩,⟨(R Z2374 u38 38),(R Z6203 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3226,(R Z6881 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z747 79),Z4632,(R Z7559 u88 88),(R u79 Z747 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5456,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2606 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3415,(R Z7084 u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R Z7111 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z4684,(R Z7616 u104 104),(R u79 Z787 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5659 u112 112),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u113 Z2727 113),Z6452,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R (R Z7205 u82 82) u88 88),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R Z4883 u106 106),Z7793,(R Z1179 u88 88)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5886 u82 82),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2935,(R Z6640 u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z437 65),(R Z3976 u76 76),(R (R Z7290 u82 82) u116 116),(R u65 Z437 65)⟩,⟨Z1390,(R Z5048 u76 76),Z1390,Z1390⟩,⟨Z2245,Z6108,Z2245,Z2245⟩,⟨Z3124,Z6767,Z3124,Z3124⟩⟩,⟨⟨Z680,(R (R Z4294 u22 22) u86 86),(R Z7503 u88 88),Z680⟩,⟨Z1542,(R (R Z5350 u22 22) u86 86),Z1542,Z1542⟩,⟨Z2477,(R Z6231 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3255 127),(R Z6946 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R Z7134 u116 116),(R u1 Z40 1)⟩,⟨(R Z965 u84 84),(R (R (R Z4735 u22 22) u76 76) u86 86),Z7662,(R Z965 u84 84)⟩,⟨(R u102 Z1905 102),(R Z5739 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2781,Z6535,Z2781,Z2781⟩⟩,⟨⟨Z284,Z3760,(R Z7223 u82 82),Z284⟩,⟨(R u26 Z1242 26),(R Z4906 u76 76),Z7833,(R u26 Z1242 26)⟩,⟨(R Z2133 u106 106),Z5995,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u26 Z2984 26),Z6676,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u26 Z478 26),Z4038,(R Z7329 u116 116),(R u26 Z478 26)⟩,⟨(R u26 (R u20 Z1408 20) 26),(R (R Z5085 u22 22) u86 86),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨Z2312,Z6152,Z2312,Z2312⟩,⟨Z3184,(R (R Z6803 u88 88) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z709,Z4352,(R Z7521 u88 88),Z709⟩,⟨Z1627,(R (R Z5372 u22 22) u86 86),Z1627,Z1627⟩,⟨(R u113 Z2532 113),(R Z6284 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,Z7162,(R u1 Z103 1)⟩,⟨(R u20 Z983 20),Z4763,(R (R Z7715 u104 104) u116 116),(R u20 Z983 20)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5829,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6568,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R Z7244 u82 82),(R u79 Z341 79)⟩,⟨(R u26 Z1295 26),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2150,Z6027,Z2150,Z2150⟩,⟨(R u127 Z3045 127),(R Z6707 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4108 u76 76) u112 112),(R Z7392 u116 116),(R u79 Z557 79)⟩,⟨Z1465,Z5166,Z1465,Z1465⟩,⟨Z2351,(R Z6182 u82 82),Z2351,Z2351⟩,⟨Z3214,Z6855,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z730 15),(R Z4488 u106 106),(R Z7545 u88 88),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5406 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6364 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,Z7058,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3686,(R (R Z7181 u82 82) u104 104),(R Z163 u36 36)⟩,⟨(R Z1071 u86 86),Z4802,(R Z7748 u104 104),(R Z1071 u86 86)⟩,⟨Z2016,(R (R Z5847 u106 106) u112 112),Z2016,Z2016⟩,⟨Z2878,(R Z6604 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z380,Z3866,(R (R Z7269 u82 82) u116 116),Z380⟩,⟨(R u26 Z1314 26),(R (R Z5029 u76 76) u106 106),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2211,Z6072,Z2211,Z2211⟩,⟨Z3094,(R Z6745 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z632 15),Z4184,(R Z7431 u116 116),(R u15 Z632 15)⟩,⟨Z1497,Z5191,Z1497,Z1497⟩,⟨(R u102 Z2394 102),(R (R Z6208 u82 82) u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3232 63),Z6889,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4640,(R Z7563 u88 88),(R u79 Z753 79)⟩,⟨Z1785,(R (R Z5490 u106 106) u112 112),Z1785,Z1785⟩,⟨(R u113 Z2634 113),(R Z6398 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,(R (R Z7088 u88 88) u104 104),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R Z7094 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4653 u106 106),Z7573,(R u15 Z759 15)⟩,⟨(R u100 Z1796 100),Z5600,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2658,Z6412,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z195 1),Z3694,(R Z7186 u82 82),(R u1 Z195 1)⟩,⟨Z1130,Z4853,(R Z7756 u116 116),Z1130⟩,⟨(R Z2027 u104 104),(R Z5853 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6615,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3876,(R (R Z7277 u82 82) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1363,(R Z5035 u76 76),Z1363,Z1363⟩,⟨Z2223,Z6084,Z2223,Z2223⟩,⟨Z3101,(R Z6752 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4262 u22 22) u86 86),(R Z7489 u88 88),(R u79 Z646 79)⟩,⟨Z1504,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6215 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,Z7116,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4708,Z7626,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5706,Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z6476,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3727,(R (R Z7210 u82 82) u88 88),(R u65 Z239 65)⟩,⟨(R u20 Z1189 20),(R Z4890 u112 112),Z7808,(R u20 Z1189 20)⟩,⟨Z2096,Z5960,Z2096,Z2096⟩,⟨(R u113 Z2952 113),Z6655,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3998,(R Z7308 u88 88),(R u65 Z449 65)⟩,⟨(R u26 (R u20 Z1396 20) 26),(R Z5054 u76 76),(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2254,Z6123,Z2254,Z2254⟩,⟨(R u127 Z3151 127),(R Z6776 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,(R (R Z4302 u22 22) u86 86),(R Z7508 u88 88),Z693⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R (R Z5359 u22 22) u86 86) u112 112),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2515 49),Z6246,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z6954 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z7147,(R u1 Z45 1)⟩,⟨(R u20 Z972 20),(R Z4746 u76 76),(R Z7671 u104 104),(R u20 Z972 20)⟩,⟨Z1923,Z5751,Z1923,Z1923⟩,⟨(R u102 Z2793 102),Z6547,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z300,Z3765,(R Z7228 u82 82),Z300⟩,⟨(R Z1282 u90 90),(R Z4918 u76 76),(R Z7843 u116 116),(R Z1282 u90 90)⟩,⟨Z2139,Z6008,Z2139,Z2139⟩,⟨(R Z3013 u90 90),Z6687,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z4060 u22 22) u76 76) u86 86),Z7352,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1413,Z5127,Z1413,Z1413⟩,⟨Z2327,Z6163,Z2327,Z2327⟩,⟨Z3198,(R Z6815 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z715,Z4440,(R Z7526 u88 88),Z715⟩,⟨Z1644,(R (R Z5395 u22 22) u86 86),Z1644,Z1644⟩,⟨(R u113 Z2537 113),Z6304,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R Z7044 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R Z7167 u116 116),(R u65 Z117 65)⟩,⟨(R u20 Z988 20),(R (R Z4786 u22 22) u86 86),Z7723,(R u20 Z988 20)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5835,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2852 127),Z6583,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z3832,(R Z7251 u82 82),Z353⟩,⟨(R u26 Z1300 26),(R (R Z4984 u76 76) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2155,(R Z6036 u82 82),Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R Z6714 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z580,(R (R Z4128 u22 22) u86 86),(R Z7400 u88 88),Z580⟩,⟨Z1479,(R Z5173 u106 106),Z1479,Z1479⟩,⟨Z2360,(R Z6192 u82 82),Z2360,Z2360⟩,⟨Z3219,(R Z6867 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z737 15),Z4504,(R (R Z7550 u88 88) u104 104),(R u15 Z737 15)⟩,⟨Z1712,(R (R Z5411 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,(R Z7065 u116 116),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R Z7100 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R (R Z4660 u106 106) u112 112),Z7584,(R u15 Z763 15)⟩,⟨(R u100 Z1800 100),(R (R Z5634 u106 106) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2700,Z6428,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3701,(R (R Z7195 u82 82) u104 104),(R u1 Z206 1)⟩,⟨Z1154,(R Z4876 u106 106),(R Z7763 u116 116),Z1154⟩,⟨Z2039,(R Z5859 u112 112),Z2039,Z2039⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6623,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R Z7282 u82 82),(R u1 Z411 1)⟩,⟨Z1370,(R (R Z5039 u76 76) u106 106),Z1370,Z1370⟩,⟨Z2236,(R Z6092 u116 116),Z2236,Z2236⟩,⟨Z3113,(R Z6759 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4272 u22 22) u86 86),(R Z7496 u88 88),(R u79 Z657 79)⟩,⟨(R u26 Z1512 26),(R (R Z5325 u22 22) u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R Z7125 u116 116),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4716 u112 112),(R Z7640 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),Z5731,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2750,Z6496,Z2750,Z2750⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3739,(R (R Z7214 u82 82) u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R u20 Z1199 20),Z4897,(R Z7822 u104 104),(R u20 Z1199 20)⟩,⟨Z2108,(R Z5974 u88 88),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6663 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,Z4018,(R Z7312 u88 88),Z459⟩,⟨Z1400,(R (R Z5076 u22 22) u86 86),Z1400,Z1400⟩,⟨(R Z2263 u36 36),Z6132,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3162 127),(R Z6794 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z697,(R (R Z4308 u22 22) u86 86),(R Z7513 u88 88),Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5365 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6260,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z6977,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R Z7154 u104 104),(R u65 Z66 65)⟩,⟨(R u20 Z976 20),(R (R Z4752 u22 22) u86 86),(R Z7682 u116 116),(R u20 Z976 20)⟩,⟨(R u102 Z1958 102),(R Z5820 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2814 63),Z6555,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3794,(R (R Z7235 u82 82) u116 116),(R u15 Z318 15)⟩,⟨Z1287,(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z7847 u116 116),Z1287⟩,⟨Z2143,Z6016,Z2143,Z2143⟩,⟨(R (R Z3017 u90 90) u106 106),Z6695,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4076 u76 76),Z7361,(R u15 Z518 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5140,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2342,(R Z6170 u82 82),Z2342,Z2342⟩,⟨Z3203,(R Z6826 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z719,Z4452,(R Z7533 u88 88),Z719⟩,⟨Z1655,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),Z1655,Z1655⟩,⟨Z2541,(R Z6340 u116 116),Z2541,Z2541⟩,⟨(R Z3316 u112 112),(R Z7048 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,(R Z7173 u82 82),(R u65 Z128 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z4792 u22 22) u86 86) u106 106),(R Z7730 u116 116),(R Z1045 u22 22)⟩,⟨Z1983,(R Z5840 u106 106),Z1983,Z1983⟩,⟨Z2865,(R Z6591 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z366,Z3854,(R Z7255 u82 82),Z366⟩,⟨(R u26 Z1304 26),(R (R Z4995 u76 76) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨Z3071,(R Z6728 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z589,Z4146,(R Z7405 u88 88),Z589⟩,⟨Z1483,(R Z5177 u106 106),Z1483,Z1483⟩,⟨(R Z2369 u38 38),(R Z6199 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3223,(R Z6875 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z744 79),(R Z4621 u106 106),(R Z7556 u88 88),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),(R (R Z5415 u22 22) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2595 49),(R Z6380 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,Z7071,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7107,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4676,Z7604,(R u15 Z767 15)⟩,⟨(R u100 Z1848 100),Z5646,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2713 49),(R Z6440 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3710,(R (R Z7202 u82 82) u88 88),(R u1 Z213 1)⟩,⟨Z1174,Z4880,Z7775,Z1174⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5869 u112 112),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),Z6628,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3886,(R Z7286 u82 82),(R u1 Z424 1)⟩,⟨Z1381,(R Z5044 u76 76),Z1381,Z1381⟩,⟨Z2241,(R Z6102 u82 82),Z2241,Z2241⟩,⟨(R Z3121 u116 116),(R Z6763 u82 82),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z669,(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7500 u88 88),Z669⟩,⟨Z1529,(R (R Z5346 u22 22) u86 86),Z1529,Z1529⟩,⟨Z2469,(R Z6226 u82 82),Z2469,Z2469⟩,⟨(R u127 Z3252 127),(R Z6918 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z7131,(R u1 Z37 1)⟩,⟨Z960,Z4728,Z7648,Z960⟩,⟨(R u102 Z1899 102),(R Z5735 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6524 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z275,Z3756,(R Z7218 u82 82),Z275⟩,⟨(R Z1206 u22 22),Z4901,(R Z7826 u104 104),(R Z1206 u22 22)⟩,⟨Z2128,Z5984,Z2128,Z2128⟩,⟨(R u26 Z2978 26),Z6671,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 Z473 26),Z4032,(R Z7318 u88 88),(R u26 Z473 26)⟩,⟨(R u26 (R u20 Z1405 20) 26),(R (R Z5082 u22 22) u86 86),(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨Z2300,(R Z6144 u104 104),Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R Z6800 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z705,Z4340,(R Z7518 u88 88),Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6276,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z7018 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z7158,Z88⟩,⟨(R u20 Z980 20),Z4760,Z7692,(R u20 Z980 20)⟩,⟨(R u102 Z1968 102),(R Z5824 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2834 127),Z6563,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,(R Z7240 u82 82),(R u79 Z334 79)⟩,⟨(R u26 Z1292 26),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2147,Z6023,Z2147,Z2147⟩,⟨(R u63 Z3024 63),(R Z6703 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4098 u76 76),Z7387,(R u79 Z551 79)⟩,⟨Z1447,Z5145,Z1447,Z1447⟩,⟨Z2347,(R (R Z6178 u82 82) u88 88),Z2347,Z2347⟩,⟨Z3211,Z6842,Z3211,Z3211⟩⟩,⟨⟨Z723,Z4466,(R (R Z7539 u88 88) u104 104),Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5403 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6359 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z7053,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z146,Z3670,(R Z7177 u82 82),Z146⟩,⟨Z1064,(R (R Z4796 u22 22) u86 86),(R Z7741 u104 104),Z1064⟩,⟨Z2002,(R Z5844 u106 106),Z2002,Z2002⟩,⟨Z2873,Z6597,Z2873,Z2873⟩⟩,⟨⟨Z375,Z3861,(R (R Z7262 u82 82) u116 116),Z375⟩,⟨(R u26 Z1308 26),(R (R Z5008 u76 76) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2204,Z6067,Z2204,Z2204⟩,⟨Z3091,Z6736,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z621 15),Z4172,(R Z7410 u88 88),(R u15 Z621 15)⟩,⟨Z1494,Z5186,Z1494,Z1494⟩,⟨(R u102 Z2382 102),(R Z6204 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3227,(R Z6882 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z748 79),(R Z4634 u112 112),(R Z7560 u88 88),(R u79 Z748 79)⟩,⟨Z1765,(R Z5457 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,(R Z7085 u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,Z7112,(R u65 Z24 65)⟩,⟨(R u79 Z792 79),Z4692,(R Z7617 u104 104),(R u79 Z792 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5660,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2731 113),Z6456,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R (R Z7206 u82 82) u88 88),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),(R Z4884 u106 106),(R Z7797 u104 104),(R Z1180 u88 88)⟩,⟨Z2083,Z5922,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R (R Z6643 u104 104) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3980,(R (R Z7291 u82 82) u116 116),(R u65 Z440 65)⟩,⟨Z1392,(R Z5050 u76 76),Z1392,Z1392⟩,⟨Z2246,Z6111,Z2246,Z2246⟩,⟨(R u63 Z3127 63),Z6768,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,(R (R Z4296 u22 22) u86 86),(R Z7504 u88 88),Z688⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5351 u22 22) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2478,(R Z6232 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3256 127),(R Z6947 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7136,(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z4740 u76 76),(R Z7664 u116 116),(R Z966 u84 84)⟩,⟨(R u102 Z1906 102),(R Z5743 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2782 102),Z6536,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3761,(R (R Z7224 u82 82) u116 116),(R u102 Z286 102)⟩,⟨Z1273,(R Z4910 u76 76),Z7836,Z1273⟩,⟨(R Z2134 u106 106),Z5996,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2986,(R Z6679 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z481,Z4040,Z7331,Z481⟩,⟨(R u26 (R u20 Z1409 20) 26),(R (R Z5086 u22 22) u86 86),(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2313,Z6155,Z2313,Z2313⟩,⟨Z3194,(R Z6804 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z710,(R Z4356 u112 112),(R Z7522 u88 88),Z710⟩,⟨Z1628,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1628,Z1628⟩,⟨(R u113 Z2533 113),Z6288,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R Z7040 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7163,(R u1 Z104 1)⟩,⟨(R u20 Z984 20),(R Z4764 u112 112),(R Z7716 u104 104),(R u20 Z984 20)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5831,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2846 127),Z6571,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3826,(R (R Z7245 u82 82) u116 116),(R u79 Z343 79)⟩,⟨(R u26 Z1296 26),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2151,Z6028,Z2151,Z2151⟩,⟨(R u127 Z3049 127),(R Z6708 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4110 u76 76),(R Z7395 u116 116),(R Z562 u76 76)⟩,⟨Z1469,Z5167,Z1469,Z1469⟩,⟨Z2352,(R Z6184 u82 82),Z2352,Z2352⟩,⟨Z3215,Z6862,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z731 15),Z4492,(R (R Z7546 u88 88) u104 104),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5407 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6367 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z7060,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3688,(R Z7182 u82 82),(R u100 Z174 100)⟩,⟨(R Z1072 u86 86),Z4827,(R (R Z7751 u104 104) u116 116),(R Z1072 u86 86)⟩,⟨Z2019,(R (R Z5848 u106 106) u112 112),Z2019,Z2019⟩,⟨Z2880,Z6607,Z2880,Z2880⟩⟩,⟨⟨Z390,Z3868,(R (R Z7273 u82 82) u104 104),Z390⟩,⟨Z1341,(R Z5030 u76 76),Z1341,Z1341⟩,⟨Z2212,(R Z6076 u104 104),Z2212,Z2212⟩,⟨Z3095,Z6747,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z633 15),Z4186,(R Z7472 u104 104),(R u15 Z633 15)⟩,⟨Z1499,(R (R Z5314 u22 22) u86 86),Z1499,Z1499⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6210 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3233 63),Z6891,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4648,(R (R Z7564 u88 88) u116 116),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),(R Z5491 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6399 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3436,(R Z7089 u88 88),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,Z7096,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z4656 u106 106),Z7577,(R u15 Z760 15)⟩,⟨(R u100 Z1797 100),(R Z5601 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u20 Z2662 20),Z6416,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u1 Z199 1),Z3696,(R Z7187 u82 82),(R u1 Z199 1)⟩,⟨Z1141,Z4854,Z7758,Z1141⟩,⟨(R Z2028 u104 104),Z5855,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6616,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3878,(R Z7278 u82 82),(R (R Z404 u88 88) u104 104)⟩,⟨Z1364,(R (R Z5036 u76 76) u106 106),Z1364,Z1364⟩,⟨Z2224,Z6087,Z2224,Z2224⟩,⟨Z3107,(R Z6753 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4264 u22 22) u86 86),(R Z7490 u88 88),(R u79 Z647 79)⟩,⟨(R u26 Z1506 26),(R (R Z5321 u22 22) u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6216 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6904 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,Z7117,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4710 u112 112),Z7629,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R Z5725 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2743 113),(R Z6484 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3729,(R (R Z7211 u82 82) u88 88),Z244⟩,⟨Z1190,Z4891,Z7811,Z1190⟩,⟨Z2104,(R Z5962 u82 82),Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z6656,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4000,(R Z7309 u88 88),(R u65 Z450 65)⟩,⟨(R u26 Z1397 26),(R Z5055 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2255,Z6124,Z2255,Z2255⟩,⟨(R u127 Z3152 127),(R Z6779 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,(R (R Z4303 u22 22) u86 86),(R (R Z7509 u88 88) u116 116),Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5360 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6248,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3262 127),(R Z6955 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,Z7151,(R u65 Z62 65)⟩,⟨(R u20 Z973 20),(R (R Z4747 u76 76) u112 112),Z7677,(R u20 Z973 20)⟩,⟨(R u102 Z1955 102),(R Z5817 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2796 102),Z6548,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R (R Z7231 u82 82) u104 104),(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),(R (R (R Z4937 u22 22) u76 76) u86 86),Z7844,(R Z1283 u90 90)⟩,⟨Z2140,Z6011,Z2140,Z2140⟩,⟨(R (R Z3014 u90 90) u106 106),Z6688,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4064 u76 76),Z7356,(R (R Z510 u90 90) u106 106)⟩,⟨(R u20 Z1414 20),(R Z5134 u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2329,Z6164,Z2329,Z2329⟩,⟨Z3199,Z6817,Z3199,Z3199⟩⟩,⟨⟨Z716,(R Z4442 u106 106),(R Z7527 u88 88),Z716⟩,⟨Z1645,(R (R Z5396 u22 22) u86 86),Z1645,Z1645⟩,⟨(R u113 Z2538 113),Z6311,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R Z7045 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7169,(R u65 Z118 65)⟩,⟨(R u20 Z989 20),(R (R Z4787 u22 22) u86 86),(R Z7724 u116 116),(R u20 Z989 20)⟩,⟨Z1977,Z5836,Z1977,Z1977⟩,⟨Z2855,Z6584,Z2855,Z2855⟩⟩,⟨⟨Z356,Z3841,(R Z7252 u82 82),Z356⟩,⟨(R u26 Z1301 26),(R Z4985 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2156,Z6040,Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R Z6717 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z586,Z4132,(R Z7401 u88 88),Z586⟩,⟨Z1480,(R (R Z5174 u106 106) u112 112),Z1480,Z1480⟩,⟨Z2361,(R Z6194 u82 82),Z2361,Z2361⟩,⟨Z3220,Z6870,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z741 15),Z4512,(R (R Z7551 u88 88) u104 104),(R u15 Z741 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5412 u22 22) u86 86) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2575 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,Z7067,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,Z7102,(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R Z4664 u106 106),Z7587,(R u15 Z764 15)⟩,⟨Z1808,(R Z5639 u112 112),Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z6432,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3703,(R Z7197 u82 82),(R u1 Z207 1)⟩,⟨Z1167,Z4877,Z7765,Z1167⟩,⟨Z2040,(R Z5863 u112 112),Z2040,Z2040⟩,⟨Z2912,Z6624,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R Z7283 u82 82),(R u1 Z414 1)⟩,⟨Z1371,(R (R Z5040 u76 76) u106 106),Z1371,Z1371⟩,⟨Z2237,Z6095,Z2237,Z2237⟩,⟨Z3116,(R Z6760 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4282 u22 22) u86 86),(R Z7497 u88 88),(R u79 Z658 79)⟩,⟨(R u26 Z1513 26),(R (R Z5326 u22 22) u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2465,(R (R Z6222 u82 82) u116 116),Z2465,Z2465⟩,⟨(R u127 Z3249 127),(R Z6912 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,Z7127,(R u65 Z34 65)⟩,⟨Z917,(R Z4718 u112 112),Z7642,Z917⟩,⟨(R Z1894 u38 38),(R Z5732 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2753,Z6500,Z2753,Z2753⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3741,(R Z7215 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R u20 Z1200 20),(R Z4898 u112 112),(R Z7823 u104 104),(R u20 Z1200 20)⟩,⟨Z2121,(R Z5975 u88 88),Z2121,Z2121⟩,⟨Z2961,(R Z6664 u116 116),Z2961,Z2961⟩⟩,⟨⟨Z463,Z4020,(R (R Z7313 u88 88) u104 104),Z463⟩,⟨Z1401,(R (R Z5077 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u100 Z2276 100),Z6136,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3163 127),(R Z6795 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,(R (R Z4310 u22 22) u86 86),(R Z7514 u88 88),Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6264,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6979 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R (R Z7155 u104 104) u116 116),(R u65 Z68 65)⟩,⟨(R u20 Z977 20),Z4755,Z7684,(R u20 Z977 20)⟩,⟨(R u102 Z1959 102),(R Z5821 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2815 63),Z6556,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3799,(R Z7236 u82 82),(R u15 Z320 15)⟩,⟨(R u26 Z1289 26),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z7850 u116 116),(R u26 Z1289 26)⟩,⟨Z2144,(R Z6018 u116 116),Z2144,Z2144⟩,⟨Z3018,Z6696,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),(R Z4092 u76 76),(R Z7374 u116 116),(R u15 Z519 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5141 u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2343,(R Z6172 u82 82),Z2343,Z2343⟩,⟨Z3208,Z6828,Z3208,Z3208⟩⟩,⟨⟨Z720,(R Z4456 u112 112),(R Z7534 u88 88),Z720⟩,⟨(R Z1656 u88 88),(R (R (R Z5400 u22 22) u86 86) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2542 49),(R Z6352 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z7049 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R (R Z7174 u82 82) u88 88),(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),(R (R Z4793 u22 22) u86 86),(R Z7731 u116 116),(R Z1046 u22 22)⟩,⟨Z1984,(R Z5841 u106 106),Z1984,Z1984⟩,⟨Z2866,(R Z6592 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z369,Z3858,(R Z7256 u82 82),Z369⟩,⟨(R u26 Z1305 26),(R Z5004 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2191,Z6056,Z2191,Z2191⟩,⟨Z3085,(R Z6731 u82 82),Z3085,Z3085⟩⟩,⟨⟨Z590,Z4160,(R Z7406 u88 88),Z590⟩,⟨Z1490,(R Z5179 u112 112),Z1490,Z1490⟩,⟨(R Z2370 u38 38),(R Z6200 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3224,(R Z6878 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z745 79),(R Z4624 u106 106),(R Z7557 u88 88),(R u79 Z745 79)⟩,⟨(R Z1737 u38 38),(R (R Z5416 u22 22) u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2597 49),(R Z6383 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z7082 u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,Z7108,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R Z4678 u112 112),Z7607,(R u15 Z768 15)⟩,⟨(R u100 Z1853 100),Z5655,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2717 49),Z6444,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R (R Z7203 u82 82) u88 88),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),Z4881,(R Z7781 u104 104),(R Z1176 u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5870 u112 112),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2929 49),(R Z6632 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z3910 u22 22) u86 86),(R (R Z7287 u82 82) u116 116),(R u1 Z426 1)⟩,⟨Z1388,(R Z5045 u76 76),Z1388,Z1388⟩,⟨Z2242,(R Z6104 u82 82),Z2242,Z2242⟩,⟨(R Z3122 u116 116),(R Z6765 u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z671,(R (R Z4290 u22 22) u86 86),(R Z7501 u88 88),Z671⟩,⟨Z1530,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1530,Z1530⟩,⟨Z2475,(R Z6228 u82 82),Z2475,Z2475⟩,⟨(R u127 Z3253 127),(R Z6929 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,Z7132,(R u1 Z38 1)⟩,⟨Z961,Z4732,(R Z7649 u116 116),Z961⟩,⟨(R u102 Z1900 102),(R Z5736 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6527,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3758,(R (R Z7220 u82 82) u104 104),(R u102 Z277 102)⟩,⟨Z1235,Z4902,(R Z7829 u104 104),Z1235⟩,⟨(R Z2130 u106 106),Z5988,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2979,Z6672,Z2979,Z2979⟩⟩,⟨⟨Z474,(R Z4034 u112 112),(R Z7319 u88 88),Z474⟩,⟨(R u26 Z1406 26),(R (R Z5083 u22 22) u86 86),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2301,Z6148,Z2301,Z2301⟩,⟨Z3175,(R Z6801 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z706,(R Z4344 u106 106),(R (R Z7519 u88 88) u116 116),Z706⟩,⟨Z1606,(R (R Z5370 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6280,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z7027,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7159,(R u1 Z92 1)⟩,⟨(R u20 Z981 20),(R Z4761 u106 106),Z7696,(R u20 Z981 20)⟩,⟨(R u102 Z1969 102),Z5825,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2837 127),Z6564,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3816,(R (R Z7241 u82 82) u104 104),(R u79 Z335 79)⟩,⟨(R u26 Z1293 26),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2148,Z6024,Z2148,Z2148⟩,⟨(R u63 Z3025 63),(R Z6704 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4100 u76 76),(R Z7389 u116 116),(R u79 Z555 79)⟩,⟨Z1452,Z5147,Z1452,Z1452⟩,⟨Z2348,(R (R Z6179 u82 82) u88 88),Z2348,Z2348⟩,⟨Z3212,Z6844,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z726 15),Z4468,(R Z7541 u88 88),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6360 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,(R Z7054 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z152,Z3680,(R Z7178 u82 82),Z152⟩,⟨Z1065,(R (R Z4797 u22 22) u86 86),Z7744,Z1065⟩,⟨Z2003,(R Z5845 u106 106),Z2003,Z2003⟩,⟨Z2875,Z6599,Z2875,Z2875⟩⟩,⟨⟨Z377,Z3863,(R Z7264 u82 82),Z377⟩,⟨(R u26 Z1310 26),(R Z5009 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨Z3092,Z6737,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z622 15),(R Z4176 u112 112),Z7412,(R u15 Z622 15)⟩,⟨Z1495,(R Z5187 u112 112),Z1495,Z1495⟩,⟨(R u102 Z2383 102),(R (R Z6205 u82 82) u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3228,(R Z6884 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z750 79),(R Z4636 u112 112),(R (R Z7561 u88 88) u116 116),(R u79 Z750 79)⟩,⟨Z1782,(R Z5460 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2632 113),(R (R Z6392 u88 88) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,(R Z7086 u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,Z7113,(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4694 u112 112),Z7618,(R (R Z810 u76 76) u112 112)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5662,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2732 113),Z6460,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R (R Z7207 u82 82) u88 88),(R u65 Z232 65)⟩,⟨Z1181,(R (R Z4885 u106 106) u112 112),(R Z7802 u104 104),Z1181⟩,⟨Z2084,(R Z5942 u116 116),Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3986 u22 22) u86 86),(R Z7293 u88 88),(R u65 Z441 65)⟩,⟨Z1393,(R (R Z5051 u76 76) u112 112),Z1393,Z1393⟩,⟨Z2248,(R Z6114 u88 88),Z2248,Z2248⟩,⟨(R u63 Z3128 63),Z6769,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,(R (R (R Z4298 u22 22) u86 86) u112 112),(R (R Z7505 u88 88) u104 104),Z689⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5352 u22 22) u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2479,(R Z6240 u88 88),Z2479,Z2479⟩,⟨(R u127 Z3257 127),(R Z6948 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,Z7139,(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z4743 u76 76),(R Z7667 u104 104),(R Z967 u84 84)⟩,⟨(R u102 Z1907 102),(R Z5747 u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2787 102),Z6539,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3762,(R Z7225 u82 82),(R u102 Z288 102)⟩,⟨Z1274,(R Z4913 u76 76),(R Z7837 u116 116),Z1274⟩,⟨Z2135,Z5999,Z2135,Z2135⟩,⟨Z2992,(R Z6680 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4048,(R Z7340 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1410 26),(R (R Z5087 u22 22) u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2318,Z6156,Z2318,Z2318⟩,⟨Z3195,(R Z6805 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z711,Z4360,(R Z7523 u88 88),Z711⟩,⟨Z1629,(R (R Z5392 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z6290,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R Z7041 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z113,Z3641,(R Z7164 u116 116),Z113⟩,⟨(R u20 Z985 20),Z4765,(R Z7717 u104 104),(R u20 Z985 20)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5832 u112 112),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2847 127),Z6572,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,(R Z7246 u82 82),(R u79 Z344 79)⟩,⟨(R u26 Z1297 26),(R Z4955 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2152,Z6031,Z2152,Z2152⟩,⟨(R u127 Z3050 127),Z6711,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z569,(R Z4112 u76 76),(R Z7396 u116 116),Z569⟩,⟨Z1470,(R Z5168 u112 112),Z1470,Z1470⟩,⟨Z2354,(R Z6186 u82 82),Z2354,Z2354⟩,⟨Z3216,(R Z6864 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z732 15),Z4496,(R (R Z7547 u88 88) u104 104),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6368 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,Z7062,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3689,(R Z7183 u82 82),(R u100 Z180 100)⟩,⟨(R Z1074 u86 86),Z4838,(R Z7753 u104 104),(R Z1074 u86 86)⟩,⟨Z2022,(R (R Z5849 u106 106) u112 112),Z2022,Z2022⟩,⟨Z2883,Z6608,Z2883,Z2883⟩⟩,⟨⟨(R Z400 u88 88),Z3873,(R (R Z7274 u82 82) u104 104),(R Z400 u88 88)⟩,⟨Z1355,(R Z5031 u76 76),Z1355,Z1355⟩,⟨Z2214,Z6079,Z2214,Z2214⟩,⟨Z3096,(R Z6748 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z634 15),Z4188,Z7479,(R u15 Z634 15)⟩,⟨Z1500,(R (R Z5315 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2401,(R Z6211 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R Z6894 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4649 u106 106),(R (R Z7565 u88 88) u116 116),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R Z5499 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6400 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7090 u88 88),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38627 ok38627)
