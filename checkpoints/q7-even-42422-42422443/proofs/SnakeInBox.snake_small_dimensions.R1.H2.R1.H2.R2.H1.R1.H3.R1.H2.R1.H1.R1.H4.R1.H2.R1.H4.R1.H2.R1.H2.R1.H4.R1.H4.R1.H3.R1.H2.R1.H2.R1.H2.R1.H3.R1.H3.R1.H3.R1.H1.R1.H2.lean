import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s16685 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150341751067296202780) (lf 155653) (lf 155653)) (node (lf 12282388627) (lf 118761350226002) (lf 12282388627) (lf 12282388627)) (lf 16443580645) (lf 3440975)) (node (node (lf 1946296333) (lf 9298113871936450363438) (lf 1946296333) (lf 1946296333)) (node (lf 1581247) (lf 14496661516) (lf 1581247) (lf 1581247)) (lf 16577896691) (lf 136352529055760)) (node (node (lf 10537361547) (lf 105012487553032) (lf 10537361547) (lf 10537361547)) (node (lf 102158438020456222141603906) (lf 12348522552) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 9445854496202495295672) (lf 954870335869190202)) (node (node (lf 88859811084653856798556166) (lf 127556167467044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990912328639266970) (lf 9003002010946742485066) (lf 990912328639266970) (lf 990912328639266970)) (lf 17249050817) (lf 119852807864336))) (node (node (node (lf 1597587) (lf 963856087936253980) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651925158) (lf 81372987424776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076870068535266164902) (lf 3277149)) (node (node (lf 1224996691971768328) (lf 9298276005921082507318) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 680003) (lf 1098959680723976212) (lf 680003) (lf 680003)) (lf 16712114419) (lf 138551552344088)) (node (node (lf 86322065875085) (lf 990866691188293640) (lf 86322065875085) (lf 86322065875085)) (node (lf 64327135158293) (lf 15570108476) (lf 64327135158293) (lf 64327135158293)) (lf 68727732019293) (lf 138551552344142)) (node (node (lf 31338833158153) (lf 13154115652) (lf 31338833158153) (lf 31338833158153)) (lf 139103053766869) (lf 3293461) (lf 85769423388696))) (node (node (node (lf 1105927) (lf 9150449844055423057960) (lf 1105927) (lf 1105927)) (node (lf 12953526455) (lf 108860778528776) (lf 12953526455) (lf 12953526455)) (lf 16040960235) (lf 3473785)) (node (node (lf 10182728842672787832836) (lf 1116998268757852224) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7047012421) (lf 14093533220) (lf 7047012421) (lf 7047012421)) (lf 16712130791) (lf 783718705078321192)) (node (node (lf 778255) (lf 990868890211549196) (lf 778255) (lf 778255)) (node (lf 119311307415701) (lf 134154512400466) (lf 119311307415701) (lf 119311307415701)) (lf 1153060609606910172) (lf 138551552344176)) (node (node (lf 3959775243) (lf 101161445589048) (lf 3959775243) (lf 3959775243)) (lf 2105561) (lf 3326245) (lf 963870381587218456))) (node (node (node (lf 2751668233) (lf 9298275998224501112872) (lf 2751668233) (lf 2751668233)) (node (lf 1126004372998013082) (lf 8117513223126915891208) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1957999) (lf 107212852920336)) (node (node (lf 14429642887) (lf 1135024762163740750) (lf 14429642887) (lf 14429642887)) (node (lf 1663117) (lf 14496874534) (lf 1663117) (lf 1663117)) (lf 136905775554777) (lf 1135002774548742190)) (node (node (lf 4362346513) (lf 1062930883168428052) (lf 4362346513) (lf 4362346513)) (node (lf 1108004270019068102) (lf 7453376426261984362564) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2056439) (lf 1134999473395925008)) (node (node (lf 7315169293) (lf 118760409915460) (lf 7315169293) (lf 7315169293)) (lf 1990891) (lf 3227973) (lf 7516831768)))) (node (node (node (node (lf 1138821) (lf 7822239228152575868956) (lf 1138821) (lf 1138821)) (node (lf 16443187379) (lf 1098993770618060882) (lf 16443187379) (lf 16443187379)) (lf 1892455) (lf 3162451)) (node (node (lf 1171471) (lf 7822284278442500816950) (lf 1171471) (lf 1171471)) (node (lf 1581121) (lf 801717703512834060) (lf 1581121) (lf 1581121)) (lf 16577880275) (lf 95668450738200)) (node (node (lf 12550627467) (lf 860288693024784392) (lf 12550627467) (lf 12550627467)) (node (lf 120410953392339) (lf 115461069619256) (lf 120410953392339) (lf 120410953392339)) (lf 8255135803) (lf 1135014320964337722)) (node (node (lf 100616656707719) (lf 134153237332004) (lf 100616656707719) (lf 100616656707719)) (node (lf 68725718605909) (lf 1098999269853921372) (lf 68725718605909) (lf 68725718605909)) (lf 3187075) (lf 116555749425168))) (node (node (node (lf 4630585349) (lf 9150539909450900865052) (lf 4630585349) (lf 4630585349)) (node (lf 1515577) (lf 9127100424) (lf 1515577) (lf 1515577)) (lf 7584161833) (lf 3309923)) (node (node (lf 5570453523) (lf 9298023806540972556346) (lf 5570453523) (lf 5570453523)) (node (lf 1728707) (lf 7748524305053594992660) (lf 1728707) (lf 1728707)) (lf 139104933028053) (lf 878301993364799516)) (node (node (lf 121506572181645) (lf 666609717040283660) (lf 121506572181645) (lf 121506572181645)) (node (lf 64327135043605) (lf 115461874925636) (lf 64327135043605) (lf 64327135043605)) (lf 68726792364093) (lf 116561319690324)) (node (node (lf 10920940896786378440712) (lf 1769567) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 16980353237) (lf 3490073) (lf 864783491727163416))) (node (node (node (lf 10134560903) (lf 981877083783938088) (lf 10134560903) (lf 10134560903)) (node (lf 136901614297257) (lf 127552476479496) (lf 136901614297257) (lf 136901614297257)) (lf 16040943819) (lf 3375485)) (node (node (lf 10182981046451145187332) (lf 9298113881832055013440) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 180326886850568) (lf 15838576676) (lf 180326886850568) (lf 180326886850568)) (lf 16577880247) (lf 864783498371137576)) (node (node (lf 1319055) (lf 81370236092436) (lf 1319055) (lf 1319055)) (node (lf 134704470204565) (lf 16376332404) (lf 134704470204565) (lf 134704470204565)) (lf 1056887) (lf 105557411430416)) (node (node (lf 1053944579064422562) (lf 891813887665029176) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 942181) (lf 3359031) (lf 864793387331960856))) (node (node (node (lf 11275411590) (lf 7822257252446690033710) (lf 11275411590) (lf 11275411590)) (node (lf 68723839311931) (lf 9003001974662858768392) (lf 68723839311931) (lf 68723839311931)) (lf 16040943791) (lf 100066497314832)) (node (node (lf 31337759285257) (lf 963886876006727764) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613965) (lf 101166478721066) (lf 1613965) (lf 1613965)) (lf 141303956283609) (lf 954863187500105782)) (node (node (lf 303139) (lf 1564708) (lf 303139) (lf 303139)) (node (lf 1108003719927611542) (lf 8117513256112264724548) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023615) (lf 864791188308672528)) (node (node (lf 11142328850567594819598) (lf 909835982755938374) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1990819) (lf 3162439) (lf 1117009263874179096)))) (node (node (node (node (lf 1138823) (lf 7822257242551085383708) (lf 1138823) (lf 1138823)) (node (lf 16376070322) (lf 134154915053631) (lf 16376070322) (lf 16376070322)) (lf 16577798375) (lf 3342675)) (node (node (lf 11745222795) (lf 954863182198456374) (lf 11745222795) (lf 11745222795)) (node (lf 11806492703664705568800) (lf 101165002326036) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16309182643) (lf 13086867480)) (node (node (lf 1286173) (lf 882780300131205128) (lf 1286173) (lf 1286173)) (node (lf 8929206032956583854226) (lf 129754720993336) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16980598971) (lf 1116999922857476160)) (node (node (lf 8486322021408760414342) (lf 118758396649510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1567320846287716436) (lf 9003074078436385194076) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3350935) (lf 1135026961187029008))) (node (node (node (lf 4630683653) (lf 7084369471799921393704) (lf 4630683653) (lf 4630683653)) (node (lf 31339772715033) (lf 6567788562548890320904) (lf 31339772715033) (lf 31339772715033)) (lf 136355080093924) (lf 3457393)) (node (node (lf 14161191059) (lf 954865383100809274) (lf 14161191059) (lf 14161191059)) (node (lf 1630279) (lf 891803990382395428) (lf 1630279) (lf 1630279)) (lf 16712114389) (lf 89620667285532)) (node (node (lf 990878240020267148) (lf 765688908842614796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 134705007206611) (lf 129755526299716) (lf 134705007206611) (lf 134705007206611)) (lf 139105067245805) (lf 981902379597906006)) (node (node (lf 128105521160329) (lf 15838576735) (lf 128105521160329) (lf 128105521160329)) (lf 16980353181) (lf 3522845) (lf 819750793317302296))) (node (node (node (lf 13355835527) (lf 954855487496159272) (lf 13355835527) (lf 13355835527)) (node (lf 136902151184553) (lf 8560117987306438590472) (lf 136902151184553) (lf 136902151184553)) (lf 15772246187) (lf 3359103)) (node (node (lf 954848892909928580) (lf 1116998268758130752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12175328513094792527882) (lf 127550328635428) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 9150697582724241866934) (lf 963862690173468712)) (node (node (lf 1564827) (lf 891817739512496148) (lf 1564827) (lf 1564827)) (node (lf 1761367) (lf 129757942218856) (lf 1761367) (lf 1761367)) (lf 1007711) (lf 864776894657298448)) (node (node (lf 4093992997) (lf 107758515421244) (lf 4093992997) (lf 4093992997)) (lf 1925349) (lf 3375425) (lf 954868679756480536))) (node (node (node (lf 9597722763) (lf 864786793483468846) (lf 9597722763) (lf 9597722763)) (node (lf 4362575901) (lf 118756651335692) (lf 4362575901) (lf 4362575901)) (lf 1657386792662171752) (lf 10939383824)) (node (node (lf 10330428896601853558792) (lf 1135023662652325972) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15906611397) (lf 14496907306) (lf 15906611397) (lf 15906611397)) (lf 141303956185305) (lf 981891933365026870)) (node (node (lf 1466531) (lf 107758515421220) (lf 1466531) (lf 1466531)) (node (lf 136354006221012) (lf 8560199086184591867974) (lf 136354006221012) (lf 136354006221012)) (lf 8658067577) (lf 864793387331960848)) (node (node (lf 1071961176664260774) (lf 1044943972181205062) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7047258149) (lf 3375433) (lf 1135024762163740696)))) (node (node (node (node (lf 1204363) (lf 7822284264148849655836) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407855638) (lf 1098999263142838335) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16040911015) (lf 3473751)) (node (node (lf 10035172900632860393480) (lf 954863184077553718) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1153027620231119008) (lf 14496727060) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13724918087124272316500) (lf 119859854393368)) (node (node (lf 51131384569869) (lf 945830694914506760) (lf 51131384569869) (lf 51131384569869)) (node (lf 64327672045651) (lf 13556596796) (lf 64327672045651) (lf 64327672045651)) (lf 16846250171) (lf 119857706909774)) (node (node (lf 22542605918217) (lf 12819185706) (lf 22542605918217) (lf 22542605918217)) (lf 14832853205) (lf 3490065) (lf 837755296490422296))) (node (node (node (lf 13221568645) (lf 837761897184313384) (lf 13221568645) (lf 13221568645)) (node (lf 66524816023593) (lf 97865662087176) (lf 66524816023593) (lf 66524816023593)) (lf 136355080093864) (lf 3277173)) (node (node (lf 14161240211) (lf 954868679756595264) (lf 14161240211) (lf 14161240211)) (node (lf 126458200121538) (lf 12348489764) (lf 126458200121538) (lf 126458200121538)) (lf 8121147479) (lf 963877533110681628)) (node (node (lf 778273) (lf 882782499154460684) (lf 778273) (lf 778273)) (node (lf 121510599237829) (lf 127556637229126) (lf 121510599237829) (lf 121510599237829)) (lf 139104664527069) (lf 119859854573658)) (node (node (lf 1044936279962468488) (lf 945860937054306354) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 778327) (lf 3522847) (lf 1116988373152940056))) (node (node (node (lf 1122313) (lf 981877085260431400) (lf 1122313) (lf 1122313)) (node (lf 102816351084699) (lf 7453376393276635529224) (lf 102816351084699) (lf 102816351084699)) (lf 8389533805) (lf 95668450910254)) (node (node (lf 5838921751) (lf 981901273039798350) (lf 5838921751) (lf 5838921751)) (node (lf 1053962173196812426) (lf 127557845188644) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 13872496543863466164280) (lf 837765199141748782)) (node (node (lf 2214830097) (lf 118760074805268) (lf 2214830097) (lf 2214830097)) (node (lf 119311441748167) (lf 891813885987225656) (lf 119311441748167) (lf 119311441748167)) (lf 2105595) (lf 963862685005709328)) (node (node (lf 7315365931) (lf 129749620613180) (lf 7315365931) (lf 7315365931)) (lf 1925351) (lf 3506497) (lf 1135012667535654936))) (node (node (node (lf 11476885643) (lf 1116988373153202222) (lf 11476885643) (lf 11476885643)) (node (lf 532543) (lf 101164465455116) (lf 532543) (lf 532543)) (lf 1990771) (lf 117660831105040)) (node (node (lf 3959660571) (lf 1135043453861691504) (lf 3959660571) (lf 3959660571)) (node (lf 61028197523471) (lf 118758664798250) (lf 61028197523471) (lf 61028197523471)) (lf 9445854497302812360888) (lf 1135014320695902262)) (node (node (lf 1368103) (lf 115455096930340) (lf 1368103) (lf 1368103)) (node (lf 120410684874907) (lf 1098997069622706246) (lf 120410684874907) (lf 120410684874907)) (lf 8658034753) (lf 963875879145439248)) (node (node (lf 1466419) (lf 118760812568650) (lf 1466419) (lf 1466419)) (lf 7852564549) (lf 3244363) (lf 7822176177757792567324))))) (node (node (node (node (node (lf 155655) (lf 7822203199355556839452) (lf 155655) (lf 155655)) (node (lf 16308953267) (lf 990907373118521426) (lf 16308953267) (lf 16308953267)) (lf 15638241477) (lf 3457359)) (node (node (lf 10537246859) (lf 9150548926545760272430) (lf 10537246859) (lf 10537246859)) (node (lf 1564859) (lf 120955675049996) (lf 1564859) (lf 1564859)) (lf 16846332147) (lf 138551552344080)) (node (node (lf 12550643867) (lf 74773166325768) (lf 12550643867) (lf 12550643867)) (node (lf 102157552558725185994768402) (lf 107764488110136) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2056315) (lf 107214866874426)) (node (node (lf 100617059377319) (lf 127550328922148) (lf 100617059377319) (lf 100617059377319)) (node (lf 1126020867820241050) (lf 9003056054142271029322) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105593) (lf 136347495546896))) (node (node (node (lf 7158066364012550996100) (lf 981870486714171420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653869361651925142) (lf 7231790284410349322248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1908841) (lf 3342685)) (node (node (lf 1204243) (lf 864793388271534138) (lf 1204243) (lf 1204243)) (node (lf 1614019) (lf 7748515297854340235284) (lf 1614019) (lf 1614019)) (lf 139104664576213) (lf 756694358065217564)) (node (node (lf 121506572230805) (lf 1044909887320743944) (lf 121506572230805) (lf 121506572230805)) (node (lf 64327672045637) (lf 15838576700) (lf 64327672045637) (lf 64327672045637)) (lf 68727329366109) (lf 963886879429279828)) (node (node (lf 57728185999397) (lf 13289119814) (lf 57728185999397) (lf 57728185999397)) (lf 16980353243) (lf 3326229) (lf 1116978477548142616))) (node (node (node (lf 4764803079) (lf 9298023796645367906344) (lf 4764803079) (lf 4764803079)) (node (lf 12416639145) (lf 115457848393736) (lf 12416639145) (lf 12416639145)) (lf 16846266603) (lf 3506553)) (node (node (lf 10182981046451145187346) (lf 1135012667535769664) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4765294601) (lf 1769508) (lf 4765294601) (lf 4765294601)) (lf 16712130775) (lf 819747502097350696)) (node (node (lf 86441664369572614215221262) (lf 1044912086343999500) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 134704738771093) (lf 14765719644) (lf 134704738771093) (lf 134704738771093)) (lf 1139548161054703836) (lf 1135043458626453624)) (node (node (lf 7181131819) (lf 882810542673657912) (lf 7181131819) (lf 7181131819)) (lf 1777825) (lf 3326247) (lf 100063074762776))) (node (node (node (lf 92368171745412) (lf 7084369475098456277038) (lf 92368171745412) (lf 92368171745412)) (node (lf 9224227823600260169882) (lf 8560235080896750436360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7584211023) (lf 107213658325008)) (node (node (lf 14429905047) (lf 119854284357710) (lf 14429905047) (lf 14429905047)) (node (lf 13624713357) (lf 127554489745446) (lf 13624713357) (lf 13624713357)) (lf 136905775456473) (lf 878307492667850806)) (node (node (lf 12953329821) (lf 1098983322371915796) (lf 12953329821) (lf 12953329821)) (node (lf 972895731106496662) (lf 972886384317087812) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056431) (lf 954858784151683088)) (node (node (lf 7315365901) (lf 990899676537126980) (lf 7315365901) (lf 7315365901)) (lf 1925315) (lf 3260741) (lf 136347495546904)))) (node (node (node (node (lf 1204357) (lf 9150404801462079504412) (lf 1204357) (lf 1204357)) (node (lf 16443138197) (lf 120960775348316) (lf 16443138197) (lf 16443138197)) (lf 7047274535) (lf 3195219)) (node (node (lf 3154255887) (lf 864791191529979958) (lf 3154255887) (lf 3154255887)) (node (lf 11806208975238779568160) (lf 828739301277106188) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16577880243) (lf 107214597963800)) (node (node (lf 14698111115) (lf 828737104602660872) (lf 14698111115) (lf 14698111115)) (node (lf 8929206034056162730178) (lf 14497022008) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980599027) (lf 107215269249088)) (node (node (lf 127005875314855) (lf 12819152934) (lf 127005875314855) (lf 127005875314855)) (node (lf 51133398294557) (lf 1099005866923688040) (lf 51133398294557) (lf 51133398294557)) (lf 3219847) (lf 1135023662652096528))) (node (node (node (lf 1409392645) (lf 9298113862040845713436) (lf 1409392645) (lf 1409392645)) (node (lf 35737953558569) (lf 118756382900232) (lf 35737953558569) (lf 35737953558569)) (lf 8121032745) (lf 3285391)) (node (node (lf 10134659219) (lf 963872580610670650) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 8117459186528457113620) (lf 1613893) (lf 1613893)) (lf 16980582645) (lf 837759151358033948)) (node (node (lf 8117288054694580748428) (lf 105012755988492) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119311307530437) (lf 14497120324) (lf 119311307530437) (lf 119311307530437)) (lf 114852675792889672658419804) (lf 1117009268907638868)) (node (node (lf 101716168335497) (lf 14764728412) (lf 101716168335497) (lf 101716168335497)) (lf 14832803997) (lf 3522841) (lf 92366493253656))) (node (node (node (lf 11208302727) (lf 92366493564968) (lf 11208302727) (lf 11208302727)) (node (lf 12953526441) (lf 129751499767816) (lf 12953526441) (lf 12953526441)) (lf 16040943787) (lf 3391869)) (node (node (lf 10537312403) (lf 963875880890449984) (lf 10537312403) (lf 10537312403)) (node (lf 1663051) (lf 16375513124) (lf 1663051) (lf 1663051)) (lf 16577781975) (lf 92369916117032)) (node (node (lf 1564833) (lf 747678908379611156) (lf 1564833) (lf 1564833)) (node (lf 9003002018649834406084) (lf 127558113624156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1056879) (lf 116553869885456)) (node (node (lf 1053937981793255562) (lf 118760075100216) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 942187) (lf 3424567) (lf 102262098051096))) (node (node (node (lf 11275411588) (lf 864786791201767470) (lf 11275411588) (lf 11275411588)) (node (lf 4094124061) (lf 81373255860236) (lf 4094124061) (lf 4094124061)) (lf 16040911023) (lf 107214597963792)) (node (node (lf 31338296188937) (lf 9298122900026426048596) (lf 31338296188937) (lf 31338296188937)) (node (lf 1941725) (lf 11408998442) (lf 1941725) (lf 1941725)) (lf 136905641238745) (lf 954870335600754742)) (node (node (lf 319523) (lf 778276) (lf 319523) (lf 319523)) (node (lf 14564384981) (lf 8560280149878373056580) (lf 14564384981) (lf 14564384981)) (lf 1958079) (lf 954863182198259728)) (node (node (lf 131403384971431) (lf 945864786217418822) (lf 131403384971431) (lf 131403384971431)) (lf 8929278100447367282850) (lf 3211591) (lf 1135023662652096536)))) (node (node (node (node (lf 1204359) (lf 9150422815860589019164) (lf 1204359) (lf 1204359)) (node (lf 16376021140) (lf 134154915668084) (lf 16376021140) (lf 16376021140)) (lf 15638257863) (lf 3359063)) (node (node (lf 11745222791) (lf 981884780365332534) (lf 11745222791) (lf 11745222791)) (node (lf 140750441922744) (lf 9932603412) (lf 140750441922744) (lf 140750441922744)) (lf 9224480056519836713138) (lf 116561319460888)) (node (node (lf 33537050976269) (lf 891787499385962504) (lf 33537050976269) (lf 33537050976269)) (node (lf 8929206034056095482002) (lf 134152767569976) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315739) (lf 116559171977294)) (node (node (lf 8486322024707295297670) (lf 990883183862710310) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1567303803656110108) (lf 3375377) (lf 138546787516432))) (node (node (node (lf 4630814725) (lf 7896026211044618059816) (lf 4630814725) (lf 4630814725)) (node (lf 66524279136297) (lf 6789149491433807593480) (lf 66524279136297) (lf 66524279136297)) (lf 1117020816129425576) (lf 3482023)) (node (node (lf 12013723795) (lf 9150539925943575281722) (lf 12013723795) (lf 12013723795)) (node (lf 5839118407) (lf 11408850980) (lf 5839118407) (lf 5839118407)) (lf 16980549861) (lf 107212853329948)) (node (node (lf 990879889489035404) (lf 12818939916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 134704470319301) (lf 134153572876356) (lf 134704470319301) (lf 134704470319301)) (lf 139105067245789) (lf 117660831318102)) (node (node (lf 101166412513416) (lf 16376127604) (lf 101166412513416) (lf 101166412513416)) (lf 16980353237) (lf 3359007) (lf 864786790262095896))) (node (node (node (lf 11208417415) (lf 9150539916047970631720) (lf 11208417415) (lf 11208417415)) (node (lf 1116998273120780456) (lf 7748515291257270468616) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 9224444023324234301610) (lf 3383707)) (node (node (lf 1237015) (lf 1135012667536048192) (lf 1237015) (lf 1237015)) (node (lf 12175328519691862294538) (lf 1044942872669356068) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2039929) (lf 963877533915988008)) (node (node (lf 1237135) (lf 891794096455729172) (lf 1237135) (lf 1237135)) (node (lf 12617996332616565440534) (lf 134156257230956) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 974959) (lf 954848888546885648)) (node (node (lf 2885984269) (lf 111057050353724) (lf 2885984269) (lf 2885984269)) (lf 1990885) (lf 3408193) (lf 963875879145439256))) (node (node (node (lf 10403029131) (lf 9150449847353957941294) (lf 10403029131) (lf 10403029131)) (node (lf 8389140541) (lf 747674507984289804) (lf 8389140541) (lf 8389140541)) (lf 1657395039200723052) (lf 13086867472)) (node (node (lf 10330428900450345598984) (lf 9298276022413756923988) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15906414733) (lf 127554758180906) (lf 15906414733) (lf 15906414733)) (lf 141303956054201) (lf 100066497790006)) (node (node (lf 2751766533) (lf 108864469516324) (lf 2751766533) (lf 2751766533)) (node (lf 1794139) (lf 972892981521170502) (lf 1794139) (lf 1794139)) (lf 8658067569) (lf 1135009369000722448)) (node (node (lf 1071961176664260750) (lf 1062958370959122502) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7852630117) (lf 3424585) (lf 136347495825432)))) (node (node (node (node (lf 1335435) (lf 9150449837458353291292) (lf 1335435) (lf 1335435)) (node (lf 101717107957911) (lf 1062977062656868447) (lf 101717107957911) (lf 101717107957911)) (lf 16577781959) (lf 3391835)) (node (node (lf 1224988445433233416) (lf 9150539923744552026166) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 565315) (lf 120956211920916) (lf 565315) (lf 565315)) (lf 13724936101522781798484) (lf 10939662360)) (node (node (lf 85835946946058649289785356) (lf 118760074706952) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 51132995624981) (lf 14093533244) (lf 51132995624981) (lf 51132995624981)) (lf 16846119099) (lf 119859854393422)) (node (node (lf 57727112241189) (lf 990885382885965866) (lf 57727112241189) (lf 57727112241189)) (lf 1810651) (lf 3522833) (lf 864776894657298456))) (node (node (node (lf 10000375941) (lf 7896071247040891846696) (lf 10000375941) (lf 10000375941)) (node (lf 66524816023577) (lf 101164197019656) (lf 66524816023577) (lf 66524816023577)) (lf 136355080077480) (lf 3252619)) (node (node (lf 14161436819) (lf 963875879145553984) (lf 14161436819) (lf 14161436819)) (node (lf 117661100425350) (lf 491556) (lf 117661100425350) (lf 117661100425350)) (lf 8121147447) (lf 981891931620196380)) (node (node (lf 778267) (lf 909804096918732812) (lf 778267) (lf 778267)) (node (lf 134705007239381) (lf 129755660517446) (lf 134705007239381) (lf 134705007239381)) (lf 9445872513900345131228) (lf 1117012567442522202)) (node (node (lf 1044936279962468488) (lf 118760075051058) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 778319) (lf 3178789) (lf 864791188308672536))) (node (node (node (lf 22541666230281) (lf 9298140890235679752232) (lf 22541666230281) (lf 22541666230281)) (node (lf 855786745484361882) (lf 7748524298456525225992) (lf 855786745484361882) (lf 855786745484361882)) (lf 16980484331) (lf 10938941456)) (node (node (lf 12282159251) (lf 116555749425230) (lf 12282159251) (lf 12282159251)) (node (lf 1663173) (lf 1099005860212703268) (lf 1663173) (lf 1663173)) (lf 13872528070710259417144) (lf 864786796906020910)) (node (node (lf 4362346525) (lf 118757188689940) (lf 4362346525) (lf 4362346525)) (node (lf 135804250415315) (lf 1062950674377441336) (lf 135804250415315) (lf 135804250415315)) (lf 2105591) (lf 981877083783626768)) (node (node (lf 7315218445) (lf 891820484734795844) (lf 7315218445) (lf 7315218445)) (lf 1990887) (lf 3522881) (lf 116553870327832))) (node (node (node (lf 13624369291) (lf 7896161322331974303790) (lf 13624369291) (lf 13624369291)) (node (lf 516155) (lf 9395732492) (lf 516155) (lf 516155)) (lf 7852679251) (lf 119859854393360)) (node (node (lf 6107144219) (lf 630578720997998600) (lf 6107144219) (lf 6107144219)) (node (lf 12322920488879339945998) (lf 101167015591986) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9445854497302812229816) (lf 864793393975787578)) (node (node (lf 30239724216359) (lf 14497079332) (lf 30239724216359) (lf 30239724216359)) (node (lf 138003407855771) (lf 8560280150977884684358) (lf 138003407855771) (lf 138003407855771)) (lf 8657969217) (lf 1116998268757737488)) (node (node (lf 32439284424723) (lf 990902975072010314) (lf 32439284424723) (lf 32439284424723)) (lf 7852564517) (lf 3260747) (lf 7895963154052764991516))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7084369465202851627036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929061901273685835922) (lf 1044950569250971730) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16443613413) (lf 3490127)) (node (node (lf 10537246853) (lf 9298276001523035996206) (lf 10537246853) (lf 10537246853)) (node (lf 1564855) (lf 127552744914956) (lf 1564855) (lf 1564855)) (lf 16443662547) (lf 89620666875928)) (node (node (lf 14698127515) (lf 747672311309844488) (lf 14698127515) (lf 14698127515)) (node (lf 102158438020455122562727954) (lf 108863999754296) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615707) (lf 1116994973108994106)) (node (node (lf 96218610196615) (lf 129755190755364) (lf 96218610196615) (lf 96218610196615)) (node (lf 1126020867820175514) (lf 8560280157574954451026) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 17249018049) (lf 138546787237904))) (node (node (node (lf 1409359877) (lf 1134992876326469660) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651826838) (lf 7748299118475156291592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8121098345) (lf 3318163)) (node (node (lf 3422724115) (lf 7822284280641524072506) (lf 3422724115) (lf 3422724115)) (node (lf 1630403) (lf 8117450179329202356244) (lf 1630403) (lf 1630403)) (lf 16980549875) (lf 783715955829489692)) (node (node (lf 88521223348365) (lf 1062924286098661384) (lf 88521223348365) (lf 88521223348365)) (node (lf 51132995510293) (lf 16375513148) (lf 51132995510293) (lf 51132995510293)) (lf 68727329366077) (lf 963886881576763476)) (node (node (lf 57727112224777) (lf 13288333382) (lf 57727112224777) (lf 57727112224777)) (lf 139103053766813) (lf 3375385) (lf 1134992876326060056))) (node (node (node (lf 4765048839) (lf 954855485617061928) (lf 4765048839) (lf 4765048839)) (node (lf 16711622839) (lf 14496628744) (lf 16711622839) (lf 16711622839)) (lf 15906726091) (lf 3539321)) (node (node (lf 10182981044251920580612) (lf 954868681635692608) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7047012361) (lf 14764703780) (lf 7047012361) (lf 7047012361)) (lf 16712130743) (lf 878301994170105896)) (node (node (lf 1319067) (lf 1062926485121916940) (lf 1319067) (lf 1319067)) (node (lf 134705007206597) (lf 15571026024) (lf 134705007206597) (lf 134705007206597)) (lf 1153060609204256988) (lf 85763786211344)) (node (node (lf 102816082649227) (lf 882806688410271800) (lf 102816082649227) (lf 102816082649227)) (lf 140752254075040) (lf 3424553) (lf 1116992771199516696))) (node (node (node (lf 9195012228) (lf 7822239238048180518958) (lf 9195012228) (lf 9195012228)) (node (lf 4362575931) (lf 1044953869933412360) (lf 4362575931) (lf 4362575931)) (lf 7584210991) (lf 95668450738192)) (node (node (lf 963870385950048390) (lf 1117012562409111630) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1810629) (lf 828753594928267302) (lf 1810629) (lf 1810629)) (lf 136905775325369) (lf 100066497511478)) (node (node (lf 1319069) (lf 91265840758820) (lf 1319069) (lf 1319069)) (node (lf 1108004270019068054) (lf 8117459212916736180292) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2056383) (lf 1116988373152940048)) (node (node (lf 1433647) (lf 1044942872669577284) (lf 1433647) (lf 1433647)) (lf 1925283) (lf 3293509) (lf 138546787237912)))) (node (node (node (node (lf 1335429) (lf 7084387479601361141788) (lf 1335429) (lf 1335429)) (node (lf 16443187349) (lf 127557845188703) (lf 16443187349) (lf 16443187349)) (lf 6912794663) (lf 3227987)) (node (node (lf 5301739535) (lf 9150449851752004452406) (lf 5301739535) (lf 5301739535)) (node (lf 96718788228421268288241696) (lf 118756651532300) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846315731) (lf 107214866432024)) (node (node (lf 14698373275) (lf 74773166522376) (lf 14698373275) (lf 14698373275)) (node (lf 8043744303020015894674) (lf 120958627840056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599019) (lf 963877535526600768)) (node (node (lf 127005875364007) (lf 882796792805621798) (lf 127005875364007) (lf 127005875364007)) (node (lf 68725718605853) (lf 1099008065946943596) (lf 68725718605853) (lf 68725718605853)) (lf 3285391) (lf 1117010363385823248))) (node (node (node (lf 4630618117) (lf 1116978477548830748) (lf 4630618117) (lf 4630618117)) (node (lf 35737953558553) (lf 6272640657369000624136) (lf 35737953558553) (lf 35737953558553)) (lf 136904835915945) (lf 3375473)) (node (node (lf 10403094675) (lf 1135009369000886330) (lf 10403094675) (lf 10403094675)) (node (lf 11953940565910645915652) (lf 8560280123490093989908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136905641205973) (lf 878304192388087836)) (node (node (lf 990879889489084564) (lf 76972189581324) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 134704738771155) (lf 120959433146436) (lf 134704738771155) (lf 134704738771155)) (lf 114852675792889672658419772) (lf 1135023667417153620)) (node (node (lf 128105521160359) (lf 15570821224) (lf 128105521160359) (lf 128105521160359)) (lf 2072797) (lf 3391773) (lf 1116985074618007576))) (node (node (node (lf 13355786375) (lf 1116985074618318888) (lf 13355786375) (lf 13355786375)) (node (lf 16711688377) (lf 134149546344456) (lf 16711688377) (lf 16711688377)) (lf 16846250187) (lf 3416479)) (node (node (lf 10537312389) (lf 9150548936441364922432) (lf 10537312389) (lf 10537312389)) (node (lf 12175328519692063694914) (lf 101159096746020) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16577781943) (lf 107213658636328)) (node (node (lf 1269911) (lf 9932890132) (lf 1269911) (lf 1269911)) (node (lf 9003002017000365523092) (lf 129757136912476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1056863) (lf 136347495104528)) (node (node (lf 1053944578863022218) (lf 1044936275599810616) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 106994141370981130044981282) (lf 3277113) (lf 1135009369000722456))) (node (node (node (lf 5033271307) (lf 7822284274044454305838) (lf 5033271307) (lf 5033271307)) (node (lf 8389107771) (lf 9395535884) (lf 8389107771) (lf 8389107771)) (lf 131407344877742) (lf 107214866432016)) (node (node (lf 10330320810210796666888) (lf 981901274516242516) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1810573) (lf 107763548586026) (lf 1810573) (lf 1810573)) (lf 136905641238713) (lf 963877534855512118)) (node (node (lf 1368227) (lf 6375833636) (lf 1368227) (lf 1368227)) (node (lf 16711885015) (lf 9003002007648207601732) (lf 16711885015) (lf 16711885015)) (lf 1153058960071049406) (lf 1116992771199516688)) (node (node (lf 131403384971407) (lf 118760544919622) (lf 131403384971407) (lf 131403384971407)) (lf 7852597349) (lf 3227975) (lf 117655261069336)))) (node (node (node (node (lf 1335431) (lf 9297996768450533867548) (lf 1335431) (lf 1335431)) (node (lf 16376070292) (lf 1044956066809110620) (lf 16376070292) (lf 16376070292)) (lf 15638257831) (lf 3408215)) (node (node (lf 95667109314694) (lf 1116992771199713334) (lf 95667109314694) (lf 95667109314694)) (node (lf 1153027620231119008) (lf 107762072190996) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2007157) (lf 117658683621400)) (node (node (lf 51129237020685) (lf 909801897895477256) (lf 51129237020685) (lf 51129237020685)) (node (lf 1744981) (lf 13153894460) (lf 1744981) (lf 1744981)) (lf 16846315707) (lf 116561319460942)) (node (node (lf 1384489) (lf 1044926379995160614) (lf 1384489) (lf 1384489)) (lf 1567320846287716380) (lf 3440913) (lf 1135043453861691408))) (node (node (node (lf 9463472261) (lf 819747498674798632) (lf 9463472261) (lf 9463472261)) (node (lf 66524279136281) (lf 8560036922513145774088) (lf 66524279136281) (lf 66524279136281)) (lf 128108541542568) (lf 3506545)) (node (node (lf 14161207443) (lf 9298113878533520130106) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821735768159698950) (lf 118758664650788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16980549845) (lf 954870333855924252)) (node (node (lf 270359) (lf 9396019212) (lf 270359) (lf 270359)) (node (lf 117112149942421) (lf 115462009143366) (lf 117112149942421) (lf 117112149942421)) (lf 141304224719085) (lf 1117010368419266646)) (node (node (lf 127555698237606) (lf 16375513183) (lf 127555698237606) (lf 127555698237606)) (lf 14832803997) (lf 3440927) (lf 95662746484760))) (node (node (node (lf 13355901063) (lf 963862686750916648) (lf 13355901063) (lf 13355901063)) (node (lf 1531963) (lf 8117450172732132589576) (lf 1531963) (lf 1531963)) (lf 1941613) (lf 3441023)) (node (node (lf 3691192343) (lf 9298276011418640646208) (lf 3691192343) (lf 3691192343)) (node (lf 99740291233317385788735498) (lf 1098986069003108388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13872528070710259515496) (lf 981891932425502760)) (node (node (lf 855771900466610318) (lf 909808494965243924) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12618104422856248672278) (lf 828760191998033970) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 909407) (lf 981870486713761808)) (node (node (lf 7315218469) (lf 14496292924) (lf 7315218469) (lf 7315218469)) (lf 1876163) (lf 3440961) (lf 105560632983576))) (node (node (node (lf 11476770955) (lf 9298023799943902789678) (lf 11476770955) (lf 11476770955)) (node (lf 68723839311901) (lf 93467883945996) (lf 68723839311901) (lf 68723839311901)) (lf 1657395039200723048) (lf 116561319460880)) (node (node (lf 10330428900450345582600) (lf 1117010363386036310) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1062970471896088716) (lf 129753781469226) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 136904835801273) (lf 107214598438966)) (node (node (lf 6778331173) (lf 108858027065380) (lf 6778331173) (lf 6778331173)) (node (lf 51133398278219) (lf 8117513257211776352326) (lf 51133398278219) (lf 51133398278219)) (lf 8658067521) (lf 105558351282192)) (node (node (lf 1071961176664227982) (lf 1098987173548294214) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7315693637) (lf 3162443) (lf 138546787516440)))) (node (node (node (node (lf 1597579) (lf 9298023790048298139676) (lf 1597579) (lf 1597579)) (node (lf 101717107859607) (lf 1099005860212703295) (lf 101717107859607) (lf 101717107859607)) (lf 16577781927) (lf 3178845)) (node (node (lf 1224996691971784716) (lf 9298113876334496874550) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 581699) (lf 129752305074196) (lf 581699) (lf 581699)) (lf 139104933028083) (lf 13087146008)) (node (node (lf 85837127663781805736280084) (lf 118756383383560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 64327135158341) (lf 1769532) (lf 64327135158341) (lf 64327135158341)) (lf 9298289549712696230074) (lf 13087146062)) (node (node (lf 31338833174537) (lf 1564732) (lf 31338833174537) (lf 31338833174537)) (lf 16980353243) (lf 3178773) (lf 85767141687320))) (node (node (node (lf 13221601413) (lf 8043645199630836695080) (lf 13221601413) (lf 13221601413)) (node (lf 66524279021593) (lf 9127297032) (lf 66524279021593) (lf 66524279021593)) (lf 7315742795) (lf 3424633)) (node (node (lf 1220629) (lf 981890277923471424) (lf 1220629) (lf 1220629)) (node (lf 126457193447558) (lf 13153894436) (lf 126457193447558) (lf 126457193447558)) (lf 7986667575) (lf 1116999920441557020)) (node (node (lf 188431) (lf 945832893937762316) (lf 188431) (lf 188431)) (node (lf 121510599237781) (lf 120960372670546) (lf 121510599237781) (lf 121510599237781)) (lf 1153060609606975724) (lf 1135026965952036954)) (node (node (lf 127555698237576) (lf 990889780932476978) (lf 127555698237576) (lf 127555698237576)) (lf 1810649) (lf 3260709) (lf 100060793061400))) (node (node (node (lf 1677860873) (lf 1116985074618597416) (lf 1677860873) (lf 1677860873)) (node (lf 1126004372998078634) (lf 8117459179931387346952) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16980484325) (lf 13086425104)) (node (node (lf 14429642899) (lf 1135023662652096590) (lf 14429642899) (lf 14429642899)) (node (lf 1810635) (lf 101166210285606) (lf 1810635) (lf 1810635)) (lf 13872528070710125199416) (lf 95668451278894)) (node (node (lf 2214797329) (lf 990873288258060308) (lf 2214797329) (lf 2214797329)) (node (lf 119311441748119) (lf 1098986069003108412) (lf 119311441748119) (lf 119311441748119)) (lf 2105583) (lf 92366493253648)) (node (node (lf 4093943821) (lf 909834883244310596) (lf 4093943821) (lf 4093943821)) (lf 1892547) (lf 3547567) (lf 117653516173336))) (node (node (node (lf 13624500363) (lf 954858786031042606) (lf 13624500363) (lf 13624500363)) (node (lf 516151) (lf 107761535320076) (lf 516151) (lf 516151)) (lf 7852679219) (lf 10939662352)) (node (node (lf 6107389979) (lf 860268901815189512) (lf 6107389979) (lf 6107389979)) (node (lf 12322920488879339913230) (lf 11945869362) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 9187586568371679461560) (lf 102265520767034)) (node (node (lf 30239321546759) (lf 14496292900) (lf 30239321546759) (lf 30239321546759)) (node (lf 138003407790235) (lf 9003002008747719229510) (lf 138003407790235) (lf 138003407790235)) (lf 17249050873) (lf 1135012667535654928)) (node (node (lf 63225878470707) (lf 1044946171204460618) (lf 63225878470707) (lf 63225878470707)) (lf 6778560549) (lf 3342667) (lf 8043537106642709839900))))) (node (node (node (node (node (lf 1106053) (lf 819740899323330588) (lf 1106053) (lf 1106053)) (node (lf 12416606357) (lf 1062964968028889170) (lf 12416606357) (lf 12416606357)) (lf 16443547845) (lf 3539279)) (node (node (lf 85771370446980) (lf 864791189248278582) (lf 85771370446980) (lf 85771370446980)) (node (lf 1564847) (lf 129751768203276) (lf 1564847) (lf 1564847)) (lf 16443662515) (lf 107212852920344)) (node (node (lf 12550627475) (lf 12818907144) (lf 12550627475) (lf 12550627475)) (node (lf 102158438020456222074355730) (lf 111063023042616) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8389615675) (lf 1116999922454822970)) (node (node (lf 127005338443943) (lf 129749620613156) (lf 127005338443943) (lf 127005338443943)) (node (lf 1126020317460381850) (lf 9003056058540317540434) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105537) (lf 981901273039798288))) (node (node (node (lf 2483101701) (lf 954848890426392604) (lf 2483101701) (lf 2483101701)) (node (lf 9076653868811560468630) (lf 8117233999950018412552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66528037642281) (lf 3514795)) (node (node (lf 5570207763) (lf 9150449853951027707962) (lf 5570207763) (lf 5570207763)) (node (lf 1663171) (lf 8560172037099036901396) (lf 1663171) (lf 1663171)) (lf 139104933028069) (lf 819744752848519196)) (node (node (lf 121506840682645) (lf 1098983321566609416) (lf 121506840682645) (lf 121506840682645)) (node (lf 64327672045589) (lf 108864805060676) (lf 64327672045589) (lf 64327672045589)) (lf 68727329235005) (lf 981901280086278228)) (node (node (lf 57728185999369) (lf 13556768842) (lf 57728185999369) (lf 57728185999369)) (lf 1810645) (lf 3424537) (lf 819747494782369816))) (node (node (node (lf 9597689991) (lf 963862685006020648) (lf 9597689991) (lf 9597689991)) (node (lf 106115288719529) (lf 120955406614536) (lf 106115288719529) (lf 106115288719529)) (lf 15906726059) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 9150539929242110165056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7046995977) (lf 15570108452) (lf 7046995977) (lf 7046995977)) (lf 16577880279) (lf 837761900606865448)) (node (node (lf 1319063) (lf 105013292859412) (lf 1319063) (lf 1319063)) (node (lf 134705007206549) (lf 15839461484) (lf 134705007206549) (lf 134705007206549)) (lf 1056891) (lf 100059182202896)) (node (node (lf 837765199679471754) (lf 891817741928415288) (lf 837765199679471754) (lf 837765199679471754)) (lf 843877) (lf 3359023) (lf 1135007169977434136))) (node (node (node (lf 92368171745412) (lf 9150404811357684154414) (lf 92368171745412) (lf 92368171745412)) (node (lf 35738222026781) (lf 8560280116893024223240) (lf 35738222026781) (lf 35738222026781)) (lf 7449731119) (lf 107214061027344)) (node (node (lf 13745439023113) (lf 1135043453861691470) (lf 13745439023113) (lf 13745439023113)) (node (lf 1941701) (lf 8560118003799113007142) (lf 1941701) (lf 1941701)) (lf 141303956283625) (lf 107214598160438)) (node (node (lf 1581217) (lf 105014769303588) (lf 1581217) (lf 1581217)) (node (lf 1108004270018969750) (lf 8560181070686570725444) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2023663) (lf 1135002771930857488)) (node (node (lf 11142328850567594852366) (lf 1062957271447494724) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1990851) (lf 3342661) (lf 116555749425176)))) (node (node (node (node (lf 1597573) (lf 837755297832845340) (lf 1597573) (lf 1597573)) (node (lf 12349489300) (lf 129756868477023) (lf 12349489300) (lf 12349489300)) (lf 16040927463) (lf 3277139)) (node (node (lf 5301985295) (lf 9298023804341949300790) (lf 5301985295) (lf 5301985295)) (node (lf 11806492703664705601568) (lf 9932406804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16846315699) (lf 107215269134360)) (node (node (lf 8043618171440365453450) (lf 882810539452432392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8929188018558074372242) (lf 127555697705016) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980599003) (lf 107215269527616)) (node (node (lf 8486322024707362447522) (lf 945847187588923430) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 68725718556701) (lf 9003056064037875679324) (lf 68725718556701) (lf 68725718556701)) (lf 3293443) (lf 1135024762163740688))) (node (node (node (lf 2483200005) (lf 7822203205952626606120) (lf 2483200005) (lf 2483200005)) (node (lf 66524816023607) (lf 91268592222216) (lf 66524816023607) (lf 66524816023607)) (lf 136904835899561) (lf 3441009)) (node (node (lf 12013707411) (lf 8043735281518988918842) (lf 12013707411) (lf 12013707411)) (node (lf 1026937276495052932) (lf 11140382756) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712114405) (lf 864780749122306076)) (node (node (lf 990879889489084556) (lf 860280996711710732) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119311307530389) (lf 127556503011396) (lf 119311307530389) (lf 119311307530389)) (lf 114852675792889672658288700) (lf 981902377450422358)) (node (node (lf 128104447402121) (lf 15839256684) (lf 128104447402121) (lf 128104447402121)) (lf 1810589) (lf 3490077) (lf 1134999473395925016))) (node (node (node (lf 11208351879) (lf 1134999473396236328) (lf 11208351879) (lf 11208351879)) (node (lf 16711622825) (lf 828737102253850632) (lf 16711622825) (lf 16711622825)) (lf 16846250155) (lf 3539325)) (node (node (lf 14295474325) (lf 9298122889031309770816) (lf 14295474325) (lf 14295474325)) (node (lf 12175256455500754599946) (lf 14496006180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577650871) (lf 954870334661230632)) (node (node (lf 1269903) (lf 882786897200971796) (lf 1269903) (lf 1269903)) (node (lf 9003002018649834291348) (lf 134155183489116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1007727) (lf 138546786795536)) (node (node (lf 8633913991695749628042) (lf 1098983324787834936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1892581) (lf 3350935) (lf 105558351282200))) (node (node (node (lf 5033517067) (lf 7896071250339426730030) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860061) (lf 891789696731217932) (lf 68723570860061) (lf 68723570860061)) (lf 13577380161132323242088) (lf 107215269134352)) (node (node (lf 10330428900450345598996) (lf 1117009263874408532) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1941645) (lf 108863060230186) (lf 1941645) (lf 1941645)) (lf 136905641107641) (lf 981884785264377910)) (node (node (lf 1400995) (lf 107764957872164) (lf 1400995) (lf 1400995)) (node (lf 16711885013) (lf 9003056050843736145988) (lf 16711885013) (lf 16711885013)) (lf 2105473) (lf 1135007169977434128)) (node (node (lf 855780147877691534) (lf 990900776048754758) (lf 855780147877691534) (lf 855780147877691534)) (lf 7047258181) (lf 3260743) (lf 1117010363385823256)))) (node (node (node (node (lf 1597575) (lf 864776895597117468) (lf 1597575) (lf 1597575)) (node (lf 31339772796967) (lf 1062970465587028060) (lf 31339772796967) (lf 31339772796967)) (lf 16040911047) (lf 3424599)) (node (node (lf 10035172900632860393480) (lf 1135007169977630774) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 140750441922720) (lf 115458653700116) (lf 140750441922720) (lf 140750441922720)) (lf 68727597867093) (lf 117660831105048)) (node (node (lf 51131384569877) (lf 945860934235734024) (lf 51131384569877) (lf 51131384569877)) (node (lf 51132995625029) (lf 13288128572) (lf 51132995625029) (lf 51132995625029)) (lf 16846250203) (lf 117660831105102)) (node (node (lf 31338833174565) (lf 1062940778773078054) (lf 31338833174565) (lf 31338833174565)) (lf 12839492372788973043740) (lf 3457297) (lf 819740897712504856))) (node (node (node (lf 10000343173) (lf 9150404808059149271080) (lf 10000343173) (lf 10000343173)) (node (lf 35737953443865) (lf 93467615510536) (lf 35737953443865) (lf 35737953443865)) (lf 1117020816129425576) (lf 3539313)) (node (node (lf 12013756563) (lf 1116994970223247418) (lf 12013756563) (lf 12013756563)) (node (lf 127008023044231) (lf 11945787428) (lf 127008023044231) (lf 127008023044231)) (lf 9298276040563618513108) (lf 963859940924637212)) (node (node (lf 270351) (lf 76972189777932) (lf 270351) (lf 270351)) (node (lf 134704470319253) (lf 14497136710) (lf 134704470319253) (lf 134704470319253)) (lf 141304224719069) (lf 1135024766928781398)) (node (node (lf 127554691580040) (lf 882803389875388466) (lf 127554691580040) (lf 127554691580040)) (lf 778331) (lf 3490079) (lf 954858784151683096))) (node (node (node (lf 13356032135) (lf 9298122875837170237480) (lf 13356032135) (lf 13356032135)) (node (lf 33539064487979) (lf 8560172030501967134728) (lf 33539064487979) (lf 33539064487979)) (lf 7584194661) (lf 3506559)) (node (node (lf 5838675991) (lf 963886874261880910) (lf 5838675991) (lf 5838675991)) (node (lf 14698504331) (lf 1044943972181000228) (lf 14698504331) (lf 14698504331)) (lf 13872528070710259515448) (lf 819750800632234030)) (node (node (lf 2214830105) (lf 945837291984273428) (lf 2214830105) (lf 2214830105)) (node (lf 12618104422856248573974) (lf 882806686598266936) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 115457138689183988937637950) (lf 1134992876326060048)) (node (node (lf 4093992973) (lf 120952655151164) (lf 4093992973) (lf 4093992973)) (lf 1876131) (lf 3473729) (lf 1116998268757737496))) (node (node (node (lf 11476787339) (lf 954858784151945262) (lf 11476787339) (lf 11476787339)) (node (lf 8389107741) (lf 972870987395973132) (lf 8389107741) (lf 8389107741)) (lf 1657395039200706664) (lf 117658683621392)) (node (node (lf 1269787) (lf 9298276023513268551766) (lf 1269787) (lf 1269787)) (node (lf 61028197556295) (lf 828755793951522858) (lf 61028197556295) (lf 61028197556295)) (lf 9445854497302812360920) (lf 1116999922186387510)) (node (node (lf 10773348921001831055364) (lf 111057050353700) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 104576584825608357357961242) (lf 8560235114981610897478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034801) (lf 954868679756480528)) (node (node (lf 8781505959233624260750) (lf 945866978798223434) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7315693605) (lf 3195211) (lf 1135043453861691416)))) (node (node (node (node (lf 1335443) (lf 954848888547295260) (lf 1335443) (lf 1335443)) (node (lf 7010591510958326464662) (lf 76974940848136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15503777959) (lf 3244381)) (node (node (lf 1224996691971784712) (lf 1116992771199991862) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 614467) (lf 134150351650836) (lf 614467) (lf 614467)) (lf 136905641320661) (lf 136352529055768)) (node (node (lf 85837127663781805736280076) (lf 990896930509520904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734814781461) (lf 14764703804) (lf 46734814781461) (lf 46734814781461)) (lf 2072701) (lf 136352529055822)) (node (node (lf 57727112241161) (lf 13154902084) (lf 57727112241161) (lf 57727112241161)) (lf 14832853149) (lf 3277077) (lf 954848888546885656))) (node (node (node (lf 13221666949) (lf 864783494948585512) (lf 13221666949) (lf 13221666949)) (node (lf 11511308765289750265880) (lf 107761266884616) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 7181262891) (lf 3449251)) (node (node (lf 46731190542357) (lf 105560633098304) (lf 46731190542357) (lf 46731190542357)) (node (lf 1035945575395639430) (lf 13288128548) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16712130803) (lf 1135014318951071772)) (node (node (lf 778263) (lf 118756651819020) (lf 778263) (lf 778263)) (node (lf 134704738771141) (lf 129756465823826) (lf 134704738771141) (lf 134704738771141)) (lf 1153060609606975708) (lf 136352529055856)) (node (node (lf 3959808043) (lf 1044932977064927282) (lf 3959808043) (lf 3959808043)) (lf 1810593) (lf 3309861) (lf 954863182198259736))) (node (node (node (lf 2751602697) (lf 1134999473396514856) (lf 2751602697) (lf 2751602697)) (node (lf 1126004372998078618) (lf 8560199052099731406856) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 138554371817700) (lf 89620666875920)) (node (node (lf 12282159239) (lf 981902372551442510) (lf 12282159239) (lf 12282159239)) (node (lf 1941707) (lf 11140562982) (lf 1941707) (lf 1941707)) (lf 136905775554793) (lf 1116988376039227438)) (node (node (lf 4362346521) (lf 1044916484390510612) (lf 4362346521) (lf 4362346521)) (node (lf 119311441649815) (lf 1098993765584617532) (lf 119311441649815) (lf 119311441649815)) (lf 2105535) (lf 1116985074618007568)) (node (node (lf 7315365925) (lf 945863680263340100) (lf 7315365925) (lf 7315365925)) (lf 1892515) (lf 3178821) (lf 119852807864344))) (node (node (node (lf 1155085) (lf 9150539919346505515054) (lf 1155085) (lf 1155085)) (node (lf 516143) (lf 108861046964236) (lf 516143) (lf 516143)) (lf 7718199347) (lf 13087146000)) (node (node (lf 10537361555) (lf 666607518017028104) (lf 10537361555) (lf 10537361555)) (node (lf 50033618231379) (lf 127555295051826) (lf 50033618231379) (lf 50033618231379)) (lf 9445854497302006923448) (lf 107214866595898)) (node (node (lf 56628540153895) (lf 120952655151140) (lf 56628540153895) (lf 56628540153895)) (node (lf 1126020867820241098) (lf 1098997069891141706) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2105597) (lf 117653516173328)) (node (node (lf 12550856883) (lf 1062960569982378058) (lf 12550856883) (lf 12550856883)) (lf 15906709733) (lf 3359055) (lf 756690506821730332))))))
set_option maxRecDepth 524288 in
private def p16685 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x189a300cbfb0c0116d62da86068c97192c04f45b38b4e16ca614c5b10a5d309e01d8086984b060c0fa81530449308e20f8057057d30862b28540983f00dc1e68022983b169c2ea829098370d245d04c19820a0e7c097464f8396071c228864e982f0a3c08f85af0bb130561de8a4681ff03fc0808022982703540794c118852017c3234c0f8ab615842a04c0d8afe14442a04c0b898e15b2245c48b0ad9079e23381e6981301340324c078a1e0e742a04c0584ea15d41474c038ac60982600c44703912ffe2038ba097fb18ac2e94bfb8c2e0d5a5fcc05d013d2fde05e80ec88d307bc0fa846903992fd62d385948ca70a3432980f297e7023c17e43878a360e1a5f8c08d05fa0b1423a4bcf88ca2f3c32a84728c9f04341c245b18b62193a5f7cbb5051d2fb606b80f297d704141c24be988c60bea5f3c05f013d152e086851b070911de05f811c88e311dc2a58470979f056c5e4c57b051d2ed62cc85d8973b18c423a47a78a1e0e1232bc46305660bf232ac5db0c6d194e2d485d88ca30acc164464d8c4a027a325c5ff0b2507a623381e88c8f027c31284748c7f16342f1419f833e2b1a31dc0d701dd18e60b18298879b011c0248154800b00141e6463387fe10ca2abc1430aad189e04e84730c4b166c31b4605811a027a2eecabd07f22b2a280c31d152908ce01d8bb483c7077c0f1422b846608aa180c27917910b5614d8bce82d305a4280429184f20a420f3c27f03cd0a7e14f82d485a305845ce418182d606020f4c27f03d10ad614f82d082ef05a40bb428d84f20a32145c27905150ab614d82ac853b0a7415a42a185420c02183c2a1060d0c0e150830285f70eec17d45b58bba16d22edc5dd0bb516ae2ee85aa8b3717742cd41438c4e050a2d7c6270b5d173e31386048b33189c2cc45a98c4e16a22e0c5cf0b81001631280048c6318cc31846038c66180a30bc63f0c2d17ce31f85f28c571934325461b8c9a186a2dbc6530b6d163e329858e8c27194c30945ff8ca617fa2e4c6530b9118a631586388c4318ac31045cd8c56173230fc63b0c3d17e631d85f88c13191c30445578cae155a2dcc6550aad16de3288556879b18a41e641438b6e050a2dac5b9028516ce2da81428b1f16cc0a140058b1e00121bbc3b706ed0d561dc835486a70ee41a9435787720d5a17ec3bb05f90b3e14f82ce85a70a7c16942cd853e0b32182c2a106090abe14187a6852b0a8c157428185020a525f0c28317c12f5e1548be6978b12445e24bab85362eaa5ddc16517752ede0268bb69747100c5d141f1850e07c20fbc28703ed071e0b781c6839705bc0e541c982de072216cc2a705b108861428220844b0a141124227850a089a185c2a90615098e141826284bb0a0c12e425b8506096a0c9c16d032507360b781cc86270aa4189430d85520c3210fc285043d088e1428222840b05c410241cf82de073a15fc2a5057d0af615282bc85730a9415c42bb854a0aea188c2a906210a4e1408292979705bc5eb4baf82c62f2a5afc285175d014e0b6805296bb2b2c1948abc8b4f18fc2d345c58c7e17122e5c63f0b95142e0b885110a160812418c0930122008a3ddca9b163e044c541430f85520c3a3d4c15b04ce03e408e45b18bba16c23d3c51104b90abe01c82ae8c7b18fc31e423384661eec3d4822f0f4d1eee11d8235106108ce11e823304721eea453c415086520de2ad85610a750c3e248830e845720dc1154813914e206c132881295432a845af831f16b922365998a9f063e2d02187c0bb061d097e141825e906f223411b822d106d22364208231111908ae3e287ad04561f5a5f3c0b106212f96007801700c5107620e84190ad9229e1358271114d22ce41488b304ce231a0f1c1e314d92f8e15480b1061d2f86288825e852b160414a4bdf85520c3a5eec6cd0d2208dc3854bdb854a104c15e418f82da10540c74261850609825ecc103025d2f5e228807d039907d614381f483b329d453d81d9150d2f56235846907d52f4e2b0855909fd2f460168bcf87ea0ab22f2c6250bc9168631285a08b47173c2d14a6994c229a418e8a548a3b0f641ed851c82670a042c38132979b161c0b382969797160414b4bc98aea0a325e3cbc30afa15b25e2c0bb0625086613e82188b8f194c2e345ad8c9a16b22f5c4750bd617fa5e1c50d0a160faa5e0c44908d90a661408298977f119423a4bbd807602ac0114bbb87560f12099c167053104c60988145026514061f8817689fb14042ad84fc9773184c32985a4976f0f541e782bc976b021c5d9c121024a05525d8c52509352ebe26780e3044517d62fa86470bbd2eb6008800900c92eae1fc803106520ab25d4c321014e031a5d3c4cf01c60d925d2c5bd0b3f18ac2cf462d89be139c2b645c389b615162d486270c850646287838280d701d4043406980d6001c03440ad8862138c278856c80a710540d6821d00a60642055c0ad015605520f9c28703e5150e2a185590a8916462c885c28c1f155c23a86510bd7194c31645e98c8e17d22c4c5890bd116362c6860e8b17162c2f541ef850e07ba5d1c34117430a8c15745978c66165a06ec0dd01c2008a5cfc0df01b6008a14bc281052d2e76045809e851f09e41474b9b94ea078457a4b9994da2b240ed8ab2972f157c2ac810304bd2e56027805302a92e4e0ec81df1565) (q (ReplayFast.packedGroup 6 0x15b211fc197047d086625d8218939f00e403249cb87ba0f5421849c780aa0aea4e1c44107fe0faa4d9c1b100d126b620b82bc934701440aa418983120892205c1a71891060620581808d2f057c07746958d2a1a5c1f5474582b605840af87448c1b187c306499f88c602342ec85d70b32173c3188bf1013d262e046846305f9161e0b385870789262603a81cc89ef15f427b43058a2207fc12f814d043d03161ba8305018912661908498928f06944a3498580ea072a457c375115d16d622381cc85f716d417d4981888e117a2d0c3750b4125ee26a863d0b7125ce2fa82d492df0f84189496780fa114416c462b8022021a296c62b0a59258e1118225040625660c583ea83cf023c0f34951924e0d32497c57b08c605841488b9d0bad24ae058830c924f0aa45e2491f809a0aea48dc57f0762313a48bc4b901ae15e411d82910baa169c30b863d01e6243e1ab8907858a136a480c27504de1f221e5c16d03690cce1998294860b0f2c18248fd8a1e0dfa15ac06d087a0ad231fc4cf188505fe31f82ac82fb16fc2f2816b80660ff4156400582d605f40bf80048f63163c2e8461982b6305a2d0c0a908fe0c1211fc217047d167e2ed86448b2300d4604449b8af20a42243c0c70b3e178c156447d8162034223cc3e1096d114e2c885e6829700cc0a542d387fe10c20ecc32108f62ec20e3c22f04761ec20a5c17718f616fa062c06d06ea0b4a012c0250556052c4c581c703b203120e3c98b038e052c0e98998804b267c012898b18fe0b044d140c59316071c0a5892f03aa03120ecc2f305c6114c062418f806a0192012c0251359052e0ec818f029507660ec892b130a11e40ed896688f3071c4c54283809630b20ecc18f05ce25ba0c7c025131631fc4c082c112e50096012896882970ba44b74025804a0ff41fb80c59316071c4cf89af13320bcc0e98932804b0a144c58287031e06bc0a58025032a03140bb4025805e009447e40c583b2052c4c58285050e10540c98013000e063c0d681af0b7e179406288fd005e0a0a19cc48517bd0a0e49384010506243c5d0833f12350a0e47e82ad063e121c10740c5931631fc4e3898b029607642df8283050a0a1c01284150326001c4cf85a108062e8419c83151426256419980e9018a280219cc315067e0cac4b18a0901d2031605380c485070a14143818f082a064c00381ad139e100430c89c317420cfc4e541d982960a144c58287031e06540ec802502ee052c0ec85bf0bca0a0c4c58c7f17560b0c4a842838b7a18a44cf898b050a0a1c20a8193000e100c5d0831508060a144c58287082a064c009800705062e8421884d3093211e4102847c83b3052c4c58285050e10540c98007031e06540d788fd005e05dc2dd85bf0b7a18242d085e50c522eac487840312f62e8418a832b0672245c48f847b014e2ea424d838d0609052e142898b050e063c0d78907029607641fd828513160a1c0c78195004e05dc0ec80271202052c1fd849513160a14143818f035a31fc2df85e5133e0ab418e89ea92f70a144c58287031e06bc48d4901850a262c14384150326001c5d182e705e30ba462241d993160a1414384150326001c0c781af18fe25cc480896f174625ea0a5c98b050a0a1c20a8193000e27b4201814b183626220a5c28513160a1c20a8193000e27b400981c705d226cc1a480d10296054409782f11736074c0ec49ed933e0a144c58287031e06bc63f89ed13ea249a4f6c9ed050a262c143818f035e241a4f6c4011316105463f82c3121227b24fac2c313e9121e141828518ee08142438a0892030b0c48049eb842231dc16189ea938f0b0c4d1490989d610c230cc285050e063c0d681af121231fc16189c6838f0a0c1428287039231f40e346038c061862057c0af0409320624280b1066e2f7a4ddc075039d114e2b282830ad60a1414389bb07b2114c0c98011038d26ee141828703aa07244cc49b98bce17040b44947804e05a223ec47d08f626ec19589b8804b009c01289468e8f1d1c117874898ff0a14143841f00ae064a63ec3d90022064a63dc5e50559218e43182350f6531e624284b698ef0a0c1428c7581761244102403f807e2e8a445c8d1046a222a639c283050e31b2638c283050e3002632c03f18c931be2018ba098db01d40e34c6b805e03145d2817698d30d645f14c67880e0cfc14a4c65880e306a631c4990c5216f2630c03f1741317e203829498bb100c14a4c5b890a2f5a247c16f02da07c2245c48f0915316625c84d498af043428d838298ab160c27d4c53875631462c18c4e976b2ed41484c4f82ca0f12626c3a70789311e1288c4696732ce41618b2e989707e424a8212989306845634c478b0a0a625cfca3b161e069455c4201973e008c1008222977b01d40b78bbc988b2b0c5a381e11501310e0718368988312e426b40b5817202d40aa4101825e2f6408081cc987f292c1618b3a987b0a0c0818154982701746094c3b83a625a261ccabb14f6074c5754c3780ea10ee22381ca84c30ec40b28bd88217042c086864f04c110e621c83cf087530d601a808698670c241b24c3183de054c1134c2f80ba03ca616c03700c9036e06d821e90f30234045887898570c4c1a64bfb906207d2313c2a9054e0e02303c56303e90b5e081812c82170b5c08583848ae715cc0ac84590102) (ReplayFast.packedGroup 6 0x31be01e8c6e99eb03340428130968b29145a282c71655331e15c8cc719e7106c2b64cf193d610c2674cce9087133be6118cc703e933b624780231062012c0fa4ceb801a00540334c5982c20a3a602c42508ca301462c4b8f933e23725c3c1610af6267c1474b8397062e3c1ba8b86996715dc65945cf85fe0acc5ba435788c615dc21284750c5e18d430b8356818300bc0bb8ba501810d5e2e7835688f3101423c845e99d306cc673c415086133961ed843099c7104c2184a4994922caa329c3df0ca52fbe2318ace953f2fbc0504a9b953e2cb45a78329153533861928b2899bf0f3c1ec845e980b301423a485390a610944284cdd965a2cf418f8a9a99b7110c22f4cd98766150a064c3fd063e029c63540c3819200040614cd7882610d266ac1ad02692bce20789088233045408c8a928e9b205c451826f11850fce54281d315e507661f981d88b0305743a642938b020a4a10cc23504312fce2338bf2874b143c1d24c83899e320a17dc3bb05f5171658785c516052e7e5888ab903c229e22e2c2c1160906a60d485c50ba92e6e02689ac88db103c2364b9995862bc40e88b1c96732b0c54081dd16392bd60a68382911b0ab430fc3910bc3187c2f0480390d221b413388028a03335c280888c953f2bd454f832315292bd6193832516652b9e57a8ae688e711cc6504af9967220fa57acb9903aa2e6a573ca871592074c57a4ae3882e11b256dc80104e22102567c47317912a365878b03058e28ea48bc42b085223ba32ac15f122d11ce32a847294a32a3456781d315f128d61fc8ada945f0684517419b8336068c0cb8a348337066c5284a33834a0664573447d96a60ca454e419b833628ca197c32f08f917762ee83fb07fa2cca524cb4906522a620cfc19f14923354514419f95c6067c5574ae3834a0664571440b973e102c52481a31451335e446832106522ca266ac1a5033628ba51bca4b1452075451b4ae1948a2b840cc8ac2967320e413387fe964f2c9c5248a41058228fa593cb39058a0b1c5934b37948a2cac1618b368f7b08bc3de453b957a29f40e98aec8923124429d4ccf87ee05da61fcc3f16612e4e5c98cce99a72b1c57981d516a1334655f81d515dd2e4e5c98af503a22b22667caeb1646075455d48878ac615742a047a3846a221a3cbc7970f45167e2bc859f05210c3605a830c8f2f08ec3cb41e7837e079a659c42508e932ae5a28b3705822caa650c57b05211b8e667823b0dc511ce2bd84728a03140454b4beb895613e25c8c4ab09f5258e1218cab12c525661218cab01c6320c650895890170abc6598be08f47202c11687a28b3f167c26c4b8d80ca06da23bc38f08ed17c602e84250972035c2f8477b875214fa3b4c39f17d51d465c683bd17211d360af81570ea114ee05d8310881b0e7429d4045808a10323a3c74d0e8e08ec11a87688e9b1dec3a6822d0ed9124e058834a8407080c24947978f3608bc3cb4ccf8dc608bc34548ad8af20a3244fc26711591f0e3e1822f0fa9222e44f888a983715e460d420181be0802666c44b039d332e2008ca89993100c6544cc7882e0ae2661c3cf198513761b084dc998b0ffc6544cc387a211b265ec56b0ac6157465e4b6d96da2e3c1608b7c998310945338b7b05862daa65fc07300e20552643c03d010d014602882bc86af12e41598c8706ad32f620e81928377103c20c81ba997707fc5f0814d044532e600c80d0860308ec18046e38d1e08d43714cb78cd608d432e4c3182de05b40b88c30921f09340994653802a0af2180c0d70972057c2bc82750602194c2ea86170c7a243a65ac9ad06d132ce08481ca823b0e3c08e4cb189623152657c44108bd32b608181ff04bd32ae0b68171044132a62078430988f15c424b84d682cf059c6234c41892a3102653c2430375329601d80d09947060c12481ba86c30aa415283609943080c1114c9f87360dfa5b8c08d0b61137606e836689b313742a484d896c329645b882c716c132761d18384993701dc0e54601811e16c606c8600823b14bc2d8811c8c030acc25e8600874b0e945f54c19845206f2113c0e3044d0a4e125829288d330642344c9980b206da237c42508dd325e1208132992b05141c146018c020bf244fc23b045a227a649c0d719162ee65dc80f299230ea41a74c8f817a0852645c0d7191532360ff8be08433035410c4c8b8566322625c8356990f04f417e40ab81560392642c56b0ace089c12c8154881b103414e4107821a041c188454581e6151426b4c8381c6089263fc36d09fd31f6019817698f7004c0324c77849604ca5ddc15b04ea0c0209ac4f5087103d61b58bba81e303d409a80f098b715e43294c53847a1f52624c7ab107e08b441a465382be194a621c59f0519170e25d85c3176130660488c189837057c146859f09b529a602e8a688ca312ec06a85568c57001c31545f1856619441ab86130be1306603a81ee982f0acc1ab4c138032021a237c577097611bc26d8c058c7a18ba5f8c83f10ba08ec3d54bd1809a0af25e7c85f04e620fa5e2c01103952ec60ae8c128217146c0854ba98af62f3a4e1c40f13852e8e017817693db00b41564189835e27b206fc0df03110cce2038332973b0cbc6344a1382b63012504c16518310a6e14d8bd094030cdc62d49f586de314a4f6c40109d6229a4f5c40f0822))) (q (q (ReplayFast.packedGroup 6 0xa8c154823b0d2e02f41d941f9811a1aca07bc0f701fa1ab45f08c8d03f2086435443a187421a3a602c68f002e003c03289cb0be21a425b0c577180919860ab815d0cc12ba615282a9097231f2345c3e707aa0f8c1ee82a5055212e425d86950c7e1a2a538cae91572074c53c408f82f2023a35ccd2b002e003c0328b6706d629c41d586870cc21ae464986b28757005c007806516ce0dac1d58b6094e3005c007806516ce0dac695831514e21af45b0c62716c21c7c32b86910caa1c5a04cc593013134d613c865696ef10941d14b61802e003c03289cb0be30a8c15282a916c22a9415985f11a6634d402e867f16ee1a0269ac2a3054a0aa434f869d16ef1094660837516ed34ce15282a914ba0dd452d45f18cf61ce434c85f10e752a961f383d507c60a8c1ee82a505521a5439a86790e661cc402e8425154a33025b0c3e707aa0f8c1ee82a716c20acc34a87350cf21ccc02e842514bd2d8615182a5054e2d82649c05d02ba324c698c23b0cad2eee11d8bba9a5f2d9c696c017001e0192695c111003a003c04383d507c6117c15182a7074e0bd2387c2a705521c3a554c2a505521b9c31f87168e130a94154870895472a8c1618aa88e6f0a9415480d701aa1cda63ec4bb0e6d294621286f48d8b0a9415486d30c7e1b12385c2a5055212e425d870a8b4316845284c638e6218fc3784c118b060f125f9c2b317e52ad60e58ae694ef023433a4a718e560eac35e4619810218622d0c5a103ba074453b45a194e2075c55a417f80660ff40bf85a097230ff463e4b8598fa0c746314b7b898a0882183c3b9076e0c1a11fc4d3047d2de60328b668d9b1b4c15986cc96eb07fc110821f0ac22de25b4c34705e92d9e15182a5166d2ab6231871e955715842ac84fa944715f45c847378df218fc39b48fd896a150a388c08d08c63042387c699070e1a32386c1cd15cd1c26335863f0cf10a0615182a505522dec5b3831716ed058e0b182808ca31d0438487210e7a1d0c35086f908c615dc13d80fd07760234284815d0ca1195e5e686568e171aa431f86b880cf019c59342978ab20a5a347c2a7055223f2337ca230d69189e1cf86268caf19bc32b805d0d1d195e337870f0e16118c0468aab013e164c2cc85ff0c6a195c659870d0e220d86261836d06c12aae0ae868e954b0dd4531437f854e0aa4287837e94c305340a3812c86430a8c1548a5316d20c845524a53854a0aa452982c116ea0c7c5554a53970a0c7c5564a238d0e005c151800f0cc2019402e8a251446295418f8a2694470c6c18b8a22944b0a8c1548a2514c20c945294627820a189a5b2c2a3054a2dac52a82c516c9314e5f08511041614fa392c2a50552035406b8616844707fc11146178dd618fc392435386d6314a11ec0d70b4e185c34b831b06a508e611e82390fb10ece1d9834c9a5312bc27e448989120c42220c441088615b2693cbd507d6111c0f94d25890a0c42253c49d094e0faa691c41b09860afa690c4c306c933de2238cf68fa32f343e84cf78b6a072403b81f49773035c5dc8c8883c7078c56481dd150d089e267822698a70ea42bf83c498530f6c1e98430953f05841388081153d11be11a846e983b0c8c4f6443787b60f4c21b4afb8916081209bcae915f6095c58040a191161fca04dc09b026e02825fec5770baa175c31e863109b733dc26d4b79829a097a5b9c57501f60e3430c4add8a2215fc130c26105de1502325c161011a192c4c541998956144429f82eb0a79065e0cb8199147528be5178adc81e303c40af8c1c96c7118c2d84a35885a10bc1f540ab81560552468c3df07ae10c2456c4911402084230dc3ef1469185611c8c528c031fcc11b88d089ef13dc5b1454987be0f5c219454787b20f442184223898a088a233c4670c01046608c8a6b022e29ea27bcb79063a2dca256c4a909ed0dde0828165073e04b214cc14705310d562a4854705fe0d541bb861b0c29127e256849f07d511ae143846b0ad914be20982b883230e740c8451b8a5e2ff4456410d821a146c12f447784ea0e3c61484769a3f100425b45c393ce319c49243a3846a170a1c3c10d070d0dfe1d1837e9a3b144c28b83ea91b30eec1db836b11b1346e006801f01a132e60048cb8898f104426383ea9a330c8c5054d17806e302268ac1150bf610fe3108392853f00f45d0406f87760edc037843f053d34061668d010879344e2e089469a23004c0684d0b87760edc68541298252309a21ec3b70879343e1db83b908f60a82306c3b7077211ec18c8d0f0c1a0a82687c3b70a460c641c8443d8a460e42166c3bb076e10f41664d0d83462e8a685c06d059d342608a8d050c1a0e4a683c115072534161db83b9014e0c0a681c2cf1a0317a430e4363828e0d8a20fc285098a15b202bc057083d123626184f883272e540c9441f883e0af2241c48303e1122624684890ad9120e04881cc8903120c240856c99ff06ac0344be7835a229a295c505071214aa5dfc16104e60a3a312c16117cd130606580cd106107a60b08265051d023e04781e8897f130425f83ea85a315ec1688625177d33f6148813d0baa169c6174cfb82c208b460e8bb099f316141268638976b05845da464782c202342bd84630c8d2ed65da809e9913035c6444c2f82ba30ba67bc55308e90d9e2618366872f0c9c5d585e1072d) (ReplayFast.packedGroup 6 0xa9e32b80210dda1c5c399864704ab108c65140fd8cae03f433686ff0566192c38140fd8cae057c13c82550dce19ac04680fd013d095600b800f00ca06fe0c181b2803b007400b800f00ca06fc5b3802109d6065401084d305460aa45218a3f149a28a42ee81cf88f62e120dfc017001e019460c401d803a0174333401d80ba00740a183e3039e19b40df8254851b158c29f425585460a9457782c315d903f60af80210b260d8437683b901ae163c07e80f90de2189c35441438cae08b40a1802106c21bb41b182a9054e0e1c3788017001e01945b3836f0dd60bfc52142238dce1bd4335802106c21bb41b182b30c95050e11182290cae08dc331802103fe2dec0c181428447008415282a90c7e195c11b82a7070e08a411181ff16f6060c36a86d317ca2d9c1b786cf0d9a017417f8a5a844708a401081ff0287088c0a6801d07c6072c12d40f7898a0892010c255028603dc0108017001e0a34349868d0e1e09841d680d10d0e272c1c5806514a62d92146c255075a0d4400b800f00ca0a3415282a90c7e09541bf82f901ee00844e585b305f6098406882f7017e0c8439c867f07160174513432185460a942128cc1062e2a9a17dc14305f21c0c17d866c851b09540a182f901ee005c00783ad139601941468add0e021c0c336868d05f701741d5428d86a2005c007825500ca272c1d682a5055218fc0a182f901ee008415180d105ee0a34349870f0d3a0e2c66042f78042003c068866e851b16cc15182a50552289405f8aa284c314442bf83b104c1095612a82f9054a0aa41a8863f0d421d0437c85a90d050956146814309ee0e3c283825505f60c840a182f9054a0aa439c835108c618fc387846f0de1095617c8321077615c428283e707aa03dc25b828d092e0e241d482fb0a5619241d0825505ee16dc25d851b17120dd41d9451b85f20f9c1ea80f7096e0a3424b838905f60bac3a842fb89ee0a341c48521071e0be424b857106420eec1f383d501ee12dc0a189cb0a0e0bec39c8463084a28744bd4507854e0aa41c386270d5913de14682f9092e0f9c1ea80f7096e005c151800f054a272c0328b6d077a2d9a1d9c2f9054e0aa41de89cb14a22e0a1d4ca11077a28621d0c2a3054a0aa427b83bd16f90dd615282a90c7e03dc1b84321851a0f9c1ea80f7096e050c17c82a705521c744e587210dfe109424b838717161c6c1de8b82851b03dc38a82f901ee1cb42b882a9054e050c38083870e4e141407b8d3505520a9c0a18701070e1c9c1db832105f20e84394427b8bbe2eaa12ac2a717020ef45bf414381ee0a9415483510c7e050c2d986928287050c15282a906a218fc31382f904aa09ec32b4281845204ca13dc507051209a4371827b02c2057c32e427b892e15c4146851b0baa0e2431e82fb188d050e17c82550ae2050c07b86b50e16195c13486870476057c6218c4684ab0a9415482550c7e0d4212ac28102861afc31382550ca21a0a0a1c2f90502050c1ba827b0aee1d021bac2a70552140c2848c9f0e7909ee14081430e420a040a187410502050c34183bb05f20a040a18ae904f6118c07c8159011a155c39b86a082870dd407b869306ea03e413d80f70e4a055c17c86570e2a2eec1dd85d914ee050a1bac26f05f204441f383d501ee0a0425b80210546003c154849701a22a82140c37f05020d4607b8017001e0dc45bc428184f60a04284837513960eb407e83b705f20a9415483510c7e0ea41d985b385f203dc33a87290dd616a62bb8b768767005c007806504f60ecc33f8709196e109432b84bb04ca306a1d9c08d02ba01741d586f501aa08d42d98bb087570a8c15282a9084a330452b831714c50ea61db82f90d3a1a2c2bb83a188c61094307437586ea0be407b86b30ce6246c1b886910e3a0d442bb842507462aa21bac28105f203dc00b82a3054a1c541c583ad0e3a272c2128cc116d630b4529432185f203dc15282a906410a0617c87390aee03dc39382a505520eb433d89cb0e36109414082b30e6218fc37883a30d310c8625c84bb0c2d0bee15282a9097212ec63142f981ee1cac1f383d513960be425b874305f61cec31386bd071e0e6c01082a3001e0a945b680d106410bee17c874307ce0f5407b84b713961cac00b82a3054a0aa41c4869f05f62db41908c2d14d21a0217dc017001e0ef45bc42f98e3e0eb41bf89cb0e7e2ab400b800f054a0aa417c80650dee18fc2f842f98d3e005c151800f054a1a04032805d05f2295452e82c114cd0be6340815d011a035413e837f0e760edc07b872b07161af456e870701fa0bec2c783750b4a2fdc51240f781ee1c7c07b86810d3e1ae41d0873b002e003c15282a70afe0ea417c873500ca01741598d3314b10d8e02e866a81ef0f8c1ee80f70d720f541f3857f07520be434a8733084a34b435c857f07520be44e583a1054e19e4552805d14bd0be615282a906d60d8c1e240f786a203dc35c83a9180903de1d586b907420a8c15480d7096a03dc35d815705f216941d4834d017a34c407742f98c261ae407b83a119161c6a07bc6b9096a035c1d584b907720ecc330865704f215e411d8c5b01e62ee42d285a70b9215fc1d4853f0a0614442dc80f70b1e0be437f82670d6503de07d80f687670ecc2d285a90c86184c64484b90cae15e411d890687671ae406b8657096a)) (q (ReplayFast.packedGroup 6 0x7f21d9c62107210d161a28c5e818b17a430480c48757105421a43a992de0b621d0c5c117210e1e212842910010dfe1f78031055905f60be8b9086eb001c688427984f202340e781610f6102660ae809886c70ebc628436192021e64134879a86a3116c22e825a864312bc25081fc85ff130c27d42fd87fe117a02ac0551345088e111812a80fb01f422881ca85f70d0c17cc4ab06e1041e0838be08133023406b805d0232026217bc39906d60f140a38c32855f057402e864d19650aa620b8cf2801f003c69342a5801e129a151c00f17f50a660078a34852f003c24f427d801e3472131c00f098d09760078cec81ff003c07f425b801e12fa12bc00f098109460078962849b003c4ac4201801e0802120c00f138508c60078bbc844f003c5ea4223801e307a10fc00f178d08660078bc281bb003c06e4023801e008a0fec00f07d505c60b8816d048a2dea0fdc1510ad905fe18b817e83f309d45b941d5811a18920cdc40115e503be077819a8383143c64e41bf87f230720cec3fd0c3505ee1f88d0c82eb0584650411f801e0794002883081fb0a243cb40ef834228ca031c0fd155e2ae40ce8a28801b00340df401b96360c5c58a401594ea0744536400d803607ec5d7817501de018c00a816d001a2e32031c0630d9103be0b8816f03f60abc077811f02f60994382411f82ea05c40b781fb055e047a077c17502e205bc0fd82af01de047e03182650d8d018e00a816d001a018a077c57902e205b40e0811f0cb6057c11d8ca10baa18f40778669044e090c33b8c410421047e08f82290795047e002808b02da326408f41c18af200140b6867d0d36022c0b0823b05221754077811f0de60164653417b83f605c4255824f0421018e031819e82eb05c40fd88d10956084427a816f15860744578401b803605c40b781fb055e05d40bd81c10d5d05ee0ba865f02e205bc0fd82af0d5600140b68133192e092c67586a70d0a05ec351401b803600340ea417583f207f40ba420f8afe301a0fec26b02e205bc0fd82af179a070437d417b82f6016c0fe8257146107f6002816d02de05ec02d8a2c83f70f5c1f2816f08be2e4a0eac08702e9073e2ba8bbe838702345da401782c215ec00b41c184ca09c43554197844e0dc206cc57b19f5007e0b08bee800b00140b6816f091e07bc2b38c3101b2065c1d78015135a158c3b48153011215741f4801f07ae003462781c106222e840ea806506e22c9c1eb816d07be10d427a81b2832f05bc16f82e115cd0366002848f0ace30c40b7816d03de05240a780890ac615741f4801f002a0f5c00d83e5001a070c06c82d907360e0c1e28bdf06b20b6c1b68ca9032d0366002848f02da05bc0f780890292159c61881c302a6053c2b183e9003e00540e783850622075406c86710cfa19a45b1867681b30014247816f02da07bc0a481cf002a158c0a789ad070a02242b38c31038605c4131846103f60ee40fe8159041e1b9438986fd0e3209f425e80d901f20e2c28483550aad083e1f4801f062216c437786e90716173a0fec6b10b621a9a0fdc005091e05b40b781ef011205242b38c310386073c2b1814f002a054c1f4801f070a0c440ea87230d6e1cbc1c581f901022a0a0fcc01b001a021a0eac5671969073e176816f05d62b9a0e1c55d189a0706230801507ae05b4006836f06d632a4032819f036e1b4436585b10d85001600281bf82de05d41778b9282eb05bc61c4005800a1b6c13282730db206fc37041738b5a174c14541638a1e14fa002c21f0dae1a240b986df046a0014360821902e20f5c1f2816f049608441078acd15ee058c0ea845f16b505ce00286c1043e1b5c10c8171003605b4006858504a2199431c86a5010e02045398a8b042e2a22002c689043e1b5c10c81cf0db219641188223049a065410c81f9043205bc575817302ea19640e786d90432087c36b81c30382090412d81fd03f6001212dc17115f9090610c816d15bd088e0b8816d02de2b345aa8af704462b9210fc24102e205b4110821f0ab60a62111c1c3038207f40fd817502e600120b1c4b502c6346a10cc1cf0db209b413586e1175e1a920fcc6c10dbe1b742a4842715a1073e0b8816f04b6051414b825c837f05c40b782ae823f15e45da4119856617fc30982fd0aa6305a077c4bb01aa169c2e5863d01de086426b80bd1895027e1ac8c2280cf1384274856c804330b45d68049008e08ca00ec1190f75005e4cf8ca0801f019c697800f05460a9400b85c50546003c58182a91612065401084d309d62c4c2ee81cf1571005e1278020801f027c1ea83e308be007400b82a3001e0a9403286a10d3a116461f409f813e007434e409f8cae15ec0df816106fe088c17b85d90b5e166408f8b6700b2027c54f81f8823f195c0b0801d00420dbc34c86930d0e09c404080fb0716047a17bc6570af6007462c82710d0d0a9e1de82f484470dfc0108361003a0f9c00b83d507c60f7400789f500ca1a6434a869305fe0a8c15282a914862cd41618b28837f007432e4067802e0f5415183dd001e0a9421a8066832f019459341438afa2faa07ec197145d007600e8017001e019432b8289045a08dc5ee86c50cc60acc02e82a51481007600b800f00ca050c114801d0cae08b407e81bf06c503f632b8017001e019415282a901fa1c24153863f0445) (ReplayFast.packedGroup 6 0x2c540ee8a7c801f337c1f0800e899303fc0974445888a0bf21cec447101630020b1c57f073a058a0f6c1ed1935060e0c18c82883b156c20e44bb8816229c031425189920942229c92b020a19720c0cad7156229bc0c0845313d90d760058c7a833b19340ce8ad507da2b4a05ac35d06b602d2233c31f1581035625d80d50a890eae127806886cb1d943b6878308ce1e320d6c1ad07550d2e1a5836506250d361b5834c8cd333bc04982ba8ccf0dac61544938a6214d4678436589260d3a1a6c34d0a960d92332cb2916660c64596466399ba0c6c6704661957a2cbc0d28a3e8cbf048c1ba465d97c624ac1ed80c48cb72b145a581a5148d19662208ae30ad90a362ae828c8caf02cc57d436592a2084a093c41d06c9048e093812302a9065e0cb82528c6727ac319401f904e20643a9801f103d19465fe854e8c9b06741fd83f116dd192e1b682ba8c9304141c0441d8ac2159c2b484ca8623124420e83108c8728f458a82c3162d0f7e03b83de8c73002c6094627898631fa312c2bb1a4631fa30dc7530f0e0e343c546158af233ea2e5c89b045a231a2dbc235047622222d0cc8306e113f65928b230a462c7a0ecc5e30c52076226bc08101fb03f4402879b046a206a258c4d704e61df41328772836706cc12d426d8c2a1f6413687c8815f084405782148837100c630436186c216dc3ec82670f99089602b822486930b9c5a242f386922da215cc2bf19de2f1205ac0b502a9096e15c825b09fa34a425884ab083626041798b4488372d1414f8c4484b716945cc83ff02de096a178c9eb03f90ae615c82e705e20ae2179c2f30b410ae621c8b44844b320c15c89c708360892296cb0b0b96068c296461584e609943e64221899208821e8ca2903c2287a12dc43907a2096c17e4433880210ca2f8c44b089e18b2215c5d70c6210aa2a7c15f194114b60d08a6488e3153c296442b88b211c21f0c3e108550e0e1c185f1119209bc45246018a1614fa1c1c5f104ea099c45a427d84ea227a05bc27d070502ce05980b688bf1014220853108bd14ae299850f04c60bd20fdca95062e2a5a05ac1fb01691136224844c84b7096c51144358afa14fa142c2850a550f665f886150c010f461ec83d1086918665928a9306522c5230bc07d15cd184e5a48b2b06462d0a2f8c811105609a440c442b87a6117a1c3c387105a10ac3ff45dd844e07d22dcca85158e0774590443b88760052015cb0914f22c1c586802b1521123e67b801482db11740b64279877609e2007c00d001d0a8e24782a2849b133c126410981220422012c179004911de2ba84768b6709c430c45b1865a31e22d2c5b11639152615284fa816f02dc0aa4509999a004465e434d869a084a244c7fb04ea215a05ac0b50911132e284856c883b121410940cb8196033401140f381ae03cc08c85a4804b009420e4451914a09ac40c415182a21142015c31b0055123615c848d09861522210c4cb08410f3e1e783db096d129e2d985b9101a09b440e448d894e123466345cf926626bc0f089688b972b640d38a2a8b930b1c52545c5964228f41638b148b73099413988148b6f0d843d245b384e209dc13588a88b632d1c0ef8ac28b5b28a455f82c31579075e1738b2683a326640e88968802b30e400a81dd03ae2aca2c7cc710b1d16765808a7903ba2ae20f1c1e3157629ec0f08b228b1f266461d89328b0b00c4547430d86de0db416f83c303820c32029c15300a607d20c9c1930365159603c81cc8aaf0ffc29e4193882a064a064c0e90191154e2b3855d09f5145628a85190531152622083208a7b110422f434d98ea0d32072c01101c903061f880c08a5713242b64529848a0c8427c425d80220972290c05d0eb9050e26282450285052e1fe814a8a371ddc3a5822d0ed50976003825c8a13302c26581fc81570f0c1de836b015513365e582f485530aa415e44c9899a13240fe450789761f02282c40709620a52102c1cd07c20812226c44d0ad907c667b81f089ef111c0fe40e580320392055c15506e202ac07280b5069913ce03c85b489cb1394279856c89d3293c5ab82c316b11376433822d0f71135e3b8826d0ef9131e29f856108420862039c073010d130622081fc897f12ac2be853c84bb004c12e44af829e052409644a78ac2156427c449f893e09cc138882a893f232413b8818891712042458212850f0ffc223845f050e07ac20a843107cf096c10f414b864a052a1e5c5230a522c920f7cc5d03de12c41f38229191e0f2a0f7c2e9080610c41ec82e700d22eb40f78ab481ef03dc02480648143222c3e180a088df2304116889481ef03dc112841108610f9e4d983e688a315941c2442799a22cea207c3fb17450f9e17482e7173d0df6573837d17950f2e62e82e705d20f9c1a08c44852f0a5c1e543eb9106233416888f487cf2a3c53581e1153907be00681af0362317401c8065175a004c023825d03de159c2078cc908960dbc14b8c5483a72afc57781d314fd0df662b896686f70df4131c44d05b107ee1bd81fa818b09f41c2402b814e045401580c50b3a031a0f9c26309b904260e28109180607ca1f2c3ff19ad07de2bf83ad0789047e08f81f687c704840aa43df80f20552100c24304010f765428a7d058e0b0450f8b9b14fd0f5667284b68797096c27d416d82da14c429a845b083a)))) (q (q (q (ReplayFast.packedGroup 6 0x72c6008511050a0f0c0e2415788ba049c638816f02ae0f0c0f881f70a2208642da818d038907de1d6857f0a7d07c60ab866901220eb42bf845d02de131a0abc233024d03962bf845d18e2111c0b784cb05fa1084288835f0786088a06cc67d124d02ce0ab815902b61d22048c3ad0afe049c638844702de0f0c06c8287016615942da8223012203942b181f081cb15fc22e8cf113d612ac271836d061a13dc10180e4824f07dc0a4832f0afe0d2406c816f050e31c400e860708ba33c44f58126816711742888cf113d602ca06ccc71088e05bc600846d0a2227ac06c41f783ee0cbe0f289808623015c65542fd88ba086426542fb832a01a2171c36d06cd074e29d83f30582074a14acb2d02fa2b12135c0dd0951033e06782ef04d5033e0678c2684db32e461341d189fa0f2c292415184da017425840cd98e60742057c34118be0a541e9806906ba00dc06880650092011c1d7804b175a30241eb816502a230f45eb80af049e0dc4066836882a3041450483cd05c60542066c569056e10d2057c0cd015e13142d040a5814a0be608b83250062121a17bc18f05e3012c04a42b9880a124a15bc35d031e32940248047176509761ff8cdf04ba10c2146c56b0aba159c2ab426195320c945a1425d89e2138c2ab424b8372096a111c44707be07320e2c0e507bd070623d8498835301840af857b085206a40e0411f803200240e2811e82ef101c19f829e819306840644131882604be2008908825b0fec01381a102ed03fe1ac852e81eb00dc19740c3835e01a205acba50185025e20084eb0676347c29b853309020bc2042c161012d0146097891b0762150c119805112360f0c1d8812d025e303c44381310afe021400680ff0a82053c22f854314c203d41b680b504460da2119c4b505f1088e25a84b306e20adc10c412f80a20ec4177813080a3014416f805105c2014448d83c30afe0ec4097837b0a8108762f082ac840319942608528812b06d40344051874a014448d83b104c20f0c279812e80a30ec4177808308be150c6078a01040200ec00680dd06d208cc02882b704ae0252100c3b105de246c17d854283cb00740d683ff080a06d40ee804b185a0852066c0cd040202ba0eec1bd04b505d633a817482e314540b841c1846e0a420d6c06904b506ae0458465055d06763018bf2830308ec328417f82ba01742bc823b19fa2ed208cc08d0c0a04642c941278afa0d4422d854881b30ffc1f382d281570c5c0b5407787320c2417b83c50ac23252020c4eb07a90076177858f05de0b9c00e89b300820f9421c84f5166d010600e83ff035a093c2a38cc505a60bf4208857f0ada1444247401d85de0104006801d00ee0d745d683c3077a088c08185b500290106020801d00ee01a412783c1001a117422d80ab041212d4252853106e207f420e846b0ce502ae00e804100ee0d741de83c10ca602ac06c860104250366616828d04b902ae020801d05ce0b7c03b80690496093c1de83c10ca602ac22e8cff001a30b4026866f098d010600e807700d2093c329800d01b20b7c17380690496093c1de8653033a049c05581e505ce337c5e882df00d2065467f8c2d040e00dc197804104ba0dd418a818116322bf458a8b1f157605fc58d418187ba15142dc81dd05820602093cbad087502ae1a680aa81b3083406c4077803a0b9c03b801d00d206ac175845d03ee052409385dd03ea129432e4127824e08243394127803a0b9c22e82df05d600340fb81450382051c22d857f06ba32ac026891f185a049c648831080ef337c5e88caa803b0bbc03b820d001a0d24277801d04860364252816d036d03661e0840508f232bc66f836b0915007603b820d06920ef42778131003a036203bc2ef00ee0b9c12c410195fe28e40d28ab6815704c433d801d103220243a9879f0c2a20a203bc1b706920ef403b8131179a0074055824501b30e1c2dc40ab84a60dbc173867b10321e7c404875301b2209a03bc2ef069200541e083bd07860b9c103844702020ae4146853f073a14442b281cd002232e403b80ab02aa087432642b9888e0b9c66f83bd0786040459382bd00a20ae41b5837488fb11f459845c98b922cc233fc44f0395105e20b8bc08cfb0dac248426b80ea2e4a132c26b101e099440b426b84d609c445141c18382337c062467b94920ef454d43cb8a4e0f2c5a94525969a14945a744f383c613cc00a467995262c6c18f8b148abf245c429446788ce2af221ac2e703c5064e0c981bc84b3015c59340b389561174059420589d610e2059c00d043210d203cc0790166096410244a9883a0da222fc55f18410ea62548cd880f702e403d43798ac2156422f407b80f60de41d446778ade0f1233ac42517f9141e25c850687e70fcc5634673873a00520e8c1d1133913460af81610e95130619183171681122e24584d1098101c603880948ce31d143cd466d8f7a1f3a1c4c3890ea914a659e831d169d05c60b8852888df19b423746278afe1dea2eec00d0bb9173e2c186268b1f163c2e741ed889607b2329c24300d10dee03d837a89ef05bc27b40ab86de02aa246c653091914a6262852887ab10041ea447782be11da2a2c5451579114e22983d317c519be661865c8cdb08ec3d144dd89ba21ca335c265102119761468cae8c9b07d40f8814f17c103f600e80fc8a8b) (ReplayFast.packedGroup 6 0x1884088839484f701ec10e8143066a106c4a1806f128a0b6c49d82cd1a2617f210ec2e9028701bc0a189e712e2077c4e84157859a27720a1c143057601bc4da8323142e25fc0ef89d682870aec0ab814300520ca403782e1043a285c16789fa843b26d41fc82ad0bc6188403783b7043a0e4429389d882af0aec03d806f136a24e44f3827b13c5050e15d807b00de26d40a1893913ce278c0ab827b9a020b844ee41578286244415d89e300f624e44da8327063227844a7815713bd050e15d89b507d209ec191831d028634644908a0302af30b407a8049008e055a13dc3e9057601bc13d8a1712fe00cc16783da84f70fa403789b507da00c410e827b124910860ca817c84f701bc4da8031043a108450d80c3132e00d460489f3008a162413d4421806a26d4018821d00de0b0460489f287db0fa41f6806f136a261c4a48903087a30b4141861d009a25942c4804512e90fb603789b5006608744b0802112490fa64da82bb00f625041918329006624b21edc2e113f508761fc821c865326d41fc807b00de25144a0821d843a10f2167c97305990aee176807b125a01ec037894503be24da022c3bb07720112123c1e112fd01ee123807a850307844a4424783c225aa036c06d07760edc681843680f701bc4d8405586b20aec03d83c300a901be173806f134106fe4f282c5122101be0df806f05be26d41dd83b707f2091c0368299059e0c5418e83230bfa1704175814314060a044f78b9d06b20f6c1f482bf08a60dd2140c2c3124201a44bf81951721091e1778934837f01bc17382ef136a0bac4d083f91a320a6449f406f80de0b9c16f82ef136a24ec4ee8955037e0bac4fd41bf876e06fc19185df0bc618243108d0f072627dc088824713d20b0c48a80f50501091e2108323037e177c3048d0f13ee147c4fc83e1173901be17382df05de26d41db824700de2774194842a80df26d417782df05ce091c03783ed085210ec03783ed048e10a421a4437876e341a123c3b712720ca41758bab1282178c3108393022e24da037c43f086e24e449d894307fe0bac5d589410bbe178c2f4862100de091c498851f130110de21f83b7086e2774215c2eb175627ec21585e2887f0ca421dc32705d6278a21bc43507f20a6221ac3b705d6342c68a89e28857045421f442986520a62210c3b7037e0c8c30f42999a1617d44f6428187f200b415685df0bd2342c4fc41a78502240c0d389828503068c0d0892284e30db42c182fe848f0edc1c8414386460ca44ae40ed80ba0a945fa80ec81a7015415d40058ec61edc123800501a608a4140886d045a08dc432882f098a21f42bd8143084610b42178299110232ec10f846108ea18dc13885db18b10a660a1842310fa1d8c140886d0856073a0a1c28110da21f42bd80d30f6e08b4432876302ba091c0a1888104e6073c22c82990ba62b3c24a84708533091c06987b7050221b41168865098a08a42c184f885030a04069c8770ec602343db815d048e017415280f30b2a164c43d85a70bfe21f44c58c2f0562034c171429785322f4a123c87f0ec621dc3db815d10fa15dc388817f105e091c436427190da21a4401826900a22202123c1330ec6091c43285a90f6d0336138866a80130a5c06683ad0afe108417385410a1a14440e68009096a2e82210c3ad0afe1084173854088430a5c1bc8b92881b12940b643f389ae1d1a14bc3ad05ce150a0c3c187052d0f9e51d8b0f058a2c12066c45d075a101c2a1402b819a00aa0e2c0cd03890ade06682b684bb033412e42b9819a0ae204bc0cd012d01e60668078832703340c943e3819a18ca1efc0cd0cbd048e066812287bb033432b43d7819a19621e9c0cd0be10f36066853c86f303341bc43cb819a11321d8c0cd09190e9606684ca85530334154439d819a13921c3c0cd17290156066805480cf0334033437b819a11021b4c0cd197d0d7e0668480869b03346634349819a27aa1a0c0cd0799087e066821e865f03343164155819a15b2056c0cd02a901f6056819b00f90c36275832d07a902b606683c10a1e01f44f5840101590c26619830915e90c160de80cd061a05bc18283d483f323b447888c503f2209a186c25b09d610dc68f43058be2128414c414b95262c7c58a814b15750bf619f8bfe85f3262426642a582ba2fe214bc4830bb905b6066816c850f129c58e4285894a12cc0fe425989fe10bc14b423394423204521419f832a01a40cf4231819a0ffc27384df085a1104152853c844f089c2db87bf045e1f42113c5cb0fd1088e1fb83f116a107062de862903810866237866d0fc502ce05985810ce10336066858e81a30d74068420386b20ce20fbc3f505f107c60ad849a83d7186c3ab838b0f2106760ce8c8a83af06846354021819a00820e5c0cd0461072633f864e80fb15fc03e407786d601da0c6c1eb0a11021e01d808702af049406683e28217065425d40e597b6189206cc5310a55024600684c880fb143c2064053884606f2015c1c9039a014c1ef401180220eb422e802b0cba049c173809104b20392015cc71088e11740b7841d0afe14c42b6812706d60db41d68051179a12940b68227186e072c600807d073a042c00e83051972036407e802a80230044334809103ad00460ab8091088e072c00889ad03ad055e2bf845d024e31c4223816f02ae)) (q (ReplayFast.packedGroup 6 0x10e00089e1027e02a4305858b008a263402182831221010e03783bb0772010c162829d13ca1024097413f80de082c4db412b85da278a089c2e900050436001806f018e082c17489b6818f000c174894e8003000c0008317018e0bb450540c780020c5c18f80c70152184430585c10b16030a063c003018e0bb4037820b1379031e00182ed12b901b615b8002800300042ef85e70b1218242e082c3008a0b0468280c680030edc1dc806d06060a8400083c9055901b6308860b0b82162c161804500da0b04063c00b01870b04022800300de030c0638189129603b61a182b6818f257c141899481870114161890501860b0449140c380de1004275802d114e249448181950066333a036c60b0b16011416186110b8201bc160800b00da248c482840109d600b44538925032a0fd45d1890280db00c4160860b0b1618442e0806d130601a41fe80bd832a2e8a036c045018600b416a8996805b0bbc001400b923a26440618a0c8007044c16e80bd0006256c00180ed017a24d41dd800b020a00b403b806d103d00b605e800b020a000c49a83bb077201b4410400b805a000c089893512ce002c036c1151415002e076800b126a0a6c2f18621076e0e4c0ed899a805b000c08982df141d000e0768113126a002c1db89ab000600b408a83930c3a188430485e302560a6c16f811313e60154503402d817a002c0378953021a23fc163813112bd000e49a800b022602f4037806d0006257c16f89610536050c2ef4003926a002c01683bb076e0ee408a83930c3a188c31085890b46178c4f683c7053a000c063410d878201bc02689ad123e2edc32582a906be0dac46c850f096d03b6005813f064a0c7c5058a03028227bc086800b027e0c94505806f062a24d427580410572091c076413f817a002c4ae895b062e255c0a0895300da04fc4af41438b120b0c02288ff0312252a0a0c055022504fe03780bd126a256c18a84eb00820ae414080ec8227044c05e8935001601bc1db813f13f625544fc8115064a07841c986210bc60dfc14d89fd13fe13ac15c830c827f044c05e8935001600b403783b70772342c2fd85e90b1a18842ef813f02820b3c14c816b056a0f24150814309d60ae418689788287002c49a829907de02f450a843712bd050608980bd00160c540a1895d062e255c107895f058e23fc160814112a5083e089800b0556083c0374143862a044c00582ab00de0c9418f8a0302862854107c04109d60ae417a41438226002c1638921058227bc0a0c359123d04fe05e800b126a282c4ad8325086d04ee18f8d0482270e6c08983bb076e0ebc4114113877a02f44ad89350226275209cc2c1143504360368a1481db02f40058961064a285a05ec06f01da0d1c1a180bd021a01dc13d410d80de03b41a383430b0e0cdc1dd83b707721f7c46f88bd174e04341168892821b0eec1db806f068e0d0c2c388bd021a155409c82f308aa11cc47140ed87760edc07683bd07360ebc3ef878106ea0174616891c81db02f41dd83b7027204fc0a0813b0fbe03b43c0413b821a01bc1dd854b14120dd41068c2d02660994005893513a627044b6890d1a16068408ec3a10bf904360a182df043a02f4037820d04d2083c504810d027604741ba8bdb0b9e0f3c15e411d82860b7c1348a0906ea047209dc06f092a15441dd813b027215341dc88d71042238413788aa84d3259c573411d85be01bc1068133028608741dd820f021a0abc5af811d0fb622e41c18891045a270208ec21d00de043416f820f041a04cc05e84950aa20eec09d81390a9a09f4134881711861d3408e427d80de12542a883bb027604e42a6879d0fca0d8408e4269843a01bc106814302660b7c10782af16be043400582ab077609a4412889704fa0aea134c21d00de08340a1813305be083c1578b5f021a002c15584950aa20eec09d8477101e201c13482bb845a30b427442af80de12542a883bb02760ee446b882111761f7423b88e082870b7405e806f066e0d0c13d83bb076e161c03b88e3117a1e040a183c5028e1f7c690817f11c9050e2aa83bb076e05042c188e5055e1f7a03bc0770ab6050a13dc3bb027204fc0a083b90efe03b43ee426f84de047210ec20b00dd01b6160800b926a268410e806f18ca0b9416d82e704f6002c62f8333062a01b40f042b5856a25820f0c3b713f6255468489f680db342c2fd858d129a01b46828a02801701bc632800b05022582005c2e500160ad40f0897f00da25da15aca1700da27fa005c06f080e0c545d0800b056a25fc0f08a16856b0c54037831b056a0c1c2428bdf06120d6415d82c503c2170a184c1e1141d0c1e0f08a06857707844f942b580de240c4be8979058a12145ef835912e909ee50d81e1130508764d082db134224d44d3806f05ca319417389b100de0eec1db82b503c217ec4a4897f0c4204540368395062a147c020897c82871564184406786f232bc033847882570c6c6824105873e04140b2812a815311fc054830682230edc192803107ea223207ac5ed0bf20b3203dc443065d01be03d8143043a01bc172894080df01ec10e80f5125201bc4a28143136a0c9c68082db127503d610e807b01ea24f40378945028626d4172860d128103d60a1807b00de08744a289b5076e24b413d88fb05ca0b6c4a0893b0a460b3449f85fb01ea) (ReplayFast.packedGroup 6 0x77c321400b803a13d42a38b9303c206a45c984f5001630a466a854708460ef41e181d1005607b466482f90212078c170854b0082055c0f68563010e02b464280790425021e114814d14c2097c31c821b03b622743c588f311e216a40a140418396033c04380e106e100ae00584f519aa0ef41e181a9172610e40ca8c29001a151c11481f50056010405e81e2808307445e681e3023a12bc03f82e1153618e42a5829503b607e409b88c902ea23ca005c4f50872065400689b3041a002c04b804103c60ba4064814a8083066c020825c83c326140f140bd84ae02f20d4cb9309ea00342a381a9012e078c606898883530ef42a1416b846e06a209cc57b0271053e19f816a80f3053c03c407786d601da0edc667069d03962c180e480f3051403c40d1811a236a01bc28303b6007401b809506ba03441ff80f704ba0d0c108850b0c4d076e616804b00d20074028825d0369075e3d78761109e03b442b415b979a21040ed80511002056c42e857b03ae076c0288ada83b721044308273108221742bd87ad02be075e147884110ba15ec3af899f1099071e29087aa838320b411d87a0837f089411541b9957a28a41638ac6834f15f41a88154834b0bc44e7406180c21d3a0d1c1c1081d0626200843082f706f42758177880233a20b5c4eb025e00241e740db867a036a0abc31515362f5c10041118a6204420a1c74b0fce1f4449787da818b121419c8331062607f422480c482830db41b14077873201da01fc4eb09ea00fc10a413f8a3a0d2209dc349086104e62bc857511f103360668450826f186c0f5838f071104ae173811d85d2078a08cc7e51186239c32a88e08227141c3e284bd0fdd044629a8154821b06d414181bc8207109c66982c5146d03d611c87af0476210a077c4dd038e218a076c0d702ba017408c40db808e01241ef40c98b5a077c61f407188962b9a027c04f00e1031e1308b2a81870b945a640bd819e09b205dc24d06e1025e275819b0a8e30a404b40b980ea30d2055c407053d02a6298853507c5027e5478a9d03be2a4a037c02d044e2c3409b8b07115e2c22000c0010c1d01b654e8325169901566368b92806700cc2c28abc806700cc0178a94808b012461640438242040c279402d8cc607ec66e4013865a0ce2001c40106be07f2000c9a9000202f4098806e80030004001801300da0004009804513e1004e021802d0186004c01680550086016403783bb027e027c0548a15139a28140d380c9062e257c1a1805703722112054c0450059027e016809f0085004e01680430026027e16389828027010c02c8055002614b404f80ee802700b402a804300260b1c4e64013805a010c0378013018600f61968202802700b402180b101762e442de82c70b9a28344af89bf013e004c074823f132900b602a804300b201bc1dc802d007a04fc4f28971138a278c0d280a913be0cb41ac8203013e0c3c0dc898d01b626dc10b8832815300b401e89e5008625c40d283f100aa271403d802d007a27940218971128e16ec30480a9021901ee07480a7063631aa02ac0ab00f5004e09f806f090a0cb41ac820300aa0c2c00980b90f4e0f3c15f403d807a000a055c043018601bc277813f041a011450a895f015603b450240ab930604ec2c685e301550116163804380de0edc0638043008a240c09f820d124223fc192816b0bc618841c98117121903b6196835906e1011600081111349010e00080030086242c2c889c88087031c000806f008624744898903034e04fc4908b910b7e17940b580ab062a0c9448c88ff090a31a2021c0c701ea010c4be81a3023a000c17089f9059a0112021c001000601bc088804301da254a021c0f50002031c0888975000605ec2df85e502260c940214113818e0dfc07a41118b22000a07ac001000627c42c88922818f0004001806f005a031c633859113b5031e016800300de05dc48840c3858e283205ec001134901ee08989a080db0ba44ed404385da27ba005c40119c50006021800b00020b04506404585de283a021c001005b044c4f0400b8002044c4f0800305c200b4000800b0bda17e450782cd13f1002e2118001058601140054041857214c4197402784821004169807b03f90006013806f00020cb405e80410a3e00b400183b705da010c0a08a17031201b44cb8961008a0c941d985ee8087000c1768027058601bc000832d017a010428f80430186031c02285ed0bf20b3448a89fb00da04444aa40c7920a264c03681111295030e03784eb0802339a013c06f017a13ac01684010226279c06385fd0bee17042c58045131a06244538911032a25c40138cce817b000c05e82ef022604e205ec043022602f44ee80f5025502f60a1804305820fd44fe82cd0bfa17dc2e0858b018601a405e89828287050c16082c31245050e08981be8283044c0a0802d13cd0506161802d124904e609c89e68003044c000800300de277c16082c3140a24640168189140e263c02285ed0bf20b3417089f6818f000c17782e102ae279a021c2e10005000600182e9000100f601e82fd00dd000600080c70086253a063c0c7000227840538d050c16162c022898d025601bc20084eb031200b45f3891113ce2714074897107ee075a095c045131a000c4f282c5122233fc17b40c78002000c02180c7063604aa09fc2ed0005))) (q (q (ReplayFast.packedGroup 6 0xd7400983bd013200e401a837d05e9000e04c803500d2059c0068007085a10bc26f836300e2000c197821f0a320a1a038c069004e10b40068070800f026401c800719560eac07240998756019404c83bf068201a402580d706ba2eb40068095085a009c1cd836305da043c28a832f00e301c4190409980d2019402580d70a0a012402682e30b060d745d6800d078a313c0a28099003210b4013842f09be02f405b80d5186a0bd205ec4850626031405e8154813301a4032804b0131035e00084ef036903561e582d881a71f5c46080ed119902d608a8327016a103a068c76f0efa08b43a740cb87f6068a05fc32f086502ee25183e0816729c41778b108153067c0058ae08147028c01e409b803a078a04cc24f012902062be8080812f32041878210810b1ecc3eb87d316c21f52037c0a919bd00ae00c80011615006e21684df09ce0064000816f07a6096200cc01909da10042188413136600740154019803a0472000c205000204bc20a800d012e10042758ca90032053c01383c1078604ec005801b023e315c288826307aa0bd41a182d7186a33a200dc001025e081420084eb195230a42a38186800304bc102800d012e13ac2a38019004e100400d800101a209440a683c1027e0e0417081e2800313ac00d83d506d602fc0008423010a02cc1b2887900de1fcc3f187ef16c61f12037c87900ba0a942ca85a70be60b241f58bed0566086200dc4eb040a10040068097004e30340288001017e151c00c814f096a02ec0378813003501be2758205001a025c0138c0d00a202fc0008019029e0654106802d1166052a000c0bf040a003404b840109d632a42a3812f0032053c098802700020dac254863f079e05340a3815300a215fc0c88c0d07ba026465c806f04d20bd2037c2e11376002c037409989d608140988401001a04bc1b583cf0afe04ec2a380190952051c0a6863f029e09ac06c80350016064a000c001010b003404b812f003213ac04d805102ca0b5c1e0813f0c920b840824001817e12542118001016602142cf823b0fc21ed45b087dc810b1dd443588bf03561f3a000c09901a202fc2758401092a108c05983c10276140c04280a101de1d1c2bb846304fe06ac0898000810b13642cf8641019618c404240d1825e105427582050a8e003420081ff0486088204cc0bf09d612542118371016602642bb80850c5e18dc31e85db09aa12e425a80d10ef221bc0d587d281a32f240c083608133032c2bc859f013208ec25c87ec8133135432285db0522026414740cb919621c40ce87d480372c7c580801b044d02fe63b8204810b118c042407d88c617ac5f44019890a13ac19684010b6208140138547017e01f42488d25020e006438640bf840a13ac19684010b62009c05f807d1a4902fe028863881370d0c02883ce8133070413388b704761f2a042c57708e902062a984fb1556069c41b40778fce020403b809b179a2312040c0991162034c46287e70196160c05f88270f12020402e819911e2073c2ec85990109026605f882701a61f9c065824f0f12020406888f1095609c4474809911b5034e0b380cb8fce032c3c48c7700ba1e2446281cf0bb2166405f882701020212068c789118a073c2ec85990b5e02fc413808104ee056407c811b010a039c13c88da819723c414980cb118902fe3f38789017e23a407688da817f050406880bf1189034602888f101a615c406840d38fce1e2467c8c9711de31dc44c855f0745034667c88ee81971f9c05fc78902fe23ba04dc0cb104e02fc04d40cb8f1208dc0b0805111e215d414885d90b32075446d409b846e1e240b0809b0b2e175c509828b03e20a44478826711de15bc0cc88b081371e2402d809a817f02043c44085918a0344042408380d22c9a001c00309ce0622013c083001a337c16984a1004d020e15c800d046101de03b80bf0a3e325c041407780ee056c05f851f121e020e5e78069038e28f203bc835017e1d743d5815d00ee21442b88497038e020a05fc85f019612ac5e6883f00a21ffc3d5807710a21d740b18859071603ec05f827110aa035c1aa85b2817f217c06584ab00a21ffc03b885102c621641c58229017e144400e84be817f2f3441f87ab00ee214442f80510ffe02fc3ae815d10722be40b987a881972f3442f87ab00ee214441f80510ffe0f640ad8579017e071c07840778eba2f3441f87ab00ee05fc0ad407780ee032c42a836b06a6051c2618367095a0f941d440cb838e01a43d58bcd0196056c1b78a448197195441f407780ee2f3441f40778196217c144857501a61ffc1c680770aea034c3ff875d02c20a24425808d0f56071c18080f302b608a4624836f098a32c2069c28910961d744fa81c707b2070a065c3a700d2071c52340c981b630b205ec5130a2e0a5a043cb7503fe32b40c58b970a3205c2041c23501a901e65ec804f05ad01de03c808300ee20f442c875b04ea2e1c424407780ee20ec3ac885509122e1c42340838ff601dc3fe407990b601dc42b404f809e0bbc2d2404f819e013c1b8804f09ea0484092802105d2034c593404f819e00ec0068083010e008403c8121024a02b4027800b036d021e5e6836d040e0034090812504a6065c071838706d2032a041c08301b901e601d800d0242049404180dd04ae02b2020c023030a0a8a015cc3f0b5a) (ReplayFast.packedGroup 6 0x77c5ae40158b8a077c0dc40138062078a007c00907c2009c1bc82e700ce0dac1e0800e801b1fac22c80768013002400681e300a218ac0c7801700a200541368639002600ac063802d000200e601e8b268057005c25984ab00a200541368013001a00a403b8457013e00ac0ca810b003e08242e281010cc2029432d402b801a014400a826d013e004c14a802b0b8a045c3fc805105263034066402b802e12cc255801919d1005e009800d0a850056009800d11f9004e017800d803a003425582b90a72004c00a840d0495005600684b5001a14e400982ef06f2101425582b905ce15fc00e837108b601040248073009a01b40dd8082801b0034008c01d042900362bf801105d60f140a28c53003a0bbc00a8a710afe06b417583c5028e0794099805108b6003402583f3150100562da8bad024d004601b82ef00220052001c051179a000c01580390f2a23e446a803f002e239a01fc229046e08b40ad88a111ce1e5402e815d01da181447b85930306320c2e3808f110900e60158003179a014401c88d30efa06ac2d48875111e015411480f50306046407688ce807301440018139005600e40bf87928073057c11d8675052100ae0018bcd02ca01443fa87d90e9e1fdc2bd81610fca0ebc3888357011a019400b87af0fe218d4114822f0b3233d43e3809d099e01fc06f8090800727d4028800300561fac02e878a805700fc127800300b22f340288039008a01743be87931616057c2a7836d077a17543c78b0d0b4e08f431d82b1064e0f9c0158b12808b1fd43ec80570e9d00e6001803f008a000c01f8bcd00a21d3c3ec87f502821f943f88463170e2dc40a880390f8d011602c8bcd00a203ac02e877d0f2603442bd803909621dcc5e485d10bae171c318878503ce118c3b3825508e9000e01f80470006017c51d8061148a0db41de8a4700c600a40228a3f00a60c9418b823280c70b9c0bd805280c327d45e68051119208b444e805113ea00e445a8bcd119201dc2bd878b09a22e3c0f4405f849e00fa029ca4d147e29141918c14808b0ba41e84003807e093c4fa805100fa000c02282710f1623ac07688dc808f27d402887eb00a6017c0958045800609c44fa867b185a01140238123012e080202fc0510fea1d3c5e6805f0fb1014e028874f179a1f643fa805300bf08a402bc0170fc9014e01f805300a21fd43a78bcd0fb2191c3f2403f979a015c0d6836d00d227d402883bd03ae017c523840b00c6000401f8179149a28fc1918077119205ac3f5405f80be018202bc06900a209140b283af06c6050403c800b03ae02a402b806f038a06340e6844f073901be00e810280db105c1eb82a680d7029c0fb402f85da078a014c06b16a600a4525802f168e0004034820d021901ae0148a4b005e2d1c0348195159201ac5a881ef01922cc40be8323169901ae0148a4b005e2d1c68b8b3b015e0b04598404f809e00c601d806b172500a6014811d166100a602c82ab058e30fc5a38b51000203fc5a98b3f063a2b24014800116a60fe415685e70b8204b40368b10805f00c408e8b31005e2d4400c847d15922d1c036c421026900be08e802f0b9100c65a38031153a00bc5258b1101d22b240d0806d16a2088c1628b3b05d20b945438b4d00f602d408a8b3f16a6028c060406d805e292c5888ac9034200c454e80e90002100c5a98ce909a6032c59f832b18de2a1c05a80c280632c440178a4b166217245a8800108fa2b240d0817c805f2d1c01781ef006100be0348195153a2d44564802f13720474036403180da179c2e08a9d16622b24018800116a60bec207403195922a740188b5105f605a2036cb31153a2eac5a9800116a20dfc1de806c803f006400081ac801f0d34593400585ce02041ff8cdf08620a3466d8583083e11141b18583003a0bfc4c08cdb00de0f8422a82eb0166184c608814502920e14007834b000a127c03b801f0a3611945d4808b0ae62322040ccdf19562f445a2407d83de069202ac4250aee015431b864509b501562cd85ab054a04f461740258032009201cc24900a9009e013803880f7068403d40738a6a14c4235804c80df0074099403986f200e405f832f00dd019e202806680e3007412d802703b901962318cb2801b00340404055801a021a026c00d0509012e00682508093003420e4041801a0e9201cc00d048100d600680dc804700340114025800206ca003c013068a001c00183ad074e0f3c5e883d51955004e0038069002606c40128065009a00d41748caa806b026c0094025802600d404d4013804a07bc0094025800e069418880948027001c2c380250026000c0348423035e009c0c48ccb05ea1044165861703ea309404481490142086433b807c8027001c0018bad00d212540068059006a0bdc2c88013084606bc200854701ee07cc077874701420b4404281ab01a500960038b0a80270d745d68069001a00d417b8ccb0081001e009800703c5004e1e1818f0682011c0258049006a001c0098c3d00e5004e2348054800f0f04000800306ba003400e8405012a001c009835b0b620dec08884190509001e000801d05ee04cc04a8405077a0f04633800300ae001c1bc80bb004a13dc0e94007806e000400e82f706e218fc00e847900a203f42ce400380d2160c00184e101ae001c20283cd093a05b2003c00306da)) (q (ReplayFast.packedGroup 4 0x40018005000e00dc0084007801200040018005003a04cc66f82e704ba06f41e08083151a0ec40df40038002000c003800e8007000400483e1004e007459c82f700e100060f182e90006002c5c98001001a2d1400c801f003605da006c007001500060018017013e002c000832d067600540068069032a052a001c00b03c602ac014800308b201dc00581e30b4a0004009801500420d7401183771a49005600a80288027002c0008b9303c6004c31c80b90072008a006c02903be0032001c1e31726009400180b8804b002c5c980090056006400f8025060a105400d81888057078c01482e90029008e04f80290cf2077c233400d95762af4562806b1581002e0f18b9300ea00a40118c87017200540f18b9300ea008c643800d002e00bc1a7800b0429008e0068003076a074200bc0cf03c500360f18b9300ea0034009812903a2000a006c017005a00a4004809f023a1404019800d00ee11643c5803115762af456081d905a9005e0f1802305d2005a011c1e3172601d4009803b009e04a40588097008604940118035115a072404980ac802f00b40f180290012027c00b800d00ee11643c5821309220dcc176803100562af2018c02903be2c540be819500b601a451e402d80522c940ef8aca80572aec5628117072d005e04f80290c32) (ReplayFast.packedGroup 0 0x12)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16685 : (runProg 6 (evenMask 217) (s16685,get4 s16685 0) p16685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h76 h82 h88 h90 h94 h100 h102 h104 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s16685 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5071,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z1264 90),(R Z6654 u44 44),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2569 113),Z3683⟩,⟨⟨(R u22 Z261 22),Z5493,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6954 u24 24) u44 44) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2940 113),(R Z4044 u72 72)⟩,⟨⟨(R u79 Z646 79),(R Z5962 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2104,(R (R (R Z7501 u24 24) u88 88) u94 94),Z2104,Z2104⟩,Z3123,Z4488⟩,⟨⟨Z940,(R Z6222 u82 82),Z940,Z940⟩,⟨(R Z2343 u111 111),Z7814,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3294 127),(R (R Z4878 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5166 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1389,(R (R Z6734 u24 24) u88 88),Z1389,Z1389⟩,Z2645,Z3746⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5652,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7127 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u90 Z2995 90),(R Z4120 u76 76)⟩,⟨⟨Z702,Z6015,Z702,Z702⟩,⟨Z2146,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2146,Z2146⟩,Z3185,(R Z4648 u103 103)⟩,⟨⟨Z984,(R (R Z6363 u24 24) u88 88),Z984,Z984⟩,Z2380,Z3418,(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨Z88,Z5266,Z88,Z88⟩,⟨(R u90 Z1421 90),(R (R Z6797 u24 24) u88 88),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u113 Z2727 113),Z3862⟩,⟨⟨(R Z480 u26 26),(R Z5730 u103 103),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u36 Z1821 36),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z3049 127),Z4194⟩,⟨⟨(R u15 Z739 15),Z6087,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2177,(R (R Z7556 u24 24) u88 88),Z2177,Z2177⟩,(R Z3227 u94 94),(R Z4728 u120 120)⟩,⟨⟨(R u22 Z1031 22),(R Z6451 u94 94),(R u22 Z1031 22),(R u22 Z1031 22)⟩,(R u112 (R u104 Z2497 104) 112),Z3496,(R Z4985 u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5312,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1497 u94 94),Z6870,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2806,(R Z3980 u72 72)⟩,⟨⟨(R u79 Z556 79),(R Z5827 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z7315 u24 24) u44 44) u88 88),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3100,Z4366⟩,⟨⟨(R u15 Z766 15),Z6163,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2236 u111 111),Z7733,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 Z3253 127),(R Z4783 u72 72)⟩,⟨⟨(R u22 Z1095 22),(R Z6551 u44 44),(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u113 Z2534 113),Z3635,(R (R (R Z5033 u76 76) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5120,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1318 90),Z6670,(R u90 Z1318 90),(R u90 Z1318 90)⟩,Z2594,Z3697⟩,⟨⟨Z300,Z5601,Z300,Z300⟩,⟨Z1606,(R Z6960 u94 94),Z1606,Z1606⟩,(R u113 Z2952 113),(R Z4062 u76 76)⟩,⟨⟨(R u79 Z658 79),Z5982,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2110,(R (R Z7506 u24 24) u88 88),Z2110,Z2110⟩,(R u63 Z3140 63),Z4512⟩,⟨⟨Z951,(R Z6230 u82 82),Z951,Z951⟩,⟨Z2354,(R Z7845 u44 44),Z2354,Z2354⟩,Z3318,(R (R Z4886 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5176,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,(R (R (R Z6750 u24 24) u82 82) u88 88),Z1394,Z1394⟩,(R u36 Z2666 36),Z3773⟩,⟨⟨(R u1 Z426 1),Z5662,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7139,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3003,Z4140⟩,⟨⟨Z715,Z6031,Z715,Z715⟩,⟨Z2156,(R (R Z7525 u24 24) u88 88),Z2156,Z2156⟩,Z3197,(R Z4664 u120 120)⟩,⟨⟨(R Z995 u24 24),(R (R (R Z6383 u24 24) u44 44) u88 88),(R Z995 u24 24),(R Z995 u24 24)⟩,(R u112 Z2386 112),Z3437,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5287 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1429,(R (R Z6803 u24 24) u88 88),Z1429,Z1429⟩,(R u113 Z2738 113),Z3873⟩,⟨⟨(R Z485 u26 26),Z5737,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R Z7213 u24 24) u82 82) u88 88),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,(R u127 Z3057 127),Z4210⟩,⟨⟨(R u79 Z744 79),(R Z6103 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2182,(R (R (R Z7560 u24 24) u44 44) u88 88),Z2182,Z2182⟩,(R u63 Z3233 63),(R (R Z4740 u72 72) u76 76)⟩,⟨⟨(R Z1071 u86 86),Z6459,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u49 Z2511 49),Z3572,(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z5447,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1504,Z6880,Z1504,Z1504⟩,(R u127 Z2847 127),(R Z3998 u72 72)⟩,⟨⟨Z579,(R Z5840 u120 120),Z579,Z579⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z7399 u24 24) u88 88),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3109,Z4442⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2241 u111 111),Z7755,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3259 127),(R Z4827 u72 72)⟩,⟨⟨(R Z1154 u24 24),Z6571,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2538 113),Z3642,(R Z5040 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5131,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z6685 u44 44),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,(R u113 Z2622 113),Z3706⟩,⟨⟨(R u79 Z340 79),(R Z5625 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1631 u24 24),(R (R Z7083 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2958 113),(R (R Z4092 u76 76) u103 103)⟩,⟨⟨Z671,Z5991,Z671,Z671⟩,⟨Z2134,(R (R Z7510 u24 24) u88 88),Z2134,Z2134⟩,(R u127 Z3154 127),Z4548⟩,⟨⟨Z967,(R Z6275 u44 44),Z967,Z967⟩,⟨(R (R Z2369 u38 38) u48 48),Z7851,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3328,(R Z4897 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5236,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1402,Z6766,Z1402,Z1402⟩,(R (R Z2694 u100 100) u120 120),Z3829⟩,⟨⟨(R u65 Z441 65),(R Z5690 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1765,(R Z7179 u82 82),Z1765,Z1765⟩,(R u90 Z3007 90),(R Z4158 u103 103)⟩,⟨⟨(R Z722 u94 94),Z6043,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2168,(R (R Z7529 u24 24) u88 88),Z2168,Z2168⟩,Z3208,Z4676⟩,⟨⟨Z1016,(R (R Z6395 u24 24) u88 88),Z1016,Z1016⟩,(R u112 Z2390 112),Z3458,(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5295 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1438,Z6826,Z1438,Z1438⟩,(R u113 Z2745 113),Z3880⟩,⟨⟨(R Z507 u76 76),(R Z5750 u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1894 u38 38),(R (R Z7245 u82 82) u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3068,Z4230⟩,⟨⟨(R u79 Z749 79),Z6134,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2189,(R (R Z7564 u24 24) u88 88),Z2189,Z2189⟩,(R u63 Z3239 63),(R Z4757 u72 72)⟩,⟨⟨(R u22 Z1081 22),(R Z6495 u94 94),(R u22 Z1081 22),(R u22 Z1081 22)⟩,(R u113 Z2526 113),Z3614,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5461 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1514 22),(R (R Z6912 u44 44) u82 82),(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R (R Z2882 u24 24) u40 40),(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R Z589 u44 44),(R Z5851 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u102 Z1967 102),(R (R (R Z7406 u24 24) u44 44) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3114,Z4452⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6195 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7773,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,(R u63 Z3265 63),(R Z4838 u72 72)⟩,⟨⟨(R Z1177 u88 88),Z6591,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2545 49),Z3652,(R Z5046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5141,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1364,Z6697,Z1364,Z1364⟩,(R u113 Z2633 113),Z3721⟩,⟨⟨(R Z375 u40 40),(R Z5635 u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1657 u88 88),(R (R (R Z7090 u24 24) u44 44) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R Z2989 u26 26),(R Z4104 u76 76)⟩,⟨⟨Z691,Z6007,Z691,Z691⟩,⟨Z2142,(R (R (R Z7514 u24 24) u88 88) u94 94),Z2142,Z2142⟩,(R u127 Z3165 127),(R Z4630 u103 103)⟩,⟨⟨Z973,(R (R Z6294 u24 24) u88 88),Z973,Z973⟩,(R u112 Z2375 112),Z3397,(R Z4909 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5255 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1412,(R (R Z6793 u24 24) u88 88),Z1412,Z1412⟩,(R (R Z2698 u100 100) u120 120),Z3847⟩,⟨⟨(R u65 Z450 65),(R Z5725 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z7203 u24 24) u82 82) u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u63 Z3024 63),Z4168⟩,⟨⟨(R u15 Z730 15),Z6063,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2173,(R (R Z7536 u24 24) u88 88),Z2173,Z2173⟩,Z3220,(R Z4700 u120 120)⟩,⟨⟨(R Z1020 u82 82),Z6426,(R Z1020 u82 82),(R Z1020 u82 82)⟩,(R u63 (R u15 Z2420 15) 63),Z3467,(R Z4964 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5304 u120 120),Z141,Z141⟩,⟨Z1490,Z6848,Z1490,Z1490⟩,(R u22 Z2768 22),Z3915⟩,⟨⟨(R u15 Z531 15),(R Z5818 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1923 u103 103),(R (R Z7284 u44 44) u82 82),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R Z3095 u44 44),Z4322⟩,⟨⟨(R u15 Z760 15),(R Z6150 u44 44),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2217,(R Z7634 u94 94),Z2217,Z2217⟩,(R u127 Z3248 127),(R Z4778 u72 72)⟩,⟨⟨(R u22 Z1085 22),(R Z6527 u94 94),(R u22 Z1085 22),(R u22 Z1085 22)⟩,(R u113 Z2530 113),Z3618,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5486 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6947 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2912,(R Z4028 u72 72)⟩,⟨⟨(R u15 Z621 15),(R Z5872 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1996,(R (R Z7439 u44 44) u94 94),Z1996,Z1996⟩,Z3119,Z4468⟩,⟨⟨Z917,(R Z6211 u82 82),Z917,Z917⟩,⟨Z2339,(R Z7790 u44 44),Z2339,Z2339⟩,(R u63 Z3271 63),(R Z4853 u72 72)⟩,⟨⟨Z1235,(R Z6611 u44 44),Z1235,Z1235⟩,(R u49 Z2549 49),Z3665,Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5095,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1265 90),Z6659,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2570 113),Z3684⟩,⟨⟨(R u102 Z282 102),Z5497,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6955 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2943 113),(R Z4048 u72 72)⟩,⟨⟨(R u79 Z647 79),(R Z5963 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2105,(R (R Z7502 u24 24) u88 88),Z2105,Z2105⟩,Z3124,(R Z4504 u120 120)⟩,⟨⟨Z948,(R Z6223 u82 82),Z948,Z948⟩,⟨(R Z2344 u111 111),Z7816,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 (R u112 Z3296 112) 127),(R (R Z4881 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5167 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1390,Z6738,Z1390,Z1390⟩,Z2647,Z3749⟩,⟨⟨Z406,(R Z5655 u103 103),Z406,Z406⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7131,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2997,Z4122⟩,⟨⟨Z704,Z6019,Z704,Z704⟩,⟨Z2153,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2153,Z2153⟩,Z3194,Z4650⟩,⟨⟨Z985,(R (R Z6366 u24 24) u88 88),Z985,Z985⟩,(R u102 Z2382 102),Z3420,(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5267,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1422 90),(R (R Z6800 u24 24) u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R u113 Z2731 113),Z3863⟩,⟨⟨(R Z482 u26 26),(R Z5731 u103 103),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u36 Z1822 36),(R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u127 Z3050 127),Z4202⟩,⟨⟨(R u15 Z741 15),Z6091,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2178,(R (R (R Z7557 u24 24) u44 44) u88 88),Z2178,Z2178⟩,(R Z3228 u94 94),Z4732⟩,⟨⟨(R u22 Z1032 22),Z6454,(R u22 Z1032 22),(R u22 Z1032 22)⟩,(R u112 (R u104 Z2498 104) 112),Z3506,(R (R Z4988 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5432,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1499,Z6871,Z1499,Z1499⟩,(R u63 Z2814 63),(R Z3984 u72 72)⟩,⟨⟨(R u79 Z557 79),(R (R Z5829 u103 103) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1957 102),(R (R Z7317 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3105,Z4428⟩,⟨⟨(R u79 Z787 79),Z6166,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2237 u111 111),(R Z7736 u44 44),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3254 127),(R Z4806 u72 72)⟩,⟨⟨(R u22 Z1096 22),Z6555,(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u113 Z2535 113),Z3637,(R (R Z5034 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5125,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1324 90),(R Z6675 u44 44),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2598 49),Z3699⟩,⟨⟨(R u15 Z308 15),(R Z5605 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1627 u24 24),(R Z6971 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2953 113),(R Z4072 u76 76)⟩,⟨⟨(R u79 Z659 79),Z5983,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2130,(R (R (R Z7507 u24 24) u44 44) u88 88),Z2130,Z2130⟩,(R u127 Z3151 127),(R Z4524 u103 103)⟩,⟨⟨Z952,(R (R Z6238 u24 24) u88 88),Z952,Z952⟩,⟨Z2355,(R Z7847 u44 44),Z2355,Z2355⟩,Z3320,(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5177,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1399,(R (R Z6759 u44 44) u82 82),Z1399,Z1399⟩,(R u36 Z2667 36),Z3823⟩,⟨⟨(R u65 Z434 65),(R Z5681 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1712,Z7141,Z1712,Z1712⟩,(R u90 Z3004 90),Z4142⟩,⟨⟨Z719,(R Z6034 u82 82),Z719,Z719⟩,⟨Z2164,(R (R (R Z7526 u24 24) u44 44) u88 88),Z2164,Z2164⟩,Z3198,Z4668⟩,⟨⟨Z1004,(R (R Z6387 u24 24) u88 88),Z1004,Z1004⟩,(R u112 Z2387 112),Z3439,(R (R Z4934 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5289 u103 103) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1431 90),(R (R Z6804 u24 24) u88 88),(R u90 Z1431 90),(R u90 Z1431 90)⟩,(R u113 Z2739 113),Z3874⟩,⟨⟨(R u90 Z491 90),(R Z5740 u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1871,(R (R (R Z7214 u24 24) u82 82) u88 88),Z1871,Z1871⟩,(R u127 Z3061 127),(R Z4222 u103 103)⟩,⟨⟨(R u79 Z745 79),Z6107,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2183,(R (R Z7561 u24 24) u88 88),Z2183,Z2183⟩,(R u63 Z3234 63),(R (R Z4744 u72 72) u76 76)⟩,⟨⟨(R Z1072 u86 86),(R Z6474 u44 44),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u49 Z2518 49),Z3575,(R (R Z4999 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z5456 u103 103),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u22 Z1508 22),(R (R Z6887 u24 24) u88 88),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u127 Z2850 127),(R Z4000 u72 72)⟩,⟨⟨Z582,Z5842,Z582,Z582⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3111,Z4444⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u112 Z2269 112),Z7763,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u127 Z3261 127),(R Z4831 u72 72)⟩,⟨⟨Z1168,Z6578,Z1168,Z1168⟩,(R u113 Z2540 113),Z3644,(R Z5041 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5136,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z6686 u44 44),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,(R u113 Z2623 113),Z3716⟩,⟨⟨(R u79 Z343 79),(R Z5627 u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R (R Z7084 u24 24) u88 88) u94 94),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,Z2961,(R Z4096 u76 76)⟩,⟨⟨Z688,Z5995,Z688,Z688⟩,⟨Z2135,(R (R Z7511 u24 24) u88 88),Z2135,Z2135⟩,(R u127 Z3162 127),(R Z4622 u103 103)⟩,⟨⟨Z969,Z6279,Z969,Z969⟩,(R (R Z2370 u38 38) u48 48),Z3392,(R (R Z4902 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5241,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1403,Z6767,Z1403,Z1403⟩,(R Z2695 u120 120),Z3830⟩,⟨⟨(R u65 Z446 65),Z5691,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u36 Z1770 36),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u90 Z3009 90),(R Z4160 u103 103)⟩,⟨⟨(R Z723 u94 94),(R (R Z6046 u24 24) u88 88),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2170,(R (R Z7530 u24 24) u88 88),Z2170,Z2170⟩,Z3209,(R Z4684 u120 120)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z6398 u24 24) u88 88),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R u102 Z2391 102),Z3460,(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5296,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1445 u76 76),Z6842,(R Z1445 u76 76),(R Z1445 u76 76)⟩,Z2750,Z3881⟩,⟨⟨Z512,(R Z5751 u120 120),Z512,Z512⟩,⟨(R Z1896 u38 38),(R Z7254 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3071,Z4232⟩,⟨⟨(R u79 Z751 79),Z6135,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2211 u44 44),(R (R Z7566 u24 24) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u63 Z3241 63),(R Z4761 u72 72)⟩,⟨⟨(R u22 Z1082 22),(R Z6503 u94 94),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u113 Z2527 113),Z3615,(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5462,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1515 22),(R Z6921 u94 94),(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R (R Z2883 u24 24) u40 40),(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R Z590 u44 44),Z5852,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u102 Z1969 102),(R (R Z7408 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3116,(R Z4458 u120 120)⟩,⟨⟨(R u22 Z876 22),(R Z6198 u82 82),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2295,(R Z7782 u44 44),Z2295,Z2295⟩,(R u63 Z3266 63),(R Z4848 u72 72)⟩,⟨⟨(R Z1179 u88 88),Z6595,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2546 49),Z3654,(R (R Z5054 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5146,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1370,Z6703,Z1370,Z1370⟩,(R u113 Z2634 113),Z3735⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5636,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7091 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2990 u26 26),(R (R Z4110 u76 76) u120 120)⟩,⟨⟨Z692,(R Z6010 u44 44),Z692,Z692⟩,⟨Z2143,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2143,Z2143⟩,(R u127 Z3166 127),(R Z4632 u103 103)⟩,⟨⟨Z974,Z6335,Z974,Z974⟩,(R u112 (R u102 Z2376 102) 112),Z3399,(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5262,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1413,(R (R Z6794 u24 24) u88 88),Z1413,Z1413⟩,(R (R Z2699 u100 100) u120 120),Z3854⟩,⟨⟨(R u65 Z452 65),(R Z5726 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u63 Z3025 63),Z4172⟩,⟨⟨(R u15 Z734 15),Z6071,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2174,(R (R Z7537 u24 24) u88 88),Z2174,Z2174⟩,Z3224,Z4704⟩,⟨⟨(R Z1021 u88 88),(R Z6430 u44 44),(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3488,(R Z4980 u76 76)⟩⟩,⟨⟨⟨Z158,Z5306,Z158,Z158⟩,⟨(R Z1494 u94 94),Z6850,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u102 Z2787 102),(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u79 Z550 79),(R (R Z5820 u103 103) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7291 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R Z3096 u44 44),Z4326⟩,⟨⟨(R u15 Z761 15),(R Z6151 u44 44),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2218,(R Z7641 u94 94),Z2218,Z2218⟩,(R u127 Z3249 127),(R Z4779 u72 72)⟩,⟨⟨(R u22 Z1086 22),Z6535,(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u113 Z2531 113),Z3619,(R (R Z5029 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5488,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2920 49),(R Z4032 u72 72)⟩,⟨⟨(R u15 Z622 15),Z5955,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2001 u40 40),(R (R Z7489 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3120,Z4470⟩,⟨⟨Z922,(R (R Z6214 u44 44) u82 82),Z922,Z922⟩,⟨Z2340,Z7791,Z2340,Z2340⟩,(R u63 Z3273 63),(R Z4857 u72 72)⟩,⟨⟨Z1247,Z6615,Z1247,Z1247⟩,(R u49 Z2550 49),Z3666,Z5067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5116,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1287,Z6663,Z1287,Z1287⟩,(R u113 Z2572 113),Z3686⟩,⟨⟨(R u102 Z291 102),Z5508,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6956 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2946 113),(R Z4050 u76 76)⟩,⟨⟨(R u79 Z648 79),Z5967,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2108,(R (R Z7503 u24 24) u88 88),Z2108,Z2108⟩,(R u63 Z3127 63),Z4506⟩,⟨⟨Z949,(R Z6226 u82 82),Z949,Z949⟩,⟨(R Z2345 u111 111),Z7837,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3297 127),(R (R Z4882 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5171 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1392,Z6742,Z1392,Z1392⟩,(R u36 Z2664 36),Z3756⟩,⟨⟨(R u1 Z414 1),Z5656,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7133,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u90 Z2998 90),Z4130⟩,⟨⟨Z708,Z6023,Z708,Z708⟩,⟨Z2154,(R (R (R Z7521 u24 24) u88 88) u94 94),Z2154,Z2154⟩,Z3195,Z4652⟩,⟨⟨Z986,(R (R Z6367 u24 24) u88 88),Z986,Z986⟩,Z2384,Z3432,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5285 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1424 90),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u113 Z2732 113),Z3864⟩,⟨⟨(R Z483 u26 26),(R Z5735 u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u36 Z1828 36),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z3051 127),Z4204⟩,⟨⟨(R u79 Z742 79),Z6095,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2179,(R (R (R Z7558 u24 24) u44 44) u88 88),Z2179,Z2179⟩,(R Z3229 u94 94),(R (R Z4733 u72 72) u76 76)⟩,⟨⟨Z1063,Z6455,Z1063,Z1063⟩,(R u112 (R Z2503 u111 111) 112),Z3510,(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z5436,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u22 Z1502 22),(R Z6875 u44 44),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u63 Z2815 63),(R Z3990 u72 72)⟩,⟨⟨(R Z562 u76 76),(R Z5830 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z7332 u94 94),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3107,(R Z4438 u103 103)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z6171 u82 82),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z2238 u111 111),Z7737,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 Z3256 127),(R Z4811 u72 72)⟩,⟨⟨Z1129,Z6559,Z1129,Z1129⟩,(R u113 Z2536 113),Z3639,(R (R Z5035 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5127,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1330 90),(R Z6679 u44 44),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u49 Z2610 49),Z3701⟩,⟨⟨(R u15 Z309 15),Z5606,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1629,(R (R Z6987 u44 44) u94 94),Z1629,Z1629⟩,(R u113 Z2955 113),(R Z4076 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z5987 u94 94),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2131,(R (R Z7508 u24 24) u88 88),Z2131,Z2131⟩,(R u127 Z3152 127),Z4532⟩,⟨⟨Z961,Z6255,Z961,Z961⟩,⟨Z2358,(R Z7848 u44 44),Z2358,Z2358⟩,Z3324,(R Z4892 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5190 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1400,Z6764,Z1400,Z1400⟩,Z2682,Z3826⟩,⟨⟨(R u65 Z437 65),(R Z5686 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1737 u38 38),Z7167,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3005,Z4144⟩,⟨⟨(R Z720 u94 94),(R Z6035 u82 82),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2165,(R (R Z7527 u24 24) u88 88),Z2165,Z2165⟩,Z3199,Z4672⟩,⟨⟨Z1005,(R (R Z6390 u24 24) u88 88),Z1005,Z1005⟩,(R u112 (R u102 Z2388 102) 112),Z3452,(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5290 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1433 90),(R (R Z6805 u24 24) u88 88),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u113 Z2743 113),Z3875⟩,⟨⟨(R u90 Z502 90),Z5741,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1892 u38 38),(R (R Z7227 u82 82) u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3062 127),(R Z4224 u103 103)⟩,⟨⟨(R u79 Z747 79),(R (R Z6115 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2187,(R (R Z7562 u24 24) u88 88),Z2187,Z2187⟩,(R u63 Z3235 63),(R (R Z4749 u72 72) u76 76)⟩,⟨⟨(R Z1074 u86 86),Z6483,(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u49 Z2524 49),Z3585,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5457,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1509 22),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R (R Z2855 u103 103) u120 120),(R Z4004 u72 72)⟩,⟨⟨(R Z587 u44 44),(R Z5844 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z7401 u24 24) u88 88),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3112,Z4448⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6191 u82 82) u94 94),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u112 Z2274 112),Z7765,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u127 (R Z3263 u111 111) 127),(R Z4836 u72 72)⟩,⟨⟨Z1171,(R Z6582 u44 44),Z1171,Z1171⟩,(R u49 Z2543 49),Z3645,(R (R Z5044 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5137,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z6691,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,(R u113 Z2624 113),Z3718⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5630 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1655 u94 94),(R (R Z7085 u24 24) u88 88),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2965,(R Z4098 u76 76)⟩,⟨⟨Z689,Z5999,Z689,Z689⟩,⟨Z2136,(R (R (R Z7512 u24 24) u88 88) u94 94),Z2136,Z2136⟩,(R u127 Z3163 127),(R Z4624 u103 103)⟩,⟨⟨Z970,Z6283,Z970,Z970⟩,(R (R Z2372 u38 38) u48 48),Z3394,(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5244 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1404,Z6776,Z1404,Z1404⟩,(R (R Z2696 u100 100) u120 120),Z3831⟩,⟨⟨(R u65 Z447 65),Z5692,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1791,(R (R Z7197 u44 44) u82 82),Z1791,Z1791⟩,(R u90 Z3010 90),Z4164⟩,⟨⟨(R u15 Z727 15),(R (R Z6047 u24 24) u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2171,(R (R Z7533 u24 24) u88 88),Z2171,Z2171⟩,Z3214,Z4688⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z6399 u24 24) u88 88),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R u102 Z2392 102),Z3463,(R (R Z4958 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5300 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1447,Z6844,Z1447,Z1447⟩,Z2753,Z3883⟩,⟨⟨(R u15 Z518 15),Z5752,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1897,(R Z7256 u82 82),Z1897,Z1897⟩,(R Z3092 u44 44),Z4236⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z6139,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z2212 u44 44),(R Z7567 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3244 63),(R Z4763 u72 72)⟩,⟨⟨(R u22 Z1083 22),(R (R Z6515 u44 44) u94 94),(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R u113 Z2528 113),Z3616,(R (R Z5009 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5463,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1516,(R (R Z6932 u24 24) u88 88),Z1516,Z1516⟩,(R (R Z2884 u24 24) u40 40),(R Z4024 u72 72)⟩,⟨⟨(R Z591 u44 44),(R Z5860 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u102 Z1975 102),(R (R Z7409 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3117,(R Z4460 u120 120)⟩,⟨⟨(R u22 Z877 22),(R Z6199 u82 82),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z2300,Z7783,Z2300,Z2300⟩,(R u63 Z3268 63),(R (R Z4851 u72 72) u103 103)⟩,⟨⟨(R Z1180 u88 88),Z6598,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2547 49),Z3661,(R (R Z5055 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5147,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1375,Z6705,Z1375,Z1375⟩,(R u113 Z2635 113),Z3742⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5637,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7093 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2992,(R (R Z4112 u76 76) u120 120)⟩,⟨⟨Z694,(R Z6011 u44 44),Z694,Z694⟩,⟨Z2144,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u94 94),Z2144,Z2144⟩,Z3175,(R (R Z4640 u103 103) u120 120)⟩,⟨⟨Z978,(R (R (R Z6358 u24 24) u88 88) u94 94),Z978,Z978⟩,(R u112 Z2377 112),Z3412,(R (R Z4913 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5263,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1414,(R (R (R Z6795 u24 24) u88 88) u94 94),Z1414,Z1414⟩,(R u49 Z2706 49),Z3860⟩,⟨⟨Z459,(R Z5727 u103 103),Z459,Z459⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z7205 u24 24) u82 82) u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u63 Z3037 63),Z4184⟩,⟨⟨(R u15 Z735 15),Z6079,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2175,(R (R Z7553 u24 24) u88 88),Z2175,Z2175⟩,(R Z3225 u94 94),Z4708⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z6435,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u112 (R u104 Z2491 104) 112),Z3493,(R (R Z4983 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5310 u120 120),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1495 u94 94),Z6852,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u102 Z2796 102),(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u79 Z551 79),(R Z5822 u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z7308 u24 24) u88 88),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R Z3097 u44 44),(R Z4358 u120 120)⟩,⟨⟨(R u15 Z763 15),Z6155,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2219,(R Z7696 u94 94),Z2219,Z2219⟩,(R u127 Z3250 127),(R (R Z4781 u72 72) u120 120)⟩,⟨⟨(R u22 Z1093 22),Z6539,(R u22 Z1093 22),(R u22 Z1093 22)⟩,(R u113 Z2532 113),Z3620,(R (R Z5030 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5491 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6949 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2921 49),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u15 Z634 15),Z5958,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2002 u40 40),(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3121,(R Z4482 u103 103)⟩,⟨⟨Z925,(R (R Z6215 u44 44) u82 82),Z925,Z925⟩,⟨Z2341,Z7793,Z2341,Z2341⟩,(R u127 Z3291 127),(R Z4858 u72 72)⟩,⟨⟨Z1248,Z6619,Z1248,Z1248⟩,(R u49 Z2551 49),Z3670,Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5119 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1317 90),Z6667,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u113 Z2575 113),Z3688⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z5600 u103 103),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6957 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2947 113),(R Z4052 u76 76)⟩,⟨⟨(R u79 Z656 79),(R (R Z5974 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2109,(R (R Z7504 u24 24) u88 88),Z2109,Z2109⟩,(R u63 Z3128 63),Z4508⟩,⟨⟨Z950,(R Z6227 u82 82),Z950,Z950⟩,⟨(R Z2347 u111 111),Z7841,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 (R u112 Z3300 112) 127),(R Z4884 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5175 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1393,Z6744,Z1393,Z1393⟩,Z2665,Z3763⟩,⟨⟨(R u1 Z415 1),Z5661,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7134,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3002,Z4138⟩,⟨⟨Z710,Z6026,Z710,Z710⟩,⟨Z2155,(R (R Z7522 u24 24) u88 88),Z2155,Z2155⟩,Z3196,Z4656⟩,⟨⟨Z990,(R (R Z6371 u24 24) u88 88),Z990,Z990⟩,(R u112 (R u102 Z2385 102) 112),Z3434,(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5286 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1425,(R (R Z6802 u24 24) u88 88),Z1425,Z1425⟩,(R u113 Z2733 113),Z3866⟩,⟨⟨(R Z484 u26 26),Z5736,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u36 Z1834 36),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u127 Z3056 127),Z4206⟩,⟨⟨(R u79 Z743 79),(R Z6102 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2181,(R (R (R Z7559 u24 24) u44 44) u88 88),Z2181,Z2181⟩,(R u63 Z3232 63),(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R Z1070 u86 86),Z6458,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u49 Z2509 49),Z3536,(R Z4990 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z5441,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1503,Z6878,Z1503,Z1503⟩,(R u63 Z2826 63),(R Z3992 u72 72)⟩,⟨⟨Z567,(R Z5837 u103 103),Z567,Z567⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7340,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3108,(R Z4440 u103 103)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z6174 u82 82),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2240 u111 111),Z7738,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u127 Z3257 127),(R Z4812 u72 72)⟩,⟨⟨(R Z1153 u24 24),Z6563,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2537 113),Z3641,(R (R Z5039 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5130 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z6683 u44 44),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,(R u113 Z2621 113),Z3703⟩,⟨⟨(R u15 Z320 15),Z5607,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z7039 u24 24) u82 82) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2956 113),(R Z4080 u76 76)⟩,⟨⟨Z669,Z5990,Z669,Z669⟩,⟨Z2133,(R (R Z7509 u24 24) u88 88),Z2133,Z2133⟩,(R u127 Z3153 127),(R Z4544 u120 120)⟩,⟨⟨Z965,Z6271,Z965,Z965⟩,⟨Z2367,Z7850,Z2367,Z2367⟩,Z3325,(R Z4893 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5215,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1401,(R (R Z6765 u24 24) u88 88),Z1401,Z1401⟩,Z2688,Z3828⟩,⟨⟨(R u65 Z440 65),Z5688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1762 u100 100),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u90 Z3006 90),Z4146⟩,⟨⟨(R Z721 u94 94),Z6042,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2166,(R (R Z7528 u24 24) u88 88),Z2166,Z2166⟩,Z3200,Z4674⟩,⟨⟨Z1006,(R (R Z6394 u24 24) u88 88),Z1006,Z1006⟩,(R u112 (R u102 Z2389 102) 112),Z3456,(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5291 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1435 90),(R Z6818 u94 94),(R u90 Z1435 90),(R u90 Z1435 90)⟩,(R u113 Z2744 113),Z3879⟩,⟨⟨(R u90 Z504 90),Z5742,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1893 u38 38),(R (R (R Z7243 u44 44) u82 82) u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3063 127),Z4228⟩,⟨⟨(R u79 Z748 79),Z6131,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2188,(R (R Z7563 u24 24) u88 88),Z2188,Z2188⟩,(R u63 Z3238 63),(R (R Z4750 u72 72) u76 76)⟩,⟨⟨Z1075,Z6490,Z1075,Z1075⟩,(R u113 Z2525 113),Z3613,(R (R Z5004 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5458,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1510,(R Z6908 u82 82),Z1510,Z1510⟩,(R Z2880 u40 40),(R Z4008 u72 72)⟩,⟨⟨(R Z588 u44 44),(R Z5850 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z7402 u24 24) u88 88),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3113,Z4450⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6194 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u112 Z2280 112),Z7767,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3264,(R Z4837 u72 72)⟩,⟨⟨(R Z1176 u88 88),Z6587,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2544 49),Z3647,(R Z5045 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5140 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1343,Z6695,Z1343,Z1343⟩,(R u113 Z2632 113),Z3719⟩,⟨⟨(R Z374 u24 24),(R Z5631 u103 103),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z7089 u24 24) u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z2977,(R Z4100 u76 76)⟩,⟨⟨Z690,Z6006,Z690,Z690⟩,⟨Z2141,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2141,Z2141⟩,(R u127 Z3164 127),(R Z4628 u103 103)⟩,⟨⟨Z972,Z6287,Z972,Z972⟩,(R Z2373 u38 38),Z3395,(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5245,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1411,(R (R Z6779 u24 24) u88 88),Z1411,Z1411⟩,(R Z2697 u100 100),Z3832⟩,⟨⟨(R u65 Z449 65),(R Z5705 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1811,(R (R (R Z7202 u24 24) u82 82) u88 88),Z1811,Z1811⟩,Z3012,Z4166⟩,⟨⟨(R u15 Z728 15),(R Z6059 u94 94),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2172,(R (R (R Z7534 u24 24) u44 44) u88 88),Z2172,Z2172⟩,Z3215,Z4692⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z6411,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3465,(R Z4959 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5302,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1452,Z6845,Z1452,Z1452⟩,(R u22 Z2766 22),Z3885⟩,⟨⟨(R u15 Z519 15),(R Z5817 u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z1906 102),(R Z7262 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R Z3094 u44 44),Z4318⟩,⟨⟨(R u15 Z759 15),Z6147,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2214 u44 44),(R Z7633 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3247 63),(R Z4767 u72 72)⟩,⟨⟨(R u22 Z1084 22),(R Z6519 u94 94),(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R u113 Z2529 113),Z3617,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5481 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1520 22),(R Z6941 u44 44),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R (R Z2885 u24 24) u40 40),(R Z4026 u72 72)⟩,⟨⟨Z618,Z5862,Z618,Z618⟩,⟨Z1989,(R Z7423 u94 94),Z1989,Z1989⟩,Z3118,Z4464⟩,⟨⟨(R Z888 u26 26),(R Z6203 u82 82),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2318,Z7784,Z2318,Z2318⟩,(R u63 Z3269 63),(R Z4852 u72 72)⟩,⟨⟨Z1181,Z6607,Z1181,Z1181⟩,(R u49 Z2548 49),Z3663,(R Z5056 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5165 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1388,(R (R Z6717 u24 24) u88 88),Z1388,Z1388⟩,(R u113 Z2636 113),Z3745⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5650 u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7094 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2994,(R Z4116 u76 76)⟩,⟨⟨Z695,Z6014,Z695,Z695⟩,⟨Z2145,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2145,Z2145⟩,Z3177,(R Z4644 u103 103)⟩,⟨⟨Z980,(R (R Z6362 u24 24) u88 88),Z980,Z980⟩,(R u112 Z2378 112),Z3417,(R Z4914 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5265 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1418 u26 26),(R (R Z6796 u24 24) u88 88),(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u49 Z2719 49),Z3861⟩,⟨⟨Z472,(R (R Z5729 u103 103) u120 120),Z472,Z472⟩,⟨(R Z1817 u103 103),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u127 Z3045 127),Z4188⟩,⟨⟨(R u15 Z737 15),(R Z6083 u44 44),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2176,(R (R Z7555 u24 24) u88 88),Z2176,Z2176⟩,(R Z3226 u94 94),(R Z4724 u120 120)⟩,⟨⟨(R u22 Z1025 22),Z6439,(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u112 (R u104 Z2495 104) 112),Z3495,(R Z4984 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5311 u120 120),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1496 u94 94),Z6860,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R Z2801 u86 86) u120 120),(R Z3978 u72 72)⟩,⟨⟨(R u79 Z555 79),(R Z5823 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3099,Z4362⟩,⟨⟨(R u15 Z764 15),Z6159,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2224,(R Z7722 u94 94),Z2224,Z2224⟩,(R u127 Z3252 127),(R Z4782 u72 72)⟩,⟨⟨(R u22 Z1094 22),Z6547,(R u22 Z1094 22),(R u22 Z1094 22)⟩,(R u113 Z2533 113),Z3632,(R (R Z5031 u76 76) u103 103)⟩⟩,⟨⟨⟨Z247,Z5492,Z247,Z247⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6950 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2932 49),(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u79 Z645 79),Z5959,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2084,(R (R Z7498 u24 24) u88 88),Z2084,Z2084⟩,Z3122,(R Z4484 u103 103)⟩,⟨⟨Z926,(R Z6219 u82 82),Z926,Z926⟩,⟨(R Z2342 u111 111),(R Z7811 u44 44),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 (R u112 Z3293 112) 127),(R (R Z4877 u72 72) u103 103)⟩,⟨⟨(R u90 Z1262 90),Z6623,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2568 113),Z3680,(R Z5070 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16685 ok16685)
