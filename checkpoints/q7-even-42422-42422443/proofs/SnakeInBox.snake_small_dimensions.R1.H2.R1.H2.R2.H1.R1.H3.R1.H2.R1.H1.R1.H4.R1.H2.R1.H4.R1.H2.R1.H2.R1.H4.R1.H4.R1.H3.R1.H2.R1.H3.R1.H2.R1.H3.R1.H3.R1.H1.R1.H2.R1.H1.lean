import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 972888579582279692) (lf 57349)) (node (lf 1319063) (lf 819738698689347608) (lf 1319063) (lf 1319063)) (node (lf 58829979623499) (lf 1116992771199762486) (lf 58829979623499) (lf 58829979623499)) (node (lf 139104396091597) (lf 1098969576328912934) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79174032212100) (lf 3309941) (lf 6567788577942053109796) (lf 79174032212100)) (node (lf 1035927981061849222) (lf 85766202359836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020456222074355730) (lf 136347495694420) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329415221) (lf 111057050353732) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956873) (lf 113260637044780) (lf 891803990382641190) (lf 9731956873)) (node (lf 133603213631667) (lf 136347495432232) (lf 133603213631667) (lf 133603213631667)) (node (lf 6107537437) (lf 666609717040283660) (lf 6107537437) (lf 6107537437)) (node (lf 16980599003) (lf 1062977070374420584) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 131954482479188) (lf 1062958370958917700) (lf 31337759285257)) (node (lf 16644513944) (lf 131948912214060) (lf 16644513944) (lf 16644513944)) (node (lf 15906676901) (lf 1004418175557320724) (lf 15906676901) (lf 15906676901)) (node (lf 3260675) (lf 945830694041976840) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3342667) (lf 8707601874500905631764) (lf 1204363)) (node (lf 4362346525) (lf 1116976278525018136) (lf 4362346525) (lf 4362346525)) (node (lf 8634004080183119200394) (lf 113256140750912) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194287) (lf 1044957720505810986) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3473791) (lf 9002776810074652622884) (lf 11476885643)) (node (lf 58827831877675) (lf 927827291588378652) (lf 58827831877675) (lf 58827831877675)) (node (lf 7852433429) (lf 14497079391) (lf 7852433429) (lf 7852433429)) (node (lf 138555110105316) (lf 134155384815684) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5570453523) (lf 107214061436974) (lf 8560118005998136262698) (lf 5570453523)) (node (lf 1499191) (lf 119853210615848) (lf 1499191) (lf 1499191)) (node (lf 12839492371139302883356) (lf 105012756250636) (lf 12839492371139302883356) (lf 12839492371139302883356)) (node (lf 16980599021) (lf 8707493781512778776584) (lf 16980599021) (lf 16980599021))) (node (node (lf 119307280490633) (lf 684626310882066448) (lf 8707908146763358076998) (lf 119307280490633)) (node (lf 1523868) (lf 100059853537332) (lf 1523868) (lf 1523868)) (node (lf 15503777959) (lf 860285396368900132) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 8707908112678497615880) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3244381) (lf 8707664924895688933396) (lf 4630814725)) (node (lf 1351843) (lf 83569326686232) (lf 1351843) (lf 1351843)) (node (lf 130305886871693) (lf 8043708269816829296716) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107241) (lf 118759201955890) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112710479093893) (lf 107212584681496) (lf 891802890871013412) (lf 112710479093893)) (node (lf 59926403964941) (lf 113254932512808) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798002144061472918) (lf 1004396184519131144) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077753) (lf 1004418179181199434) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801155093) (lf 918841538850160698) (lf 972886383109128242) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 119852807651372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 1044912086343999500) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 7453223270889304653832) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 79171279978512) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 1080976068271767604) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136355549880550) (lf 122610043355172) (lf 136355549880550) (lf 136355549880550)) (node (lf 3162407) (lf 7453223273088327909388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 1098959680724041748) (lf 13355786375)) (node (lf 1368103) (lf 9150666008041444212760) (lf 1368103) (lf 1368103)) (node (lf 16174932113) (lf 113256140800078) (lf 16174932113) (lf 16174932113)) (node (lf 7852679219) (lf 945860937456959544) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 107214061027368) (lf 1044953871812460580) (lf 13892722831)) (node (lf 16174669969) (lf 138546787024936) (lf 16174669969) (lf 16174669969)) (node (lf 120410684874907) (lf 945860934235734024) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185305) (lf 1044957723190165586) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1237015) (lf 981896882039767116) (lf 972886383511781432) (lf 1237015)) (node (lf 35737953542169) (lf 119852807749676) (lf 35737953542169) (lf 35737953542169)) (node (lf 8929278100447367282850) (lf 1004396185324437524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 972870987127537672) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 7896125277042280857616) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834057990151) (lf 136347495694388) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 105014501081126) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 828739301813977100) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 1062968268711362572) (lf 155655)) (node (lf 1269911) (lf 83568521183256) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 927843783457488954) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994218402152652) (lf 1004403883382341674) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1138699) (lf 3449251) (lf 7453232293481722200100) (lf 1138699)) (node (lf 57727112241189) (lf 7527091322972686172188) (lf 57727112241189) (lf 57727112241189)) (node (lf 981902380672499858) (lf 981902372954128470) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389300) (lf 122609640030276) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731940489) (lf 119857706909740) (lf 8560181054193896308774) (lf 9731940489)) (node (lf 1089973376418857106) (lf 112156629106728) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510256157) (lf 1004392886252634124) (lf 6510256157) (lf 6510256157)) (node (lf 16846250203) (lf 1099008064269221996) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 117660831187030) (lf 1062960569982206020) (lf 10330428900450345598984)) (node (lf 11585104751532957843482) (lf 119853210615852) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047274567) (lf 1044916484390510612) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 1098953083654275080) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3490127) (lf 7748380189865518874644) (lf 1597587)) (node (lf 6509830169) (lf 927825091356950552) (lf 6509830169) (lf 6509830169)) (node (lf 5167996997) (lf 6443139136) (lf 5167996997) (lf 5167996997)) (node (lf 16040911023) (lf 1099000916034355242) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 89619861667856) (lf 972875387053162532) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1080949679992766492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248573974) (lf 1004379691844468744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 945864779774967878) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 113260637044788) (lf 1044928579018194986) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1135039055815114792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 891789698409218060) (lf 778331) (lf 778331)) (node (lf 16980549869) (lf 666607516205088776) (lf 16980549869) (lf 16980549869))) (node (node (lf 119309428072601) (lf 7526956208386795044880) (lf 1062968273408983122) (lf 119309428072601)) (node (lf 16912957596) (lf 102260219002932) (lf 16912957596) (lf 16912957596)) (node (lf 7047274537) (lf 105014366863396) (lf 7047274537) (lf 7047274537)) (node (lf 3490073) (lf 666609715228344332) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 7453313349478921994260) (lf 10000375941)) (node (lf 1351717) (lf 918817892505059352) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339945998) (lf 112156629172300) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 1044957721042681906) (lf 16175194345) (lf 16175194345))) (node (node (lf 918820095555379338) (lf 963859940656201752) (lf 1044925280483311652) (lf 918820095555379338)) (node (lf 1351139264859242508) (lf 6442811432) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14564376728) (lf 828737102455177224) (lf 14564376728) (lf 14564376728)) (node (lf 136905775554793) (lf 1044946171204460618) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83418980840616371656237074) (lf 107214866743354) (lf 1044953872751984690) (lf 83418980840616371656237074)) (node (lf 1515577) (lf 837769590141796396) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 1062972117002059788) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 9002749773083725561864) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 79170474704912) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 981897974504865844) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 1062954526426628132) (lf 7315742795) (lf 7315742795)) (node (lf 3195179) (lf 9002749775282748817420) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 8707773011286746021908) (lf 13355901063)) (node (lf 30239724199943) (lf 85766202261532) (lf 30239724199943) (lf 30239724199943)) (node (lf 131955221430416) (lf 9298140911126400680014) (lf 131955221430416) (lf 131955221430416)) (node (lf 7718199347) (lf 118759604609080) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 107214597963816) (lf 9003056033251550101540) (lf 13892706439)) (node (lf 16107552912) (lf 100061195714600) (lf 16107552912) (lf 16107552912)) (node (lf 999919527894007962) (lf 118756383383560) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445854497302812360920) (lf 1098993765584724050) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838921751) (lf 112163273048140) (lf 972888582535069752) (lf 5838921751)) (node (lf 66524279119897) (lf 138546787123244) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047258181) (lf 860288693830090772) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 972875385174114312) (lf 8658034785) (lf 8658034785))) (node (node (lf 720662262378037388) (lf 79171280338960) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023044231) (lf 837769591886659638) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930637) (lf 1004413778718703654) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359035) (lf 972878683977482252) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 6272631656766815633428) (lf 1138821)) (node (lf 1237135) (lf 1080947480969150488) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 1080966172667183162) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 1004411579963850794) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 3219847) (lf 9002758795676143108132) (lf 2885804043)) (node (lf 31338833158153) (lf 85768349941788) (lf 31338833158153) (lf 31338833158153)) (node (lf 5704933445) (lf 1117012562409160794) (lf 5704933445) (lf 5704933445)) (node (lf 112434676557187076642734132) (lf 127556167467076) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10805715081) (lf 138549404860460) (lf 8707908129171172032550) (lf 10805715081)) (node (lf 64325255864371) (lf 113255335444520) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389304397) (lf 860280996711710732) (lf 8389304397) (lf 8389304397)) (node (lf 2072701) (lf 6051162634893771505672) (lf 2072701) (lf 2072701))) (node (node (lf 119307280507029) (lf 1117012567442522202) (lf 127557845188676) (lf 119307280507029)) (node (lf 12550758555) (lf 1117024657037197356) (lf 12550758555) (lf 12550758555)) (node (lf 16040927463) (lf 1062972117538930708) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 9002902895471056437256) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 6789167512429386874900) (lf 1409359877)) (node (lf 10805813401) (lf 1134990677303001112) (lf 10805813401) (lf 10805813401)) (node (lf 5167996941) (lf 1080981565829988416) (lf 5167996941) (lf 5167996941)) (node (lf 62129856946281) (lf 122607492431922) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217805837) (lf 107212048072720) (lf 828752495953510436) (lf 42334217805837)) (node (lf 129204361715851) (lf 9298140883638609985564) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804250415303) (lf 860277697908342792) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 1044943978019749958) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 100066497396790) (lf 1062968270724628522) (lf 14161240211)) (node (lf 135802102669491) (lf 95661806960684) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 1004413776973873164) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 8559955857719852957704) (lf 1056863) (lf 1056863))) (node (node (lf 7969822190145161576596) (lf 702640709391581200) (lf 1099005866923688040) (lf 7969822190145161576596)) (node (lf 516155) (lf 119852807749684) (lf 516155) (lf 516155)) (node (lf 8121032745) (lf 891802892548751396) (lf 8121032745) (lf 8121032745)) (node (lf 3440927) (lf 8559955859918876213260) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3490145) (lf 8707691946493453205524) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 9150512885654113337368) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893197967) (lf 981896875395989580) (lf 13893197967) (lf 13893197967)) (node (lf 17248952557) (lf 101159633674296) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154255887) (lf 1080971123154092056) (lf 8560181053094384680996) (lf 3154255887)) (node (lf 11745452199) (lf 4295393320) (lf 11745452199) (lf 11745452199)) (node (lf 16644776088) (lf 105012487815176) (lf 16644776088) (lf 16644776088)) (node (lf 136905775456441) (lf 1062972121162809418) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86321931657363) (lf 117658683621440) (lf 891813885987291192) (lf 86321931657363)) (node (lf 66524279136309) (lf 100062001020972) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 860277698713649172) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 7305658325498614562824) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 79170474770448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 119852807913524) (lf 1663171) (lf 1663171)) (node (lf 109412288176133265261412394) (lf 1098968476817285156) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359023) (lf 8560036924712169029644) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 9002956945263654748180) (lf 22541666230281)) (node (lf 88859811120685952419553314) (lf 1116978477548240924) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728595) (lf 981902372551442516) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1044957721445335096) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 13086916648) (lf 9002812839971183280166) (lf 10035172900632860393480)) (node (lf 32439284441139) (lf 102261024309288) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510305365) (lf 1044957718224109576) (lf 6510305365) (lf 6510305365)) (node (lf 9445854497302006923448) (lf 127558315868264) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14429659287) (lf 981897979403911246) (lf 9002956965054864048184) (lf 14429659287)) (node (lf 66524279021593) (lf 1080976068271767596) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693605) (lf 122605479165972) (lf 7315693605) (lf 7315693605)) (node (lf 8657838145) (lf 7305739390291907379208) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 702645108243398680) (lf 778273) (lf 778273)) (node (lf 1035945575395639430) (lf 100062001102902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016824881924623630630988) (lf 118758396649510) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3350935) (lf 891789696731480076) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 7305649324896429572116) (lf 1138823)) (node (lf 1826959) (lf 83567179038744) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 1080976068271767616) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 118760074985514) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3506557) (lf 7305676355290286866468) (lf 11476770955)) (node (lf 10920940896786378424328) (lf 8043699236229295472668) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 46734814781461) (lf 1135039055815114848) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 129749620613188) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422724115) (lf 107214061338670) (lf 7305739408983605051434) (lf 3422724115)) (node (lf 31339638464533) (lf 6443139112) (lf 31339638464533) (lf 31339638464533)) (node (lf 12839492374438240485452) (lf 801717705861644300) (lf 12839492374438240485452) (lf 12839492374438240485452)) (node (lf 8389566573) (lf 630578719186059272) (lf 8389566573) (lf 8389566573))) (node (node (lf 88520954912905) (lf 136352529055840) (lf 1099005860212703300) (lf 88520954912905)) (node (lf 138001260109979) (lf 837765193840148526) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 747687704472633380) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 9002956938666584981512) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 7305712375291212873748) (lf 2483134469)) (node (lf 303139) (lf 9150404799263056248856) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 131948912312384) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662171752) (lf 909832140035276850) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 86321394720907) (lf 89620398538776) (lf 972878685588095012) (lf 86321394720907)) (node (lf 1053944578863022218) (lf 100059182366760) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804116164759) (lf 747672311309844488) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 1062972120894373958) (lf 16577781943) (lf 16577781943))) (node (node (lf 29138736029715) (lf 963877534855512118) (lf 8707691962986127622194) (lf 29138736029715)) (node (lf 135801968418983) (lf 102258474123308) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 118760074739724) (lf 876645) (lf 876645)) (node (lf 974943) (lf 6567779555349635563528) (lf 974943) (lf 974943))) (node (node (lf 3959660571) (lf 79169132494864) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 138546787123252) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 945860936114782244) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227941) (lf 6567779557548658819084) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 945837291111743508) (lf 4765048839)) (node (lf 11074289796) (lf 1080947480969510936) (lf 11074289796) (lf 11074289796)) (node (lf 113813078204559) (lf 1135019264605683788) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974505) (lf 891813887665029176) (lf 1974505) (lf 1974505))) (node (node (lf 5301985295) (lf 981891931620196380) (lf 8707773020082839044132) (lf 5301985295)) (node (lf 16040452263) (lf 117653515960360) (lf 16040452263) (lf 16040452263)) (node (lf 8255135819) (lf 891787499385962504) (lf 8255135819) (lf 8255135819)) (node (lf 141303956283577) (lf 118761350226002) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85772108734610) (lf 131952334995520) (lf 1044936275599589432) (lf 85772108734610)) (node (lf 31339772715033) (lf 112155286831148) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925315) (lf 747678908379611156) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 9002758780282980319240) (lf 1958079) (lf 1958079))) (node (node (lf 10477894764999764770828) (lf 837748701165731856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630279) (lf 138546787287092) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 860285396503117862) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 972870987395973132) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79790579942186610048679940) (lf 3506545) (lf 8707908119275567382548) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 918820090991181852) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222141603906) (lf 1080983764853276756) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 108864469516356) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971768328) (lf 131954482479144) (lf 972878685722312742) (lf 1224996691971768328)) (node (lf 92484965266054652776169490) (lf 117653516058664) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6107603021) (lf 1098983321566609416) (lf 6107603021) (lf 6107603021)) (node (lf 8389615675) (lf 134154915668084) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 119852807913507) (lf 8707908139066776682552) (lf 14429642887)) (node (lf 16644513974) (lf 113256140750892) (lf 16644513974) (lf 16644513974)) (node (lf 15906709733) (lf 909832138022010900) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 8560117987306438590472) (lf 3162371) (lf 3162371))) (node (node (lf 778263) (lf 702645111196188696) (lf 778263) (lf 778263)) (node (lf 7047012361) (lf 9150503894947532996662) (lf 7047012361) (lf 7047012361)) (node (lf 110016824881924623227781164) (lf 1044957720237375526) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3473729) (lf 1062926485121695756) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 8707773006888699510796) (lf 90117)) (node (lf 1319055) (lf 83567179005976) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 981884780768084022) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104127590605) (lf 1099000915765919782) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83572078723204) (lf 3252619) (lf 6789149506826970382372) (lf 83572078723204)) (node (lf 8486322024707295297670) (lf 85767544537116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 138546787385428) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 122609103093828) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187983) (lf 113262784528428) (lf 945847186716393510) (lf 1187983)) (node (lf 837769598262853778) (lf 138546787123240) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8389353501) (lf 1004384090159480844) (lf 8389353501) (lf 8389353501)) (node (lf 16980598971) (lf 1099005865245966440) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330320810210796666888) (lf 136352529055828) (lf 1098987168514752580) (lf 10330320810210796666888)) (node (lf 1531963) (lf 136347495596076) (lf 1531963) (lf 1531963)) (node (lf 16443547813) (lf 118760074805268) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 118756383162376) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3359055) (lf 9002749779680795328532) (lf 1335435)) (node (lf 6509830173) (lf 819738698689445912) (lf 6509830173) (lf 6509830173)) (node (lf 8634058123378647646346) (lf 1080977167783411776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 1062942977796333610) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3506559) (lf 6789203550022498926628) (lf 13624369291)) (node (lf 32438747488267) (lf 963856087936303132) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135043605) (lf 129757338239039) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 909835982755938374) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 107214597963828) (lf 8707691958588081111082) (lf 10134659219)) (node (lf 31339772796967) (lf 131948912312360) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374437837766684) (lf 76972189843468) (lf 12839492374437837766684) (lf 12839492374437837766684)) (node (lf 141304224719085) (lf 6051198663690790535176) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007061) (lf 684626311150501904) (lf 9003056051943247773766) (lf 119309428007061)) (node (lf 2064570) (lf 100061195714612) (lf 2064570) (lf 2064570)) (node (lf 9076870068535266164902) (lf 1004400584444756004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293461) (lf 9003056017858387312648) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9002812830075578630164) (lf 9463472261)) (node (lf 1368227) (lf 1080947480969347096) (lf 1368227) (lf 1368227)) (node (lf 15906480269) (lf 927853679867445324) (lf 15906480269) (lf 15906480269)) (node (lf 16175194349) (lf 122610043469874) (lf 16175194349) (lf 16175194349))) (node (node (lf 702640716170477700) (lf 878301993096364056) (lf 909817289648930852) (lf 702640716170477700)) (node (lf 59926403915789) (lf 5637505064) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798001593970114710) (lf 860285394489851912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515496) (lf 118760813355082) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 46732801187861) (lf 927843788759089210) (lf 9002902918560800620594) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 6442876972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 1044957718492545036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 972867688592605192) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 79168327221264) (lf 12550643867) (lf 12550643867)) (node (lf 1441222253865320480) (lf 1117004865827602484) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 136355549880548) (lf 1044940127917113380) (lf 136355549880548) (lf 136355549880548)) (node (lf 3211559) (lf 972867688861040652) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3506539) (lf 972886381095862292) (lf 11208351879)) (node (lf 30239724216359) (lf 85764860084252) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174915729) (lf 1135020364117213262) (lf 16174915729) (lf 16174915729)) (node (lf 7986896947) (lf 945857083193573432) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222795) (lf 10939170856) (lf 1062968270321975332) (lf 11745222795)) (node (lf 1425552) (lf 100059853537320) (lf 1425552) (lf 1425552)) (node (lf 138003407855771) (lf 945830694914506760) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185273) (lf 1062964968028889170) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3691192343) (lf 112156629106723) (lf 8560181064089500958776) (lf 3691192343)) (node (lf 66524816023605) (lf 6442975276) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876069) (lf 860285395295158292) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 8560054936911655288840) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805813397) (lf 918813495263854608) (lf 10805813397) (lf 10805813397)) (node (lf 98531217821735768159698950) (lf 138546787385396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 91265841004582) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 7305739392490930634764) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 8707908114877520871436) (lf 155659)) (node (lf 1269903) (lf 963853888912687128) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 927843784262795322) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135039063399416012) (lf 105014769516586) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1006739467) (lf 3506553) (lf 972868789983297572) (lf 1006739467)) (node (lf 31338833174537) (lf 918820090991345692) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089988771729391762) (lf 9298140915524447191126) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582258228) (lf 14497079364) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10805715085) (lf 10939531308) (lf 8707755006783841157158) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 1080976068271767592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389402701) (lf 860278797688422412) (lf 8389402701) (lf 8389402701)) (node (lf 16846250171) (lf 1099008059235991647) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345582600) (lf 119857706958938) (lf 118761349333060) (lf 10330428900450345582600)) (node (lf 12550824107) (lf 131948912312364) (lf 12550824107) (lf 12550824107)) (node (lf 7047274535) (lf 1044957719029415956) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 972886380290555912) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 8560036929110215540756) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 83569326587928) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710789) (lf 131948912214080) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040714415) (lf 860288695843356722) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957921293) (lf 107212047712272) (lf 8560090981101837107236) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 1116978477548601372) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119311441748167) (lf 860268901815189512) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130803) (lf 1004418178912763974) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 117660831105076) (lf 1062942977796112426) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 95661001654316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 1004411577950584844) (lf 778327) (lf 778327)) (node (lf 1153060609606975724) (lf 7305577260705321746440) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 119309428007049) (lf 684626313834856464) (lf 1098997070428012626) (lf 119309428007049)) (node (lf 2064540) (lf 112155286831156) (lf 2064540) (lf 2064540)) (node (lf 8121098345) (lf 90166329376804) (lf 8121098345) (lf 8121098345)) (node (lf 3490077) (lf 7453151215494289850380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 7748461254658811691028) (lf 11074117765)) (node (lf 29140078370853) (lf 918817893310365720) (lf 29140078370853) (lf 29140078370853)) (node (lf 12322920488879339913230) (lf 1135019264605585484) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974511) (lf 1062954527366152242) (lf 1974511) (lf 1974511))) (node (node (lf 918820095354028164) (lf 963877532842246168) (lf 1062939679261229092) (lf 918820095354028164)) (node (lf 1433647) (lf 131948911886376) (lf 1433647) (lf 1433647)) (node (lf 136354006220952) (lf 860288693024784392) (lf 136354006220952) (lf 136354006220952)) (node (lf 136905775554777) (lf 1044957722653294666) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 83418980840614172431630340) (lf 1135014320964337722) (lf 1098997068280528946) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 100059853537324) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 1098983321835044876) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 6272640657369000624136) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 963849490866208784) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 113256140750900) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 1062939679261450276) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 6272640659568023879692) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 9002920916466635718676) (lf 13356032135)) (node (lf 56628540203047) (lf 918820090991149084) (lf 56628540203047) (lf 56628540203047)) (node (lf 131955221430416) (lf 1080977167783559246) (lf 131955221430416) (lf 131955221430416)) (node (lf 16577896691) (lf 122610043519032) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 10939269160) (lf 9003074047650059616292) (lf 13892968591)) (node (lf 16107552912) (lf 963870381587218472) (lf 16107552912) (lf 16107552912)) (node (lf 1126021967331868826) (lf 122610043125768) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445854497302812360888) (lf 1099000918718709842) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893331) (lf 1135019264605519907) (lf 8560199078488010473528) (lf 10268893331)) (node (lf 35737953443865) (lf 112155823800364) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047258149) (lf 828743701672427540) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 8560090965708674318344) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 1134986279256752144) (lf 270363) (lf 270363)) (node (lf 1035945575865442498) (lf 918834384642506806) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930605) (lf 945847187588923430) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391803) (lf 8560117989505461846028) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 6567779561946705330196) (lf 1204357)) (node (lf 1564823) (lf 1116976278524985368) (lf 1564823) (lf 1564823)) (node (lf 129207314784459) (lf 112155823800384) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 1004413778987139114) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3391869) (lf 6567806592340562624548) (lf 5033517067)) (node (lf 57728185999397) (lf 1080949679992602652) (lf 57728185999397) (lf 57728185999397)) (node (lf 7852433491) (lf 1135026961187078234) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028083) (lf 127550328922180) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187977) (lf 878301994572759086) (lf 6789203553321033809962) (lf 1187977)) (node (lf 29140480991253) (lf 981897974504865832) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704884253) (lf 765688908842614796) (lf 5704884253) (lf 5704884253)) (node (lf 68727732084845) (lf 6124949611188743929864) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101715094462601) (lf 1135026965952036954) (lf 129756868476996) (lf 101715094462601)) (node (lf 16845856939) (lf 819750793317351470) (lf 16845856939) (lf 16845856939)) (node (lf 16577798375) (lf 1098983322371915796) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 8560199052099731406856) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3293523) (lf 9002776801278559600660) (lf 2483101701)) (node (lf 10805813393) (lf 819738699360550936) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710733) (lf 1117010363385823296) (lf 59928551710733) (lf 59928551710733)) (node (lf 70926084186217) (lf 891817741525762098) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 81000833945388945089052676) (lf 981891930814890000) (lf 7305739405685070168100) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 1134992876326617116) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311441649815) (lf 738665112055087112) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 1044943972181205062) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 927841589735833654) (lf 8707908131370195288106) (lf 14161436819)) (node (lf 101717107859607) (lf 95663149137964) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 945860934504169484) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 9002677715489687502856) (lf 1007727) (lf 1007727))) (node (node (lf 7969822186296669536392) (lf 79167790317584) (lf 1099008065946943596) (lf 7969822186296669536392)) (node (lf 516151) (lf 6442975284) (lf 516151) (lf 516151)) (node (lf 108807751488355205487820840) (lf 1004411579561197604) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490079) (lf 8707529812508821061644) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 9002839851673342902292) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 963853888913047576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 9298140910026889052236) (lf 16040714439) (lf 16040714439)) (node (lf 1974509) (lf 105015709040696) (lf 1974509) (lf 1974509))) (node (node (lf 5301739535) (lf 89620667007004) (lf 8707755005684329529380) (lf 5301739535)) (node (lf 11745452175) (lf 112155286732840) (lf 11745452175) (lf 11745452175)) (node (lf 1794139) (lf 74773166587912) (lf 1794139) (lf 1794139)) (node (lf 136905775325369) (lf 1098989372571549770) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86321931657349) (lf 119859854393408) (lf 909828284765208632) (lf 86321931657349)) (node (lf 35737953558569) (lf 1116992771199516716) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892547) (lf 738671709124853780) (lf 1892547) (lf 1892547)) (node (lf 2023647) (lf 972868788104249352) (lf 2023647) (lf 2023647))) (node (node (lf 1286173) (lf 981863889644191760) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 6443139124) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1099000915631702052) (lf 16040960235) (lf 16040960235)) (node (lf 3408175) (lf 6789167508031340363788) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1677860873) (lf 3441009) (lf 1044953870738718740) (lf 1677860873)) (node (lf 88859811084653856798556166) (lf 1134992876326158364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618231379) (lf 117654187327572) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 1062950674377728056) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224988445433233416) (lf 117660831105064) (lf 828753595465138214) (lf 1224988445433233416)) (node (lf 63225878454323) (lf 112155286831144) (lf 63225878454323) (lf 63225878454323)) (node (lf 6510305357) (lf 1062954524547579912) (lf 6510305357) (lf 6510305357)) (node (lf 9445854496202495295672) (lf 129756869156972) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12282159251) (lf 113260637192270) (lf 1044953873154637880) (lf 12282159251)) (node (lf 94300641405253634983526424) (lf 1117004865827602476) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 7852564549) (lf 891817739512496148) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 7453313342881852227592) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 702645109048705048) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 1080963973643763766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016382146554406048989228) (lf 122610043371558) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375425) (lf 909804095509397516) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 7748371182666264117268) (lf 1204359)) (node (lf 8191210140627507527822) (lf 918817891967926296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509461643) (lf 1117004865827602496) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 118758665084970) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 3359103) (lf 7453250307880231714852) (lf 13624254603)) (node (lf 1400875) (lf 918820092333621276) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 1135043453861691488) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105330) (lf 129757338239044) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5570207763) (lf 963877534318641198) (lf 7453313361573549899818) (lf 5570207763)) (node (lf 64325255864357) (lf 131948912214056) (lf 64325255864357) (lf 64325255864357)) (node (lf 12839366270349736509468) (lf 1004400582834143244) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 14020102025499227619436) (lf 7305541231908302716936) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 101715631349909) (lf 138551552344160) (lf 8560199086184591867974) (lf 101715631349909)) (node (lf 138001260044443) (lf 918829987938271278) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 1004393987374891044) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 1044953869933412360) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3473751) (lf 7748434233061047418900) (lf 4630618117)) (node (lf 319523) (lf 918817891968090136) (lf 319523) (lf 319523)) (node (lf 7315496973) (lf 136347495694400) (lf 7315496973) (lf 7315496973)) (node (lf 1657395039200723052) (lf 1004413779524010034) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 112710479093899) (lf 107212584583192) (lf 8560118002699601379364) (lf 112710479093899)) (node (lf 8633913991695749628042) (lf 102258474057768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061571270) (lf 1004393985495842824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 1098987168514957382) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 100066497658934) (lf 9002839868166017318962) (lf 29139004497941)) (node (lf 135801968418967) (lf 4295393324) (lf 135801968418967) (lf 135801968418967)) (node (lf 942181) (lf 118756651819020) (lf 942181) (lf 942181)) (node (lf 909407) (lf 6789140484234552836104) (lf 909407) (lf 909407))) (node (node (lf 6107144219) (lf 918813493921382416) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 112155823800372) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465828) (lf 1004418176631062564) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260709) (lf 6789140486433576091660) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 118757188468756) (lf 9597689991)) (node (lf 15302172834) (lf 981868288093667352) (lf 15302172834) (lf 15302172834)) (node (lf 8781650092016033906830) (lf 9150666036628746534988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105585) (lf 1004411580903374904) (lf 2105585) (lf 2105585))) (node (node (lf 9731956875) (lf 107212853477404) (lf 972892979239469092) (lf 9731956875)) (node (lf 16040452239) (lf 6442876968) (lf 16040452239) (lf 16040452239)) (node (lf 6107521051) (lf 1004411577682149384) (lf 6107521051) (lf 6107521051)) (node (lf 136905641238745) (lf 118761349439570) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 83572884127876) (lf 136350381572160) (lf 1062950674377506872) (lf 83572884127876)) (node (lf 66524279136297) (lf 113254932676652) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925283) (lf 1004393986301149204) (lf 1925283) (lf 1925283)) (node (lf 1827007) (lf 6789167505832317108232) (lf 1827007) (lf 1827007))) (node (node (lf 86322065875085) (lf 918813493921579024) (lf 86322065875085) (lf 86322065875085)) (node (lf 5839118407) (lf 117654187327540) (lf 5839118407) (lf 5839118407)) (node (lf 16040943819) (lf 1004400584578973734) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 8560054939110678544396) (lf 3277107) (lf 3277107)))) (node (node (node (lf 84122371432583) (lf 3539313) (lf 9003056024455457079316) (lf 84122371432583)) (node (lf 819750800901554310) (lf 85767544471580) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102157552558725185994768402) (lf 1117012562409111636) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 108858027065412) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 136350381572136) (lf 8560118003799113007142) (lf 79724190736521)) (node (lf 92487031301390908245950482) (lf 119852807749672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389353557) (lf 1098953083654496264) (lf 8389353557) (lf 8389353557)) (node (lf 8255135803) (lf 134154915053663) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 119859854393428) (lf 9003056044246666379320) (lf 14429905047)) (node (lf 136351858475160) (lf 117653516222508) (lf 136351858475160) (lf 136351858475160)) (node (lf 16443580645) (lf 909808494965243924) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 8707691939896383438856) (lf 3187075) (lf 3187075))) (node (node (lf 778255) (lf 9150287705672744402968) (lf 778255) (lf 778255)) (node (lf 7046995977) (lf 927841585239539766) (lf 7046995977) (lf 7046995977)) (node (lf 139104396091627) (lf 1062954526560845862) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506497) (lf 972886380558991372) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 9002956940865608237068) (lf 155653)) (node (lf 1564833) (lf 918817891967893528) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385855918146) (lf 102260219052090) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9298240007368016167116) (lf 860285396771553322) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83572548509830) (lf 3375481) (lf 747687702660694052) (lf 83572548509830)) (node (lf 31338833174565) (lf 85768349843484) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361344659) (lf 1135039055815114836) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329169461) (lf 115461539381316) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88520417976457) (lf 10939433004) (lf 1044926379994939430) (lf 88520417976457)) (node (lf 1089973376620322978) (lf 112155823800360) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510256205) (lf 860277698176778252) (lf 6510256205) (lf 6510256205)) (node (lf 16846315739) (lf 1099005860212703327) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 138551552344148) (lf 118760812396612) (lf 10330428900450345598996)) (node (lf 67623924949035) (lf 138546787287084) (lf 67623924949035) (lf 67623924949035)) (node (lf 1099008067021611172) (lf 118757188689940) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3293443) (lf 1044909887320522760) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3440975) (lf 6789149498030877360148) (lf 1597579)) (node (lf 2214797329) (lf 83567179104280) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 1117005965339246656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 1062972119015325738) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 801730898189238308) (lf 13624500363)) (node (lf 58827831894059) (lf 981870486714220572) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 860264503768612872) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1004413780866187334) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 107214866432052) (lf 9002839863767970807850) (lf 10403094675)) (node (lf 31339772796951) (lf 136347495694376) (lf 31339772796951) (lf 31339772796951)) (node (lf 1826911) (lf 122604942295052) (lf 1826911) (lf 1826911)) (node (lf 17249050869) (lf 6567707497755597504520) (lf 17249050869) (lf 17249050869))) (node (node (lf 101715631349897) (lf 684626311687372816) (lf 1062968272872112202) (lf 101715631349897)) (node (lf 16912957596) (lf 100062001020980) (lf 16912957596) (lf 16912957596)) (node (lf 1908841) (lf 860288694903832612) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 6051198665889813790732) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3293533) (lf 828743699860488212) (lf 10000343173)) (node (lf 1400995) (lf 1116976278525181976) (lf 1400995) (lf 1400995)) (node (lf 129756131049612) (lf 963882476215369804) (lf 129756131049612) (lf 129756131049612)) (node (lf 16175194349) (lf 1044940128856637490) (lf 16175194349) (lf 16175194349))) (node (node (lf 7526974222789667537028) (lf 89620398735384) (lf 945846087204765732) (lf 7526974222789667537028)) (node (lf 1351104630041640972) (lf 117653515894824) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 136903762043033) (lf 801715506838388744) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872528070710259515448) (lf 118760812568650) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83417800140907063963435012) (lf 107214866645050) (lf 9002920932959310135346) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 131948911951916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 1062954524816015372) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 8560027915313891016712) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 79169132527632) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 1135019264605519924) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 1044925280483532836) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 8560027917512914272268) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 8560181044298291658772) (lf 13355835527)) (node (lf 30239321546759) (lf 85765396955164) (lf 30239321546759) (lf 30239321546759)) (node (lf 16107815116) (lf 963883576398102606) (lf 16107815116) (lf 16107815116)) (node (lf 8255332435) (lf 1004418177973239864) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706443) (lf 13086654504) (lf 1098997067341004836) (lf 13892706443)) (node (lf 1966254) (lf 918834384642424872) (lf 1966254) (lf 1966254)) (node (lf 138003407790235) (lf 1004418174752014344) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956054201) (lf 1062972121699680338) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838675991) (lf 112161125564492) (lf 8707755016679445807160) (lf 5838675991)) (node (lf 31339638497305) (lf 131948912050220) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315726437) (lf 801722103908155412) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 8707628889501600137224) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805813389) (lf 927820694518611984) (lf 10805813389) (lf 10805813389)) (node (lf 127008023109831) (lf 1117024657037197364) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 122606687125542) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506487) (lf 7453313345080875483148) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 9003074034455920082956) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 981868287690604568) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 981886979388637242) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135037413930598604) (lf 93464864260138) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2885787659) (lf 3539321) (lf 8560036937906308562980) (lf 2885787659)) (node (lf 57728185999399) (lf 85767544635420) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970752647314) (lf 1135024762163822678) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434528969722038816768052) (lf 14496292932) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10805715085) (lf 13087014956) (lf 9002956955159259398182) (lf 10805715085)) (node (lf 31339638579237) (lf 1117004865827602472) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510190621) (lf 747674510333100044) (lf 6510190621) (lf 6510190621)) (node (lf 16846119099) (lf 1099008066416705644) (lf 16846119099) (lf 16846119099))) (node (node (lf 84122774184073) (lf 119859854442586) (lf 1044950569250865220) (lf 84122774184073)) (node (lf 12550824091) (lf 136347495694380) (lf 12550824091) (lf 12550824091)) (node (lf 7449927719) (lf 1062954525352886292) (lf 7449927719) (lf 7449927719)) (node (lf 3178765) (lf 8560181037701221892104) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3195219) (lf 9002758786880050085908) (lf 1089541)) (node (lf 6509830161) (lf 1080947480969248792) (lf 6509830161) (lf 6509830161)) (node (lf 42336231399437) (lf 136347495596096) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 105015306387506) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143965709) (lf 878304191582781456) (lf 8707664933691781955620) (lf 42333143965709)) (node (lf 102816082649227) (lf 1134992876326518812) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804250415315) (lf 666607518017028104) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130791) (lf 118760544133190) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 10939531316) (lf 8560181056392919564330) (lf 14161207443)) (node (lf 101717107957927) (lf 819750793317302316) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 909832137485139980) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 7748299118475156291592) (lf 1056891) (lf 1056891))) (node (node (lf 6789122479188201341064) (lf 684626314640162832) (lf 9003056058540317540434) (lf 6789122479188201341064)) (node (lf 1564735) (lf 113254932676660) (lf 1564735) (lf 1564735)) (node (lf 66528037642281) (lf 122606552907812) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 7748299120674179547148) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 972878684514353172) (lf 11074183301)) (node (lf 55528894308389) (lf 9150503878454858579992) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893198023) (lf 8043744298613848326220) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 1098983324385181746) (lf 16175177961) (lf 16175177961))) (node (node (lf 918820095555379332) (lf 89620398997528) (lf 1098968476817063972) (lf 918820095555379332)) (node (lf 11142328850567594852366) (lf 136347495268392) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136354006220952) (lf 828737104602660872) (lf 136354006220952) (lf 136354006220952)) (node (lf 136905775554745) (lf 1062960575552520266) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371454885892) (lf 113260637044800) (lf 9003056040948131495986) (lf 83418980840616371454885892)) (node (lf 31339772813353) (lf 918834384642424876) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876131) (lf 1098955282677751820) (lf 1876131) (lf 1876131)) (node (lf 2056415) (lf 6789149491433807593480) (lf 2056415) (lf 2056415))) (node (node (lf 14698111115) (lf 79171280011280) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 1117005965339246644) (lf 680003) (lf 680003)) (node (lf 8255266891) (lf 1062972118612672548) (lf 8255266891) (lf 8255266891)) (node (lf 3326251) (lf 6789149493632830849036) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 972892978165727252) (lf 7305658333200028598407)) (node (lf 56628003266567) (lf 85767544438812) (lf 56628003266567) (lf 56628003266567)) (node (lf 16107815056) (lf 1117005965339394126) (lf 16107815056) (lf 16107815056)) (node (lf 16846332147) (lf 1044940129259290680) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 112163272884264) (lf 6789167522324991524902) (lf 7600842263877932630150)) (node (lf 1966224) (lf 100062001020968) (lf 1966224) (lf 1966224)) (node (lf 1126021967331803290) (lf 1044940126038065160) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445854497302812229816) (lf 127557845901416) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10268893319) (lf 1135019269370642508) (lf 8707773031077955321912) (lf 10268893319)) (node (lf 66524816023593) (lf 981896874993221676) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852630117) (lf 105013293121556) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 9002812823478508863496) (lf 8657969249) (lf 8657969249))) (node (node (lf 270359) (lf 981863890047156240) (lf 270359) (lf 270359)) (node (lf 963883583311200390) (lf 927841584031465526) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129722466349) (lf 1004418176765280294) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440955) (lf 8707691942095406694412) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 6789140490831622602772) (lf 1335429)) (node (lf 1826967) (lf 1134990677302902808) (lf 1826967) (lf 1826967)) (node (lf 120410282221707) (lf 981896874993221696) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 945860936517435434) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3416479) (lf 6789167521225479897124) (lf 9597722763)) (node (lf 57727112224777) (lf 1116978477548437532) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704933397) (lf 9298239996915272777818) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028069) (lf 127558314950724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319057) (lf 95668450885678) (lf 9002812842170206535722) (lf 1319057)) (node (lf 64324987412517) (lf 113256140750888) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389304349) (lf 1004396184787566604) (lf 8389304349) (lf 8389304349)) (node (lf 70926889558125) (lf 6272523563778688778248) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 119307280507017) (lf 131952334995552) (lf 134154915053636) (lf 119307280507017)) (node (lf 16845856923) (lf 95663149187118) (lf 16845856923) (lf 16845856923)) (node (lf 15638257863) (lf 1099000914557960212) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 8707773004689676255240) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 6789203541226405904404) (lf 4630585349)) (node (lf 10805780625) (lf 7600878297068635340824) (lf 10805780625) (lf 10805780625)) (node (lf 7315497029) (lf 119853210615872) (lf 7315497029) (lf 7315497029)) (node (lf 13577380161132323242088) (lf 891810589130145842) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000834017446539126980612) (lf 89619862126608) (lf 7453313358275015016484) (lf 81000834017446539126980612)) (node (lf 1053944579064422562) (lf 95660598984744) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 135804116164807) (lf 1004392885984198664) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 1044957722384859206) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 927848737836482614) (lf 828760192534904882) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 95663954444332) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922144) (lf 945832893937762316) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007711) (lf 6125057697579801018376) (lf 1007711) (lf 1007711))) (node (node (lf 7969822190145161576584) (lf 79168327188496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516143) (lf 131948912050228) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 909832139095752740) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 9002677717688710758412) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 891794094777991188) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 981868287690965016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165199) (lf 1080976068271931468) (lf 13893165199) (lf 13893165199)) (node (lf 17248952553) (lf 101161445654584) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301723147) (lf 107212853215260) (lf 9002902910864219226148) (lf 5301723147)) (node (lf 16040452267) (lf 113254932578344) (lf 16040452267) (lf 16040452267)) (node (lf 6107586635) (lf 122604673859592) (lf 6107586635) (lf 6107586635)) (node (lf 141303956283625) (lf 1098989367538212938) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 702645114753925252) (lf 10939531328) (lf 945857082321043512) (lf 702645114753925252)) (node (lf 35737953558553) (lf 102258876825644) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892515) (lf 1004392886789505044) (lf 1892515) (lf 1892515)) (node (lf 2023615) (lf 8560036922513145774088) (lf 2023615) (lf 2023615))) (node (node (lf 15944730714125) (lf 79171280076816) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704884293) (lf 131948912214068) (lf 5704884293) (lf 5704884293)) (node (lf 16846266603) (lf 860280998456541222) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 765688907030675468) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2751602697) (lf 3457393) (lf 1062968269248233492) (lf 2751602697)) (node (lf 88859811120682653817520134) (lf 85765396987932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63228026216531) (lf 1135024762163740756) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 1098979471933562936) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784716) (lf 10939531304) (lf 7305739406784581795878) (lf 1224996691971784716)) (node (lf 32439284424723) (lf 113254932676648) (lf 32439284424723) (lf 32439284424723)) (node (lf 8389402715) (lf 1062924286098661384) (lf 8389402715) (lf 8389402715)) (node (lf 2056315) (lf 129756868477023) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 113262784675918) (lf 1062968271664152632) (lf 14429642899)) (node (lf 136901614297241) (lf 1135019264605519916) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852564517) (lf 891794096455729172) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 7748461248061741924360) (lf 17249050865) (lf 17249050865))) (node (node (lf 221199) (lf 7526974227183351070744) (lf 221199) (lf 221199)) (node (lf 7047012421) (lf 1116992771199598646) (lf 7047012421) (lf 7047012421)) (node (lf 110016824881924623630434348) (lf 1044940128051331110) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3408193) (lf 118756651597836) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 972867689397911572) (lf 1335431)) (node (lf 2214830105) (lf 83568521216024) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478226456770) (lf 1135019264605519936) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194343) (lf 1044940128319766570) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3383707) (lf 972870989006585892) (lf 11476787339)) (node (lf 32438747504683) (lf 9298077833243826683932) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852433477) (lf 122606552866852) (lf 7852433477) (lf 7852433477)) (node (lf 136355885498596) (lf 134153237332036) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5570224147) (lf 981891932828155950) (lf 7748461266753439596586) (lf 5570224147)) (node (lf 64325255864341) (lf 138546787287080) (lf 64325255864341) (lf 64325255864341)) (node (lf 12839492374438240485404) (lf 860288693293219852) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 139105067245805) (lf 7453115184498247565320) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119307817394325) (lf 1117024662070427760) (lf 1044953874094161990) (lf 119307817394325)) (node (lf 9224227823600260169882) (lf 981880382318870574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 860280998322323492) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 1062968268442927112) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 972875385979420692) (lf 2483200005)) (node (lf 352291) (lf 927825091357048856) (lf 352291) (lf 352291)) (node (lf 15906480331) (lf 1117024657037197376) (lf 15906480331) (lf 15906480331)) (node (lf 1657395039200723048) (lf 1004418177570586674) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 86321394720901) (lf 107212584615960) (lf 8707691955289546227748) (lf 86321394720901)) (node (lf 24741897609229) (lf 4295327784) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191327264458147414166) (lf 860280996443275272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 1099000917913403462) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190542357) (lf 107214598307894) (lf 945853783786160178) (lf 46731190542357)) (node (lf 135801968320663) (lf 112155286732844) (lf 135801968320663) (lf 135801968320663)) (node (lf 876647) (lf 122610043158540) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 738665110243147784) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107389979) (lf 79170474672144) (lf 6107389979) (lf 6107389979)) (node (lf 1441187619047669792) (lf 981896874993221684) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 131957033582820) (lf 118760074936356) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309861) (lf 738667309266403340) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 1044916484390289428) (lf 10134560903)) (node (lf 125355399856260) (lf 1080947480969609240) (lf 125355399856260) (lf 125355399856260)) (node (lf 16174932173) (lf 963883575726997582) (lf 16174932173) (lf 16174932173)) (node (lf 1990771) (lf 909828286174543928) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 1135014318951071772) (lf 8560235096289913225252) (lf 9731956871)) (node (lf 131403384938639) (lf 131948911951912) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626072694859) (lf 909801897895477256) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238713) (lf 122610043732050) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85771907383428) (lf 138551552344128) (lf 1098979471933341752) (lf 85771907383428)) (node (lf 66524279136281) (lf 5637668908) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 860280997248581652) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 765686708007419912) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361557) (lf 79170474868752) (lf 10537361557) (lf 10537361557)) (node (lf 6912860231) (lf 119853210615860) (lf 6912860231) (lf 6912860231)) (node (lf 16040943787) (lf 860288695038050342) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 6789203536828359393292) (lf 3309875) (lf 3309875)))) (node (node (node (lf 684626317392527492) (lf 3178869) (lf 9003074038853966594068) (lf 684626317392527492)) (node (lf 1035927981531652258) (lf 85768349777948) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102158438002440724053245970) (lf 1135026961187029076) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 122608834625604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956877) (lf 4496719916) (lf 8707691956389057855526) (lf 9731956877)) (node (lf 92487031319405306755432466) (lf 6442975272) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6107602973) (lf 1099000913752653832) (lf 6107602973) (lf 6107602973)) (node (lf 16980599027) (lf 134155385634932) (lf 16980599027) (lf 16980599027))) (node (node (lf 7896026202252887867526) (lf 6443139107) (lf 945864778902454340) (lf 7896026202252887867526)) (node (lf 136351858475160) (lf 119852807913516) (lf 136351858475160) (lf 136351858475160)) (node (lf 15638241445) (lf 1004413777510744084) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 9002839845076273135624) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 83565836828696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 9150512902146787754038) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 1062940778773078054) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522881) (lf 8560181039900245147660) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 1044953870201847820) (lf 90119)) (node (lf 1826977) (lf 927825091356852248) (lf 1826977) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 918836585008037946) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1135039063399416036) (lf 860288695306485802) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 83572548509828) (lf 3424633) (lf 7305658340891777351716) (lf 83572548509828)) (node (lf 22542605918217) (lf 819740898383806492) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970954113218) (lf 1135043453861691476) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389332) (lf 115455096930372) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731940489) (lf 117660831105068) (lf 1098969576328691750) (lf 9731940489)) (node (lf 1089971177395601554) (lf 981896874993221672) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389402709) (lf 738667311078342668) (lf 8389402709) (lf 8389402709)) (node (lf 16846315707) (lf 1099005867393450088) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 981902379597906006) (lf 1044946171204288580) (lf 10330428896601853558792)) (node (lf 11585104751532957909018) (lf 117654187327532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892455) (lf 1044940126843371540) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 1062924286098440200) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3457359) (lf 747678906567671828) (lf 1335443)) (node (lf 4362346521) (lf 918817891967991832) (lf 4362346521) (lf 4362346521)) (node (lf 1679437) (lf 119852807913536) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 1098983323848310826) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 878287698908119056) (lf 7305712384087305895972) (lf 7453250302387237781643)) (node (lf 90067113590792198824411146) (lf 85768350105628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12618104422856248672278) (lf 630578720997998600) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 945864786217418822) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 10939269172) (lf 891806189405896746) (lf 12013707411)) (node (lf 65424767508531) (lf 138546787385384) (lf 65424767508531) (lf 65424767508531)) (node (lf 794719) (lf 891817738975625228) (lf 794719) (lf 794719)) (node (lf 17249050861) (lf 6789068426640514777096) (lf 17249050861) (lf 17249050861))) (node (node (lf 119307817394313) (lf 684626312492679184) (lf 8707908148962381332554) (lf 119307817394313)) (node (lf 16912957596) (lf 1116992771199516724) (lf 16912957596) (lf 16912957596)) (node (lf 8121032807) (lf 1004403882979688484) (lf 8121032807) (lf 8121032807)) (node (lf 3424537) (lf 6789068428839538032652) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 7305739396888977145876) (lf 11074084997)) (node (lf 1466531) (lf 1134990677303099416) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 981896874993287244) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 1044932977064927282) (lf 16175194345) (lf 16175194345))) (node (node (lf 918813498284261508) (lf 927848735823216664) (lf 118758262210596) (lf 918813498284261508)) (node (lf 1351139264859291684) (lf 119852807585832) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 16644776150) (lf 1004400582565707784) (lf 16644776150) (lf 16644776150)) (node (lf 13872528070710259417144) (lf 122610043666506) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83418980732527781374738436) (lf 102265520914490) (lf 9002956961756329164850) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 138546787024940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 1062926485121916940) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 8707601867903835865096) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 918813493921415184) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 113255335444532) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 1044957720103157796) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 8707601870102859120652) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 9002902902068126203924) (lf 11208417415)) (node (lf 56628540153895) (lf 819740897712603164) (lf 56628540153895) (lf 56628540153895)) (node (lf 13826097296) (lf 981897974907617358) (lf 13826097296) (lf 13826097296)) (node (lf 8255332403) (lf 118760075100216) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222791) (lf 100066497314856) (lf 8707908128071660404772) (lf 11745222791)) (node (lf 16107552912) (lf 927841584031383592) (lf 16107552912) (lf 16107552912)) (node (lf 1126021967331868874) (lf 118760074706952) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136904835801273) (lf 1098993770618060882) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5838659603) (lf 112156629106755) (lf 9002902921859335503928) (lf 5838659603)) (node (lf 66524279119913) (lf 136347495432236) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852597349) (lf 1004400583371014164) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 6789203534629336137736) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312397) (lf 981863889644453904) (lf 10537312397) (lf 10537312397)) (node (lf 118211393151111) (lf 1135039055815114804) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 1004411579695415334) (lf 1941613) (lf 1941613)) (node (lf 3277113) (lf 7748461250260765179916) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 6125057704176870785044) (lf 1106053)) (node (lf 1826971) (lf 83569326489624) (lf 1826971) (lf 1826971)) (node (lf 120410416455883) (lf 102261024522298) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063399366860) (lf 122606955561002) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5033271307) (lf 3187075) (lf 8707610890496253411364) (lf 5033271307)) (node (lf 57727112241161) (lf 981870486714056732) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 1080983764853325914) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 14967046212) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1187981) (lf 131952334995500) (lf 1044953871946678310) (lf 1187981)) (node (lf 31339638579221) (lf 1135019264605519912) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389402653) (lf 1004393985764278284) (lf 8389402653) (lf 8389402653)) (node (lf 9298289549712696230074) (lf 5460866824533992112136) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715094462613) (lf 1080983770423492698) (lf 1098993765584617540) (lf 101715094462613)) (node (lf 16845856947) (lf 138546787385388) (lf 16845856947) (lf 16845856947)) (node (lf 6912794663) (lf 1062930883168428052) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 8707754990291166740488) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3227987) (lf 6567806583544469602324) (lf 872488965)) (node (lf 6510092321) (lf 1116976278525083672) (lf 6510092321) (lf 6510092321)) (node (lf 7315497035) (lf 138546787287104) (lf 7315497035) (lf 7315497035)) (node (lf 1974385) (lf 97862910771250) (lf 1974385) (lf 1974385))) (node (node (lf 42334217707533) (lf 89619861864464) (lf 9002812838871671652388) (lf 42334217707533)) (node (lf 129205167055019) (lf 981870487116922908) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311441748119) (lf 1004384089891045384) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 122610043633734) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 13087014964) (lf 8707755008982864412714) (lf 12013756563)) (node (lf 101717107957911) (lf 837765192095219756) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 909804096918732812) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 972858892499451912) (lf 1056879) (lf 1056879))) (node (node (lf 7969714099905612644488) (lf 9297843639466133225488) (lf 1062977069904658536) (lf 7969714099905612644488)) (node (lf 532543) (lf 5637668916) (lf 532543) (lf 532543)) (node (lf 7584161833) (lf 891817740586237988) (lf 7584161833) (lf 7584161833)) (node (lf 3408159) (lf 972858892767887372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 738671712145571973) (lf 3473761) (lf 8560117993903508357140) (lf 738671712145571973)) (node (lf 88253503491431971867082756) (lf 927825092565123096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040714443) (lf 963882476886474828) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 1099000916571226162) (lf 16175177961) (lf 16175177961))) (node (node (lf 1171471) (lf 107212585041944) (lf 972886382169604132) (lf 1171471)) (node (lf 11142328850567594819598) (lf 100059182432296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136354006220952) (lf 1004403881100640264) (lf 136354006220952) (lf 136354006220952)) (node (lf 136905775456473) (lf 1062960569982378058) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83418980840616371656237060) (lf 13086916672) (lf 9003074055346641010738) (lf 83418980840616371656237060)) (node (lf 31339772813337) (lf 100061195714604) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 1099000914021089292) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 747672309497905160) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 1116971880478507024) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 117653516222516) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 1098983323445657636) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 7305658327697637818380) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3285391) (lf 8560235087493820203028) (lf 1122313)) (node (lf 56628540137479) (lf 85768349745180) (lf 56628540137479) (lf 56628540137479)) (node (lf 16107798672) (lf 1135020364117311566) (lf 16107798672) (lf 16107798672)) (node (lf 16443662547) (lf 1044936275599810616) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 113262784528424) (lf 8560054953404329705510) (lf 1187857)) (node (lf 1466419) (lf 1116992771199516712) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 1044909887320743944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9187586568371679461560) (lf 127557845188703) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12282175639) (lf 113262784577614) (lf 972892980581646392) (lf 12282175639)) (node (lf 66524816023577) (lf 112156629106732) (lf 66524816023577) (lf 66524816023577)) (node (lf 7315693637) (lf 81370236354580) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 828737102790721544) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 702645107706527768) (lf 270351) (lf 270351)) (node (lf 1035941177349128326) (lf 100061195796534) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68726792233005) (lf 118760074952742) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506491) (lf 9002839847275296391180) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 738671707312914452) (lf 1597573)) (node (lf 1564815) (lf 83566373732376) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 112156629106752) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 1004418177033715754) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403029131) (lf 3473789) (lf 765702101170208804) (lf 10403029131)) (node (lf 57728185999369) (lf 918820091528314908) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158341) (lf 1117024657037197408) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 129755190755396) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 927848737299611694) (lf 828755794488393770) (lf 1204243)) (node (lf 64324987412501) (lf 119852807913512) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389238813) (lf 860285394758287372) (lf 8389238813) (lf 8389238813)) (node (lf 8658067573) (lf 6789032397843495747592) (lf 8658067573) (lf 8658067573))) (node (node (lf 119309428007063) (lf 131954482479200) (lf 1062977062656868420) (lf 119309428007063)) (node (lf 102816351084699) (lf 819750795330633774) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257831) (lf 860278799299035172) (lf 15638257831) (lf 15638257831)) (node (lf 3440913) (lf 8560235080896750436360) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 801722102096216084) (lf 1409392645)) (node (lf 88521156264080) (lf 819738701508034584) (lf 88521156264080) (lf 88521156264080)) (node (lf 5167947789) (lf 1080983764853276736) (lf 5167947789) (lf 5167947789)) (node (lf 13577380161132323242088) (lf 1004411580500721714) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000834017453136196747268) (lf 107212048171024) (lf 7748461263454904713252) (lf 81000834017453136196747268)) (node (lf 1053937981793255562) (lf 3490021416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 118211661586583) (lf 860278797419986952) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1062958370959122502) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 107214598209590) (lf 972878686527619122) (lf 1220629)) (node (lf 135802102669463) (lf 100059182432300) (lf 135802102669463) (lf 135802102669463)) (node (lf 843877) (lf 1004418175020449804) (lf 843877) (lf 843877)) (node (lf 974959) (lf 6272631650169745866760) (lf 974959) (lf 974959))) (node (node (lf 7969822190145161560200) (lf 819734300642836496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564859) (lf 136347495432244) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 1004413778584485924) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 6125057699778824273932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 909808493555908628) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 83569326850072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 131405532717255) (lf 1117004865827766348) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952553) (lf 122607895085112) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301723143) (lf 107212853379100) (lf 8560199067492894195748) (lf 5301723143)) (node (lf 11745419407) (lf 5637570600) (lf 11745419407) (lf 11745419407)) (node (lf 8255135827) (lf 891817738707189768) (lf 8255135827) (lf 8255135827)) (node (lf 141303956283609) (lf 1099000918181838922) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 702645114753925252) (lf 13087014976) (lf 118759604387896) (lf 702645114753925252)) (node (lf 66524816023607) (lf 102260219002924) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 860278798225293332) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 8707610875103090622472) (lf 1958111) (lf 1958111))) (node (node (lf 1946329101) (lf 1116971880478572560) (lf 1946329101) (lf 1946329101)) (node (lf 97926681115943859833552900) (lf 136347495596084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 1004396186532397094) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 7305676342096147333132) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2751668233) (lf 3482023) (lf 1098997066267262996) (lf 2751668233)) (node (lf 100617059360903) (lf 85766202294300) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618214931) (lf 119853210615892) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 1099000916973879352) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 13087014952) (lf 7453313359374526644262) (lf 1224996691971784712)) (node (lf 63225878470707) (lf 5637668904) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510305309) (lf 1062972116733624328) (lf 6510305309) (lf 6510305309)) (node (lf 8389615707) (lf 129757339123820) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 117660831105108) (lf 1098997068683182136) (lf 12282159239)) (node (lf 12416630936) (lf 113255335444524) (lf 12416630936) (lf 12416630936)) (node (lf 6778560549) (lf 1004411578487455764) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 972878683709046792) (lf 17249018097) (lf 17249018097))) (node (node (lf 188431) (lf 702645110390882328) (lf 188431) (lf 188431)) (node (lf 4765294601) (lf 918834385984782390) (lf 4765294601) (lf 4765294601)) (node (lf 110016824868412175078228012) (lf 1044926379995160614) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3440961) (lf 1044912086343778316) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 8560027921910960783380) (lf 1597575)) (node (lf 2214830097) (lf 83569326522392) (lf 2214830097) (lf 2214830097)) (node (lf 8043708269824413548682) (lf 113255335444544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 1044928579018416170) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3408255) (lf 8560054952304818077732) (lf 13624270987)) (node (lf 32438613270539) (lf 927827290783072284) (lf 32438613270539) (lf 32438613270539)) (node (lf 5704818709) (lf 122607492390962) (lf 5704818709) (lf 5704818709)) (node (lf 138554908754148) (lf 134148203995204) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570256915) (lf 95668451147822) (lf 972878685990748202) (lf 5570256915)) (node (lf 64324987297813) (lf 117654187327528) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492374438240419868) (lf 1004403881369075724) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 16980599029) (lf 8559919828922833928200) (lf 16980599029) (lf 16980599029))) (node (node (lf 101715094446217) (lf 1135043458626453624) (lf 1098997069622706246) (lf 101715094446217)) (node (lf 16980074653) (lf 837769590141796404) (lf 16980074653) (lf 16980074653)) (node (lf 16577781927) (lf 1004396186398179364) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 1098997065461956616) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 8560090972305744085012) (lf 4630683653)) (node (lf 417827) (lf 83568521379864) (lf 417827) (lf 417827)) (node (lf 13758980237) (lf 927853679062138956) (lf 13758980237) (lf 13758980237)) (node (lf 1657395039200706664) (lf 118760075051058) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 112710479126669) (lf 878297595049787416) (lf 9002839860469435924516) (lf 112710479126669)) (node (lf 59926403964965) (lf 112155286667304) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798002144061571222) (lf 765686709819359240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 945866978798223434) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029701) (lf 102265520652346) (lf 1098976173398458418) (lf 29138736029701)) (node (lf 7010591510958326464662) (lf 5637570604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 1044940126306500620) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 7305649318299359805448) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 981863889644093456) (lf 10537361555) (lf 10537361555)) (node (lf 1441222253865320504) (lf 112156629106740) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 136355080093924) (lf 118758262431780) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326245) (lf 7305649320498383061004) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 1062930883168206868) (lf 11208302727)) (node (lf 125355399856260) (lf 1116976278525444120) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893214353) (lf 981897974504915022) (lf 13893214353) (lf 13893214353)) (node (lf 7852679251) (lf 1004413779926663224) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 13086588968) (lf 9002956954059747770404) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 136347495333928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855819) (lf 1004413776705437704) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641107641) (lf 1044950569250971730) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85772108734596) (lf 112163272949836) (lf 7748524324844804292664) (lf 85772108734596)) (node (lf 35737953542185) (lf 117653516058668) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990819) (lf 765693306889125908) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 7305676339897124077576) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361549) (lf 79171280175120) (lf 10537361549) (lf 10537361549)) (node (lf 56630687948871) (lf 131948912312372) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250187) (lf 1004403883113906214) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 9002812825677532119052) (lf 3326259) (lf 3326259)))) (node (node (node (lf 684626317392527492) (lf 3277173) (lf 6272640672762163413028) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 7527055294175667142684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020455122562727954) (lf 131948912312404) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 111063492804676) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 10939269164) (lf 9002839861568947552294) (lf 9731956877)) (node (lf 102816619585683) (lf 131948912050216) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389353549) (lf 860268902083624972) (lf 8389353549) (lf 8389353549)) (node (lf 16980599019) (lf 1062977062656868447) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253401) (lf 13087014996) (lf 118760543928388) (lf 1253401)) (node (lf 136351858475160) (lf 6443139116) (lf 136351858475160) (lf 136351858475160)) (node (lf 16443613413) (lf 945860935041040404) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 909801896486141960) (lf 3252619) (lf 3252619))) (node (node (lf 1319067) (lf 83566373699608) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 981884780365381686) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091621) (lf 1098983323579875366) (lf 139104396091621) (lf 139104396091621)) (node (lf 3547567) (lf 8707754992490189996044) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57290ac0fb22e6455c2be90b9008208e42bd91770af245d42b1854d0a8e46e412a82bf2416485207dc0fb0f063dda092c54d0a8e0afc9058125223d1bce381875c8ddf1bcc3a086eea46b1dd4395522b90ce1ee2908c7010e551e0e1fd91568eff0a548dc42538e3210ec2fb40fb84a6455c07d8783013610a48b44253a2ae094c07d477b90ca223c42b40fb8efe45dc908922b21721dec07d9156a45f1c64250868ea44f15342a382bf244d483611c80390586095a3d0c5c90be51dee2a6854b063e0c548269137008a049c01540fb81f61dec0218783886e3fa23bdd20d0f761e0c3d080fb245642e402092110efe45dc2a6854b0a8a00ac08b877b209a128c0a583f502fe458403f83ef021211347f4842d22d11dee08b87b50ef620ac1e3877f22ee049c094913722de198424b847d094a48ba906c0fb084e48ac85c8041047248442b1825504ae483488f82bd1fd2487e021921e81f748ac85c8041078e08e4908877f22ee158c07d8043008a3fa4826831f23fe201c3c387bd23f6095415e920d223d03ee91590b9008208e4908877f22ee158c2a6854b005648cc40288070f061e1c3d087bd01f6447c9068255063e48d207dc041246e045c7338e6b057a3fa407d8107209a030c18f84a303a6053291bc23904ae47ec91ac315209a049c89b5233878e47fc1eb904d092e04a48b752318b960b042f9522f8a9615141fa83f122c148b60bf814aa45715340238258a45308c40d852278572447a07dc10503ce048c07d80c2a44b030c0ed81e10435488e02e805b001e0414910c3910435487e08480c6a437200c433c88310cd485e31782e6820b079408280c2a42b0c5490b911ea42301848b0920f87ea455a3e3d2110f8d205e11883a08eff48542c190b922ae01041e382390afe45d42b1854d0a96151c2a283f507f6483c8b08f77209a01841f78447089a45a4215877f102e447c90682550626485e15c838b226d48362a685450512483240bc5c901260afc20491b9102e16bc3bd88650be548568ab857f22ea094c215843922d2026c7f4477f8efe4134907d1570af645cc2a6854b0a8a399c73583f507f645847bb806107de011422a802b02460664088807e8eff1ef43c388070b0642e48ab8041078e158c3bf91690856127c1eb477fa2ae15ec8b9854b0a8a0fd41fd91611eee113403083ee8d0342e416185e7007245dc11c85630a9a15241e384390b0a1dfc34091fb04ae44dc826812706120e0c1c5911f011a172c15587c70ef6200443283d70d0a17da3bfc439078e158c3de8787100e4852340c23f0ac615f42bd90b922ee0b0c18a825687bb1aec0bd834284a70f748b480a50136447c7f4825305820af48ba85812171094e1ee9169241e201c3c387bd10061dfc3c7809b1fd2486c2b1808904a602d21eed21b078e158c2a28089004a006490b88011006201c3bd877f0f0e205c42b88670f7a487c8b9857d0af215ec85c917522ee08e490585c90bee095c2048681088e150c1f783dd22c1487e00c801107f63ddc90ec1130101486e7338e6b007600fc01a8fe9209a3ddc901c0972405485e1e385630a8a02240128019242e45dc2bf857b0b0645d48b990b90b920fd4905916107de111c20488170ef61ed443291b9243316bc2f95217878e158c90ac49d07ad483e1e3856301363fa401d83d7241e45841fa91730af612748bb520f8a8a009400c920ea427205c908c88f1001483687c82d104fd094e04d8fe90076029488f823d0a8a009400c920d04a642e42be917307ea4584907c44d07dd48360778019002201d40408f76a4170afc161911f01323fa2904c1d7016d481e00c80110101481640b888f0f69480e00c8011012a042403f92018332063410d51ff8ae600fc25183d6a3fb126c08d814ca3f715d418f8256a3f31aec0bd84bea3ef05348fac7bb23e721bc3d051f1902e223c3c651ef8d921b543ae488b8f52214c44551ed8e0213aa0afc57d04b505660af801302b1021e04c80c2810b021c0078084a3d716e48f2c6cf0dc21d722fcc3d123c917d62fc85390be947a68f4819b02a947a6091821b031e05528f3c5c9085e17da8f2c5e3014a10828f1c099024b0b4415b4123824a048c10d51e18a6618ac22d51c5848e4712409c8471025477e447881690171dec405509b8b96172484d51dd911e1f1a430c171043520c63c188308efb1df443047db8f061f6a406c77d1019476e40d8883105d47662be91d28f931f243e551d7902e223c43251d58cb216f2448c24104b1207e093815c8f931e1c40f47c38f8622443e447c1911e1f028e9c24104bd4746094815ca39f213c3ccc8770f31183e0ba81790055182e30785470c1505de0bb8173005547360b6816b0055472e38081c509d54726035828097eb0ebc1e146a1824e0c1a34dc6a10a921a6a577cbf506c60d2c1af8aee97eb47245fa834d160147261a8836715c528e651c91c906d20d4451951c994722fd41a78a4494730d8c1a583611471471e8ab849122dd47160938671060d470e218843722a54706118816f036946fe0e081c5084546f68de916d0872454a8dec433085a456a8dbc1c3038246da8ddc49d092245c27c5c3f507f63e2a8dcc23904a546de093802b0aba0c22787d1b71e1e00bc0198fa49e1f46dc79180391e1d46de0188037007a3c428dac22f0781) (ReplayFast.packedGroup 6 0x223c42b4779911e1de2415c88f10551cf6450873c90bf227c39e485d91461cf242dc89b0e79174643185d08a87216c2a1485990b2150a42bc8570a851ece42f85428f6321742a141fd8f6607f23d6c7b103f91e263d681fc801b1e2400647858f0a00323c0c78100191de63bc800ca5db1134212438787620e1a1c4c3b10711129e29584a6895314ac254444b8a5a112a203c3cb080d102e1e5840a880b0f2c202447f879a11fa96cc24525b147b629791eca53f090c94f52a987a64aa292cc5a124b109661208258a36b1dc48da527d8b9e49f292ac3d124a9495e1e89256a4b719ec92d524b87a2492a8ffc3c723fd48362b8920ca4770ec491d415f8482057a926c3d124994bae026889085bf0eec16f425b8482096a22dc53308b50ace12282b2856f091415b42b5848a0ad2273c52f09cd10961e88424883f0f4420f441d87a21072350c2470d410d061dc8340868b0ee41a2434787720d1a243c3d3090d0e761db839c8503090c140427d848609f2141c24305050ae612282b88607091c1814307848e0c1a247c3d3091d12261e9848884f7090c13d43f1879e0fc2261c5310985130629884c0897f14c425f433f87720cfa1a1c3b906850c2e123830a860b091c1824309848e0c2215dc24505750fce1e783f287df0f3c1f743eb879e0faa1f6c3cf07d910861e8842088470f44211448d87a6123225dc531097512f629884bc89df14bc27744eb8a5e13aa274c52f09d113b629784eca37f0f448df52d1879e4b42836c37520d94ba62c09240a53b0f4c94e5289848a4a22973c58304b947e629891f8a42b091c90a43dd87720f72972c84d0f4f22243d3427f8b4209fa3d7c7af03f94b8e0ee821aa5c315ec2dd92df8aa21a623e2c8890f891f963f2883d90a620f23f1c8890fc54b76031821aa5b71a34883c8071101409e8139106a5b30b4c04e82b6a5af1e8c44052d58b3e165c37552d38bf617fc2b042dd8eba0b7410d52d180d616841f940e381ce038c015518b802e152c8e951038aa6007c927506d87721ac40b78342a05340a424d849720b540a683684a32315122e1e9848aa04f409c81484a32205409e24d8497204d4b3e251849b23194b362bc85bea59708d40d65295a52a431424a90168a6b149c29a52c98a62131a963c5970b7d4b1630e861b0ac14b0e1dc816f067d4b0642688879112221a95fd2bf2582280c1ab8a00a5830dbc1ae8ae2a57f0dc41ad836d14654af62cb85baa577017c95cc04500f94ade16882b4a56b16048e952b385b21924172510d8e821d24395448b8cf6122a883d02d221a126488352b19b2a3bac24c8ea0891704cc24552af8092021a956c1ff041206b23e6c7f10f994aae103821503594aa6094848ca54f005c00f807ca54b4a6c94f52a3803601f2950c53109954a7e02f8280a53b14bc2988486a537167c2cd875c85f708fc17d5299846206b294bc3d30252122a94ac49f0922406a913c775244d4a4e1e9848a8f17211c3c55291846a06d2947c0450342020a946c3cf0b2a0fba945c2430b2e09f2944c5e3014a0ae212fc2410b06097a943cba723210a9e11e808d054d467631486250ac1464611e808d055545fe8ce919107f245fa93cc2c124f146761fd83f723393fce7f9928708523fe2943c42f1fe5400e22784249fe7400c21a8ff2974f47743c64a2f947228bc9438ba106de2e9a943c35506ba2eda517ca39145e288c1ab8a24a50b1d2439f86f0a5070edc336867107394a0601d927aa4ff07fc10481aea4fb08f404982aaa4f715bc1eb5279887215bc2e583c7047a023401d82ab0f8e0f5a403c847100d49de0ff8209036949d608d803d063e126c8fd91f502951e8e42387a28caf195c324875c84b3012c12c52738dbe068c1c05271878e10dc0eb91ff0f0e49be40487a58fe21e92936c435086e3c82387c54f0aa21c3a935c5470a921c3a8e4c5a1239149a62bc859701990f0e3b183af045e0f0a933c5710b9608f4046920d055247743da5265819a1dcc3ae5263879e14cc29883f2a4c31b44371875ca4bf024c15447d9911e1f6292ed25d0bd617b462c525d96de17a45c7425d8482013412e41b78ac21a4c30241b3836608040db525b8266123a194c3b3065146d61d791b484ff090c03582d904fd496619691c8a4af026c20f5255838a070420f52538a62183c01581bf043549463f987d1913a1f42066c6ff0dfa1582064c0c900220332927c24304fd493604d8420a393090c8e4524b8136108a924c579248f175c30452458ff621464298850a48715f4920c04b23a548fe0248123005548ee37d81bd070d48ce1db870b244f186c3ae52238a5e0edc386875ca42b19ec0998306a41719ac2b086ad0d391dee2a1877b0bed1e1e18b84a302320532340c56b04a90496084808081f7158c07d91730afa42e48ab823900821e1c092923b04ad049607d91730afa42e42bc91750af6455c3c392150d023fa42a6854b0a8e399c73582bf24160494913911f21f20adc1c8828705a63ddc02181052446041c10d91cd00f91e1e3de8787100e03ec8b991570af245d421a9232a47b0424062523381f645cc8ab857d0af615e48ba86811fd20f1c85c804122ee158c8ff904d0092079c919815ca47703ec8b991570afa15ec2bc91750d023fa485c9177063e0c5482691372473049c91bc04903ce)) (q (ReplayFast.packedGroup 6 0xd6c56854079bfe0ee402691d30afa37d4a0189d706f21b046ee54038e8e0ee43aa86eb0dd2068c1bb54018e8e0ee43aa93fb1bb250146cb94011bfe0c5c1888d571bba09741bb83790afa500aa02d3fb1bb20ee418683151bba37fc1bc86df1bdd500e0d186e8a8034fec6ec8213040a0ee497385831aae474c18780471bba0ddc1bc93ff8dbe06ba9fec04704bd4fee1db83b9060a0c0c9d485490ce2004c6ab91d31bfe0c7c6cb53f987720eec9fbc05f04f54fd63b793f384564cfa9f8d35323714dbe33c936ea6e303649b853ef8872416a41dc171035d209e069883b106e209c424844b0e5e4f8a9f6c22927d706143d3884d0a694fa60e7870d09d54c8e99183c0a7cf1ae41a353e58ee24f8a9c2c22d27094f8e1168534a7c31aa40b4832aa7bf059435284a6a7bb110c30553db8fd6217a92ec50f163948fe04c8245247d326664c925d1715326692e8c990bde31529ecc5ab16454f5e2d692fca7ab05ec26153d38d4a1b12096c131025a086a8d2d1a5201210b48c953d18a1614342828aaca6af1da41149356a79f0edc0e1821aa79b071420984eca7970e249e4d3c517e94c6e117829d0df606f498d93c787124f163f587f4a78702649e0c5d9056d494692882cca77f08bc98d45c38ce21a722e0c5c10a8a170a9dec22d269f4d3c07b53bb8086030a9d9d3b303920c0a9dcc07303114ece90a93b306094ede2a49240a76b178415c53b38cf213aa9d8c173067d4ebe413884ea75b001c05b53ab85e248ea9d4c12706054e9e0bd84c0a74b05c426053a387a60f4427453a1882a0734276535d80360552412d35d10494be697c80f68f5b1e9c3d6539f8092030a9cec79310114e6e022927b00554e660d184caa72f1e9c3fb83c0a72b16741f84be58e022f929c9c16f03614e460d08158a71f151c2ab869ca71b160c12d5339856e0acc2f19338a717224412d80110a8e0ada9c4c83910994e1e2bd869c8f571eac3fd538581a603d29c1c837109214d29c0c6750d794dfe2be85bea6fb06fc0e0802aa6f719bc94b52f18b5e01d497852e58a6a4b940c553798bee4dde3c9886ca6eb208c22453738d661d729b8c61908914dbe33a875ca6db1864166536b8efa1eda9b4d1bf08b54d9e2f082baa6cb1d4416f46f983721be41c453638bb20ad2430c53110c14d860a9815100554d7e14e8388a6bb20e4254535b80e603da982d3050c754d66116807326af14d49728188a67b1dbc99e53558f4e1e5a9a9c7bf10114d4603980f9269f473c29a534d842206b29a5c17706894d2606c844aa68f1c34277534587b61aa40b484a8a68705bc1a153418092031299fcbf5264603d299ecbb726774c2c31d5339839e13b299bc1bd0df60e227eccfd9058644c299ac203042206ba999c16f06894cc62cb932f80be493a996c1eb07114cae2cb924ea65306ac0425327a6462fd2992c58104b54c5e0e284eca60316841f84be5881e13b25f0c571058648345ebd22b0bed2f3698b84489787103c31fc1cf0e1a13b231cc63f0e5e18e25dbc22115bf1dbc5fa49d795be2edc5eb8bc317c21dc41178bf50ff61e6c5f289d7260201d407b80d308ba2f32980c2ed17cb2f5c5e18be108c62edc1178adf0ee22fd43fc887517ca117c98053238f361fea5ebcbe10a0a2f5a990c22f263f1dc45fa931d8ff6214429a531b8ee22fd298cc04723a54c5e1fe8444a62b06cc0b78378a6271e6407b53118af616fa987c8750c794c3638084eca6171ff443d53098ef22002983c04723b14c1697d85348f531ea43fd5303a4f60202980cbcd25ff16bc97ec6130c794bee42888788f3b1e7407b52f990461e5297bc11301094bd630c82cea5e7165c94f52f181ee1e7431e52ef9062201295ec6130c694ade10881b4a54b02fc0f447cd8f9a1eca940c04d23b149ee02d805d04351ec63c287b0a4eb15e42dd527183ee03da934c1fd10b9499e07a863b0f3b1e7443d525f803201f2917c8630a85489e2bc92bca44b034c07b51fb808e22428f1c1330cf60c228dbc00f0036057216ec3bb05b9400e024922491470f4480141b78afe06da450c2432549227e2b6922e84a715b4129489d848e46da44dc4392501225637f92269127090c95b488f848649a2444c23924e9220e1e3927a90ff0b0c9334877807e49c2429c5cf24bd211e01e91fa8d0308e43404105808604123c3c03f0f0d20a602181248fff09148f142f9847e0be2127c239049d0b361da82cc855708f415542a9847a0aa2206c3cb08190cae1d9832a84eb08ec13a4271847609c2139c23b04e50b3e1da82ce88130f2c204425584720952128c23904a1095e11c825685fb08fc17e43c1875e0f021dfc3af077d0ef61d783bc87af0f1c1eb447d879a11f21f1c3c907c511e61e6847889030f34240447b879a11ea224c52d08911ff63ff87fc8f3b1ffc3ce41fd90a607f23d5c8530f551fc642988288f37214c3cd47a990a61ea2006c7f100191efe3f887be8f271fc43c947df8fe21f7a3c2c8470f09211642388448f23211c3c84833908e20ca43ac87710e9209e43b88269073222441c486f912a224a3f5c8950fd51f3e44a87ce90b7227442d4789913a1e2241bc89d106d208e44e88228fd322743f447e1913a1f82431c86f10fd210e43788428fcf21bc3f348419106210240dc88310351e3e441878e90af) (q (ReplayFast.packedGroup 6 0xbbca294ed3820e334203cc053030201e2753c31f28a539fe1dd864f05d139861db83b927510a9613582a510ad389e2a485570c1910061db83b92752100270ac06128c53296360868c880339fca0e83b7077210046bf8cff194a125c6c986710616004c00d83fb024a32aa652cca51a5b0fec6554ca5876e0ee40218ca51b2619c4185801b02493296a0e8d7f076e0ee432f8d2728ea0c0c00d80431b0604246524d278086010419282890d021eec431868d07ea1b046b98d831ad204240308ca5835601fa200ce7f00820f1c192858b051250741db83b91dce1a043da87bd0f761e8c40388631c2a128c8ff83fb07ea10046528ce11d4e3b64021810900c201fc0bf81ab0296398408b86c1061619743464ca59056046c32f91fd0a0211fa200c82b064a08ec6998ca51a4e046c32f806110ae11f423f84a508020fb42268d2c9c2b010419282890d021ef43d1941d076e0ee470a8d331a96046c24c867107f6052c1858ca502fe004c00d942a9c2b010419282890d021ef440387a31da65054a0e83b707723854713811b093219c40a683d707f60c2c0e98427197a004c010923c9da7010419282890d025074769946f0026006c09283fb19c13b4e3de88070f460c942c583b70772046c24c814d07ae074c2138ed30616004c010810f0189520e0848cf89da719743388ed29dcf39fc02083250b160a24a0e83b707720eec18f8303060a045c010865d0aae19c415d8d4b1c4e3b9c24c8ed323720afca1a8f089da70f1c192823b0f6a1ef44158857100e11fc2e585cf07ae134c7848ed3084e50ea73fc2ef076e0ee473f93a928a60c7c6b64e7fa83a3a141e68d21064a162c14482ef04760edc1dc83bb06064ea41829453022e00846b6865d0aae00f424d82bb0d02382c3da882b10ae11fc2e585cf09a63a5c73f9481888250eaa3fd4351d2d51ee16191b8a89f172c129543d89aa102a945d22b0be53ac628191e699af348415e8e0a864b0c9466b944f1d620c94a1e947a99af335c758c32527f24a2c6768eb11d2151f602f9460a8f70fe473c54798f961e446ff4cd799ae0c92758d28b064a50f41fd83f71d6151de3379292a8eb0c6c18f8d688197079c06554738db616e2a38c11b28df0edc1dc941d061619c4773544d811a023c705944d1cfd51b62e787cd24f951ae00791d2a8d351a42b585691b5151a674885771b85519e1dd82e2a8cb153c30246978afe1a5c2ab8604a8c70424a30c045034201fa445c88b0309517e2eb924ca817502c567545d8dd61b044eb545b8aae1a62a2cc00f0036056aa2bc7290d3d51561db93fea6d74dac2d94cd787f6335aa29c3b707723a74a028e2ca8a3023405a544fa7f2334266bd43d07ea4fe466b544d876e0eec42ec5e3014a0aea41ec83d10b9512e2e58856a5174a2c19254498b9e1022a23c7790f6a0952a22c54f0841510e29680d903f9378608c83131bc15106223943f81de18bc234483390661ef23c2c7850f7950f61dc83bb0b4201ac141528b87720eec945543b8bae492aa1cc07f286f006406254358776194ca19c10f05d150c62bd91d4a85f023c3de8791016d50b622685f8a857044c03f54298956509e03083f0a84b024c2e7840aa847193c30546898f76218c34454218cde1a5aa0fc57b0db61a5c2a885bea83b0edc1dc941b826619ec18554198c9e0b92a0bcdfb016950561db83bb1bdd504e1dd810f05c54d8e1db83bb26c5503e1ab835525af052c96b868ca80f079c1d054058ce20c126ffc08d016d37ee3c787b89beb0ee40d186df06f51f763ee82549bdf02641594de1829647d43404ddd8d7e0dea6ecc03d1bab052c8fa82549b2f12ac94b4d578956342e2ca83f0996f04a40ad4b9384ae1f76346856390c61eea192c5631b2e50141dc83bb064a2e4c1db8b9f0ac6365c59b829d1baa0ad415985d9013237ec1618d0a8ac74e34a018dd91bc2158c19283b91bfe37bc6ab8cb7007e128c6fa8ba10cc20bec3ee87d90f4621f40a5868d02fe0dbc1bb8ddca8070edc1dc830506064fee2a4801323a537d69fd83171bb137be6ff83b707724ea402694071bb2474c188857d1bba500c1bc45638ac637fc2b98de08ac7158c6f78d968ac7158c12d4defa81e37d42b185711bf637bc36d869d0aa24b32a07c5691bc15026330868ca803044c17153ff8e520e8a65bc3b70772045c08c83031bb11f9632c82e4864b37bc1dc832506ee0d249ff8d972812500437381ab098a37d465b829507f22b64354816927c21f9425443259bc250046ee8325281a12746ff540d95ae0d4c5d743259bba4ffc6cb832505260a446fa8cb70776044c193c65905d50c966ee83b9076e50349d48dd9064e0c94a00940b281e37baa08c66f2551503ea008ad128121b6c0d084c51bea32dc56c8adb045e1dc41fc938309515036a008ddd28164ffc6cb9409042608146ab81b10db637d41498ad7093e3782a05d40b06a60d64512540b93fe0d5456853ffa81250041098205281a4b9c2c18d5723a6011c65b93ff281637729ffc213040a0ee49ff8376a81b3784a0494010e8e0ee43aa9407281a0ddca078df50dd206ac1fd8cb6a81f0ee41bb8213040a1b9c2be9319035d5036a0094071aae50241098747040a1d546ee86eb0afa474c0238cb7281706b40c089ff06a62892a04d4010772275c1bc8ddd06ae) (ReplayFast.packedGroup 6 0x3a2c03c8e2d064a0c8c729827109423a72138c3b91a9509ae03c8e2d0626348413580791c5a0c4c1dd8b9484d7505470583b71b3a2ea2132c09100f2099467f849f00f2345c1388d1102320c4c2bb8041078e0c941db83b907762e8c5d48b9505ee098c12a87b50f7e09aa138c1190626127c19283b707720eec5d18ba905462e52132c26504e2127c6b1427184ca0a7c138849f093a12446c38d931afe360c17cc57b0cde1b6c34e4271893e0c942c582890aee01041dc83bb093a12446c98d7f1b062ccc6b48323061a09543da87c10fb209c413a83fb0012014402c8cab05f235cc083829d09560fb4174845d07aa2d32599c3b90dbe0dec0d58d2c908f041c03f47b1876e0e82152c10f01910a7ea0a849f1ab90996a0a857700820c941328e051aba0c4c08c829f0512378412a817f0f7a1e8c403814d07ae0fec0e98427173a32f214fd4150f623872132c265054a0a7c72287b187760a8632c9432853f358c726831f0e8e1d542d283fb07ea330c71f8e3300860424030807f035651747154265854a15dc020832519e62fa408c82650512378412a817f0f7a1eec3d1880710c605341eb83fb03a6109c14f86611a4d0a7e67c948319c109961528be919e6099478182a519e62ccc1dd82bf28323c22132c1190aee01041e3832504760edc1dd86611af2211c12a8b9704ca099c1318b99053e0a843d84d798cc21ef43dd87a3100e218c3c383d71a4f145c3474be999e6364c3308d271b0e2e5c6da8d7916660afc6c684410c9e4922599cb97064a0edc1dd8b5716660bd4151c2a317d1349e2bb83fb1a4e32aa6dac57700820c942e78db508520f5a6dac57700820f1c11d88011012215c3df826704a933ce18a83131b250a962bb8041076e0a946798d6308520f5c40487bf1b9e0afc1d187291b19367614e8b3e99e7024c19283bb19e636741898119172e2e545f4c57700820f1c11d826304d2511a5cbc3b707720eec5f48b97053a2d3a6cec3b727fe392a679c57700820afc21583d710121efc12b83131b690a96152857700820f1c71c8d790626515476682bf1b710a966e48d9d1b1a392c2bb8041064a0eec1898cf3078e0a926cec7291b3937262bb8041057e37246b18dcf0f7a201c21a83d69b5f04846d74dcf8aee010419283b904ae46e418682891ad20de436e8d869b930afc2bb8041078e36d41898db984ae0a9615287b49b6b15dc0208325077210d41eb88090f7e095c8dc8319051238ac1bc86dd1c8936be334847e9b4315fc34f42a5864a08ec1db83b907762e8c5d48b9505ee0a923d9c42b0b9217da135c32504760edc1dd826b04d21ecc3bc85c501120aea1b9c32306e536762bf84411aa3175c3064cf384aa095c1448cf305c5352e36f83789a0b1b7c34d4b2f8ffa22323efc2fd0fbe1eca55dcb2f04c62aea048c0791b4236a47698da5012236e409086691a0a37d41db875b282a0e8c1d08d9d03ce472c6a88daf1b921ca46a5943b1b9e36d418b84d517a136be3a787470bce4afc39540919a0a47446828df5023236bc44092bf1b9e198418b8090a57f00fc08c8df5076e0ee41d183a1257e074c40487a5028e05fc1bb4daf807e0edc3d188071b5e373c1d192bf8e5237248fec435110536be1db878703a60e82048c573007e0edc3478711074e074c0a691f3113e20146e483d7084e10a43058db50c9a026c2eb8dc308420fd42268dae80af08ec0488057001937d68fe8499092e35446de8df51b9d3b4e6828ed3092247f66dc849f23a3354402481e723a13b4e769856f0ae63724a2a8dce9da734147698d5123b70edca034ed39b42341408c803f061e043c769814b23e620141eb9435086a3722769c17f030202146584b9d8212338203cc07928062e746824d4b884e11046da80930b9e135423f91db081530362268468973b50741db83b907760c0c9d483050042155c33882bb1b3a0e8c6dc8da91aa212643a783b70eb61d1c1dd83a123961caca408db509aa30345ce829d16f935163e0827280f30bbc03c85770aea514a03cc07928cd34fe2e585f29a6700640634ce78aa215242df4ce1808650e23c5c01300420312200c3d7243617ca03cce6100f2043c67f4079864a351414280ef1da60104200941d063209543de87bb0f461e2c43180791a6634fc6738499020e3382673cd4b064a01040778285063209543de878b00f21e8c673814a9a97045ca384ce7820e05fc1dc8ced19f247f46734d3fa83a128c0838ce10236197c0a5868d07720d741b78bee9a670c940208285063209543de87bb10c61e8ca0e83b91a7e34cc08d8499029605fc69c94851a96197c95f868ca90b05fc1dc91fd8db628ba6a2ced300823984200941d1a8a043c6998cff23fa51d46a551fd863e47f412a4ee7877206ac373837e9a8b0c941438d4519fe041c6554d45864a0104a0e823b1dce34fc6998d4528ea352c18f91fd108d51d61db83b9280935161db83b907760b943278d45057e3444a37c2b300420c0a773c325050e51bc18f8ee6a8df041c1dc8ccb19f233b436e83789dcf0c941438041283a33cc12b810723fa3382679d415064a0a1c1dd810705ca33b465e864f057e33ca769ce61283a0bbc1928d211d0a35b401e8ea728ce3b9c8fe8255050e3b4a8fec65f0936046c3da87bd0f7620ac3d1886308fe47f4281868e9dcf)))) (q (q (ReplayFast.packedGroup 6 0xfb40308cdf87f6337a72fc57f09ea1ca47258db717b21a7c34d86711c760c3472f86df1d8d38867738ec11d06124421b80a90bce38842228b6a9d2b14bc74a428385a20a0a765cee70152081c107852f1afa07a46c084d51d963ad45524ecb9afa3b9c6c084d501521d342978ecb1afe31dc2878c7d0e521112765cee71b023ad62488d709d2b14245c44e7189aa36ba724c1270611388616192e71b6d37e63948dc78ca6181a17bc57705ed362e6ff939d1105350e297853327b5051e778814702fe035a3c0c8310f0133c6298852f09124a7400d855124c5294e96086c684a70b046ff414784a63b2c52985c91d2a10ac6788ee109aa124400181471e0e197c23f800b000a102c9098882828f051c6a18dc6800710ac2e4882f1062206c402840b0006220a0a3c14725ce362a6a1c1471b163a546788ee10922094c76584d514a610ac2e48041110620048ef882b081636bc0498e491c4219c40938cec828f3a546788ee10922094c76584d514a610ac2e4803f0236220c400880923be20ac3d2840b1b5e051c0498e4903a650cc7104cf194a6094c7658e95085614c429783d324b639247698d8b007e127c08c888310121e940a3814b03ae0c5c1898d431e0e49046e34c3f80c2498a5ffc71918f92a8e29885331c65294e5ff8d431e0214c42978aa31dc23b4c244929d1dce362c00d85511e0e498c75a84430942094c7658a530a663a5421483db187d2a8e1298ecb09aa2a8c5ff8d431e02094c765852f0886311c2148e9497ff094c765943d042a14c43a9852f0a66520c74a8ee71dc21354a4384911b163bc40d181a11ce233c41fb8eb525a237e41a291c517fe0c8c72454878152081c107852f026e075c0f484d5092a2a92a42c42d07ad520ea41803b1d29520e7839483287a1d1429887531de2068c37584c6a907362c74a84a103ae094c765843110ee47fc724880928721e94770811b028d51a61eb935305ed513e160944ea83314c42978533083e10740108557091d094e298852f04a63b842999419084a00842444b9997322022a0cc2531dc2155c94e42538a5e14cc1298d4327b710fc92b4aad8a5e2ab463e84f71905094ea408e2127b6362ca238f0104a60b04a0c92e71e0e1c642498b84a8334f6c6c5944704a61d343a2941884a7371ca238f01087600e4a1e93db1b16511c78082c30ae25204710808d0b9651a40e980b70f261e4443687bd0bee094c8dc87111e0e1a6ca4186df1de1520e3a287531ce21bc414881a119e151a6a4094691c415206297853328e302942f18424a8d3511c7808e95079a12442e582c30ae2226c93c88030706219c2fb87110749519e093945d8ce20c229edd3db1e02511e21e8e44a7b7075c74a803702360f3424c93db1135510600c80c2a87b3bc406bc5310991035606a80d70ef150ee103820f1c964ba40f452418b06490252ac52f14a950e6298852f1d9950d6298852f0a660fac1f6854f00321092a19c38b07414fc602093f107ad5066973872aa80710dc1eb53d5824e056a99fc22d01a64cfa52aca5514ae13dc4fb536d8ce21a7a622c0d926d9294e5298c451b16127c74a4c459da63b84551c4911d29294e2988a530a5e14c46388c730e9a1d14103820f09e6322c27b8c4518ea2a8c9ea8ecb09aa3b8494e8ed30cde07a49ffc4430e554f56298852f18e231cc27b8aa3191631d42798c450e9a1d14103820f087e10f46a181e91e021cac0a9825f27aa2dea645c5310a5e13d42838c7098eb14c42978c7509e2322a9edd26f028d494606c861924a14f561618dc6a60314cc23252fb9eca0f02977d2fb0c794afe37d93db2755474608782eca3231dbc1df4f65a61e1fe279cc0ef08d933ae7788ceb07f63a3a654cca91a853c9602f80829e13017c022819f28553c0e094848e9da714c42978ed29dcf19bc94e4ed382521222766c3d324b539fe02392b49a570c7c12a4d0f9a564b446874e4b8b020972722c52f0a6638e62eb841c995314c429983fb07ea32a46958e3380c20fb2715c4f5154938762e484018ade1002702c06b260137d63bb86f08de71dd43794de1825a4a4a6e7c05904e516fe37385be9b93023c218943c9b730af47b24db59b6a0c5418b8f229b6b3c9418f8f388ccb199433483869b3b0e2c9444d7f88e235fa6c6c38b0571361e38084e69aff139c26a8431188d35e626a8c469ae717643064d698bb218226b1c6530c1135762eb84209a970adc2a7924e9a5b178c2114cf38b9210cc5d48cf31a2d349e2238ba89a2f023c21980b49a23134467c87770eb933fe0d48197043533e626886af099133cea2085f299db0e2c1844ba9811e17245d44cc38b960b048c84cbd87f2433a655c32d05012fa60bf84c8975310cc2044b9d87f2450a5ccc7a502952e5e35f84cc972b1aec9ea4b4d8a8e151422683ef1667006421042f78082095a14fc03900663c62135c32507720a24143837706f2067c36e8cec84cb4bbc1eb4091812201e41db82651c5a34846b6803d06260464745826b04e20a7c74e82f70f6a09542b894691d2e1b6c394864f1cfe0e9c05f869685ef0c941dd87c10fb20bec29f865d0cd209d4742805100a601646688e790086041c25582e925260fb422e82a38042031a14fc5750cc2095417d87d90f6909c6192828505120a1c7298e911dce3342135c09104d6) (ReplayFast.packedGroup 6 0x219ca28943f0be5327621c80390ad608e473e87811d120f2466787b528f61dfc14982891939333e2e591dd10ae330c334865f070638c4a338ea08ccb0234432886b23ba1e441548dff0596074c92781551976067c6ef40d1884e33042e5800d290232bc6638039028e15ac0688dff0f261e4443687bd0cca17ca068c00d195e330421385cb2902331c01c81470ad614cc06885f30c5e333c3de87911e725142667c0390ad619962d7947a81a3172c04680390ad608e4432886b10da47743c887bf19860aa4a28947b0efe06e4068821f05260a2464e80f7078e1e541fa85a90fd23b4ca1a8eab0cca215a660c00d290232bc6b09481028e389466380390ad6383c66087bd100e500c2488ed31c2d330601c856b28f60a4c70480390ad651ec3bf828919823c246eb4cc785860af47124cafa88e0032651c3d7273a02da64fc0452546056a64eccd51cae3c246f24c8787f6051a3bfc56b0efd31ee2b591b898e3011490e4b97808a50aa563c19f00f92aae9738ea092d7176415c47898b1616246cd92d11b651c5e0d584ce801b051c00684779ae211d623a8d7715460fec657447587ea35c208fc5310a66162c2c48d5b25a235da017c1a32541003600680a9028e1d343a284751da600bc1e38569007610dc08f84771d823b5c248865f07ae200438b8857047236dc725872b088a3b4438c896a8e2f14c4299858b0b1237a49688ea488ef051c2b4871707f611da38bc437007612446e4921307ad11de7698ce507c3068497b411f801a11d401781471da6047c1fd8ce515460fd4755411f801a11d40178147023e337c006811f08ea00bc0a38aa307ea3a9213ac47707c21de208fc00d08ea00bc21b803b028e15a424883d7100220ac3e085410a7a1d1429887530b92173c26a8e7108fe002408b811f1e1a38a47278e4b1ba60fec67e81a1099e1bac7848e03051209d41c583210605047e2a0800d08ea00bc24884370076051c2b483d7100220ac26a847f022e477c04784071ce2173c402884310c620243c985c5023e1e24555868d06362b1c1fd8cc719821c5c1c5801105712b1e563814695571b045558ac7834625f61fd8cce8f13023c298806f008a06845cb87178d0e1c5c0aa81d30166146c0b3c0d32779047e2a0800d08ea00bc24884370076051c2b483d7100220ac26a847f023e11e40b3811723be023c20385c9100a210c43188090f2614944be804503422b1c343871702aa074c059851b01a608b429a88490f1232747258ca2958f0684555c531172d25f60068475005e051c2e483fb19ee392c65a402f828e14c47418ea1005e1afc36093991cad1e0629885330b16162430bcde525a239f2017cea11da63a2424984d50cbe051c2b38431011e0f2c3a287530c2e1bac0178e7d07f2162466a8f091bca08ec02c897d1c6239c43c088310072150c6d685c91cfe3a6a4becf091bca08ec02281a3011e049c0aa81d3155615244be8303158e4c6401c8dac92fb0f2c1c1838b04ba25f2563c321010a4c640778dad01660a243c687c104e92aae0938de504760f2c1848383071622444bece0f1b5a0af4a36402f9da63a2426a808f0a6214bc29992d107d60fb46f285450aa2014400d806104763354017828f0f0238c4184825d07162b1c6d682bd1c1d1e061e58e7102421e0223ac4751d1d185e2978c7a88eb1d4c00687450dd2051c2b4803b0c2e500c40487bf1dfa11d43608e6b12fa33ac022819f155637041448681062a4f547214aab808a22424bec14707ea25e629885331be64b447574617893a3bf226bc5310a66380c9688ebc88eb3bf401d85690a5e1274a01880510c611d463d8c8109ea13dc3438c8715561974330865f073e392471e4475893a15a4298852f07a6496c094848f0cba1524346825d1b820c547214449822611b2006c1471d9611243a6800d08ea135c30b45cd8a5e13f42e646179dce3b7444c83fb19c917362848c5089af12446bf447588623b9c3a6852f1d1213546bf8c510a0e314c3948e9b16da4b9c1618dac801b11240548445001a173423a84911d1e135c44c8e9519aa00bc30b48998a62068426446178922135c218808f0c2e02da26bc57f25ce36b415e84d71c1d185e2bf878d23be37242e28df88ba306ac95044759dce14c423a45cd9dce14c426a84759d123b741fd84c903423392006c0a9088a1124218808f1dce003426a8e890ad200eca0188090f26173405b81d30a0611d22e6c57f25ce36ec15e8e1709af1ca4329811d8bb2181a006c0a9088a15fc2248431011e3b9c0068e890ad200eca018801100a477c421840b0b8a135c29087111b8d0036054844508920474297853118e225e42998c5f0afe023c1e58e4b0e5236b434f80390aa219c47188e71024220d4006805107c2498c73e411d8a6614bc62f8c77015211142bf85e7089210c4047867f0a4a15a401d94031002202440291df10561e4c4218dc91ce215042e6847f023a047c26b852101661c443b180d3045a1c6c34f88990ce2327c0fe44d78a5e31dc054844503a6143c23ac729155911267738ec11d0615a401d8491280620044158e211da215fc2248daf1c7619c4a2b44499dce3b042488ed1007615a4a018801079a14c429984d71cbe31cc630897d08ea11dc06a8ec71d4a16241f088570ef2185c04684490fe21742763c5310a66)) (q (ReplayFast.packedGroup 6 0xe2c182832d1cae1f7e18c8ab68ccb046c11c82c3057e3494707809905a21ffc15985c507060e2c718866906261f7a2e8c5a50cca22642e84db383ce4aba30bc7810c2e034265dd38d0f0236cc6d68e57052a1b7c65d8cd49b670a4c6d64d0f8cd2337a66dc57f0bb211d265dc1ab070130fe18c8254908f010c02f8846824b010c02f812492f303441fa8de4902750345d147dd87160ea23edc17f00fd0df618f8ea106260c647478de51cae38c419686df03560df2360c0d10d821f6c3ee8319093e395c2e887171d1d1f7606887dd07ea17423eec0d107ea1f6c360803d0ad63a3c38b8e57052609543ee86bf25911f763db877d0ad6035c29985b30c5e112238bc5310dbe1c5a3edc6c10ad608e406883c901ae14c429785330f023794750831f09363a241e9925b09124a7471881170042006c2a8865d0aae109474183f919aa4a7c190924f05f61f6c2a182d10b9e383a3c0c3f501a11b0636087810fba36b42518dd28fbb04dc298852f1026128c3ee92b0902714c42978e890fbb12249fd929c8f031b040688ee707ea3a22360c0d10932126c6d68ea10c2f4ff42e8c3f919a9135e40987bc81a3135c06883fb1975135e29885330c2d047e196837881a3044c551811f1b66379c02f80d10aa2153c298852f0a66169423684670c5e109c32980811d720044009802d00860114212848f1a1e199473e8ea51bda0b0c24c8e1c88eb1ca4303419f83ce4e7a08fc0d10a8a4c62068c5a5187e379c02f819f023e50e42e88ded1bbe03446d98477008e4ff426b831d0d8239f432f811b0ad200fc24c868d1102020c3d1922c81a3067c08f8c3f1bce16940688ddb1be5034661f8e7d033e047c2e88ddf052615aca1c8ded0b4a010412a87bd100e11d468780d10932500a23ac0410ad614cc23a84270212119a23ac19f023e50e46f68c3f1bce017c1eb8109093211d4a3089788b53010c04c923c833f30fc6f3805f042a1d4c177819f06860a020cfcc3f1bce4a7c997819f1b66379c023805f010606ac4bc419f833e15ac18982cb1bce017c1688e110b5220a468745a9807a0af404682570f6a47743ec82a90a821f720cfcde70b4a00343328d5b1a1d035e2d285870b16162466d8cbb187e035c00686651a1e16a408f87811bbe067c3c4c1e702b116a62c3858b0b12336c65d8c3f01ae17442d48dde8ba330fc70140d78b16162466d8cbb01ae161c6f38ddb0f124c649fe854909ae0c7418b8ddf0ba2047a6edc3130632047c6fc8dde8f03035c2d2830d061e38222e8cde7065a0c1c00d8caa823f14c4299811e8b53035c2c4858b0b4a003423b86651a1e1e2418692391c6d035e06b87808b4f0a5412a40d78b12162c2d480d7094612646ed84d681af16242c5897901ae169c26b86df0ba11f76190832d1c6e046417d45d18b12162c4bc80d707f6174465d45a78b5200fc2c4858b12f2035c2c385310a66169c3c483fb07d632ec6f381ab008e3c922d4c5890b1625e406b85a508ee19943c48ed3005e01046f684d7092e169e29b853f0b4e16a43ee4e0988ee1e22701cde71bf3017c6554ddb9dce37b206bc5890b16035c4bc411f9c6e4b446ed40d7823e37e409b92ab01ad37b629885331bda4b447554df98b1616246fc85a51be5047e06b8df9287216245518eab1132047c7048e030236162c6ef853702fe052c8f987a30f76220470b84d70b5209549fe87889c2f14dc29f8ca49c1312643c04e03807e1e026fccdf901ae08543a983430b12162c2c392ab15464a7c6f34df98b16162406b81a11976336e1fd8780997714c42998cdb25a232ea6f9c665024e003491b8d0e9bbf14c42998e5b25a2377a687c5310a66343a6f4c289052a32ea6ebc1270092056a6c6c0991b191e2629885330f11371e32982e69b3715fca2b402f8dbe00ba654c00d1952340c6924ca9801a340c6544d79892210a46bc4d7f995234926adc19f020e4aea681c4431a0534c619683049a0714cc3298d029a2b14bc299809b0849340e087846a99fb0fd47474cf79a2a52046984cdf847a1594a254477a5d611da657c307073932761b0939703091dee76884d51dc911de00682591a0500360069447028e11dc64e80d1001a52040a3877b1b3e36b421d85cb058202342b283c70076333c6e98ed31b76124444d927910022024401838310561e4c4339467016e17dc6d185031b5d2aae281850f18ed1dee64e800d028e1594a408caf0ef6383c1e38ed31c2e124444d880510c62aac32f878e955752049738e288f1f1c64343477b828e3b4c66f8aab028e3b4c66f878f0aca1dec32e92e71dd6124433492791c9e0e0c724478f828e162c2c492e709ad1dee21c803b078e172c160823d10b2215c3bd878f100237fc28a889a99bf333c2e582c1047a1594744878119ed32be0a38565290232bc76992e719be383c74487811d4208f416085cb19ef0f3421d87190cbe1dea66fc6bf0a620fd41fd9435099e068466d4ccf878e1274a27921b113532be0a38e8f07ea50d47574c9d828e327400640d1801a051c65780d1193b32746c84cc18042055264ed4351d720fe467b88991ded0346068866588ee051a068ccc10b960034a408caf198e00e40a3856b0a5e14cc0689419083e107400880190042153c9318c9d199e51ec3bf82930512199490c4ccf8b9614cc3de87b90f22) (q (ReplayFast.packedGroup 6 0x155c31654c182c61a9c44554bf86c2275a483c3d3079e2e5448354bd868e08241ce54bb8ba6181aa5cc243048e0d02a5bc5d30c1125e63138978a96705eca598b94a0c71a4c3954f2fa0b6418c1fb8f2e87671dbc1d954b5a2ea455c21c8fe8a96719ec1a34179897e12ec0bc83eea9630f4c1e784baa95f091c1e9867b0ac12436485890d0ac14fae1ab91caa7a705bc1ba9290a1530c5c854432d82ca0cb49e9849b27d5434686883f7219152b62b891b894eb16ac2d88aca93df29d450b8a1d028627baa55c60f09814fbe337869c9f5f41d49f78faea95307140f454a781da086a5bac5050a0e2dd2a52c43b1fe9526e260949b0975528e04e82b6a9434a4c277482581b205a4412549f8d0a41f23d7c7eb0f5d496e1b7925a904b0f6c3548824a93b379488253f9a7f20dbc1b18a16a7f328641b48b3a9117222c36252bf87160ad2855c7690a6937b60bd834694f7379c6f683f91b69129e0b484a694eb42ac53d8a74a15704ec09e8b3e87670ecc95f5019845208944e04de79bce406485590e89b6b36d49fc50ab862e0c7c8554825904a112a67ec23319f918d61148634a93705d42465499a0b6418c1fa90729be700840e08df2a92f1ea465d54958d4a12a2a49c76d0a6948be27c8c34a033379c80f4ded9bda40628bfd22f0d1d3e0e8bf8f82a1830fec1fc90c0a92301041eb548f824605f231ac76d0c6a14d2a46cb850a162daa3d6c7ad0309522e097821aa91346f47f68fe108563f92a43c58f07c552162158882a907073c0e3848ca8f705ec1a2546d808209526a2cd450f6946867d0919707ee4682a34c0411f0903c61168535239e03c26e7c58f1b9d1f863f0832aa34f469c805842d232d2f3642887f10a6a07bc5e65457825e4d42a27c12d0919512e01c94511bf646e298ec6e72639481637385c09b6b09246da8f3306263db20c5d2050815061e0c581ed030d511e18f84a30fb5510e5218369187951060338280a87f42c479d83fb217543568bc8f7b07f6456a853c3172021406686a9019062e429a95dc097257550f60e081cb075143668658fc7085a4362a1ac76914a550660e7839ca187430c86c842921955036035924ea563019c95854038d2a0eaa9fdc5eb0bda2c3a9fccdb51e912cbe1e08b2f0d8d4f6e615929d18fd3e2e5da929d17bd3e0e7cd8f8b1f053e467c88fa307ea3e229d3c1cf273b07141d4538380d212cc1f85351871a0c2270ec2290d4e058c3b48535109a1e9c3f188871c3a061418b86c4a4d3417424e907a8ebf1d7c353816324d14c7636f8584a5cb1da496ec2290a694b460079440968f2d1c5a9834b16cd4b061b08abca103403c18b9080a577077c061522d809248b23e1d21b110509ce3e18272a5630ccc140525f8022497a018c0311e792236442888d0fc21ff419581ed07814abe1c882b8a4b7089c92d4b4786a20d8c5a545e9968e17a459e52a187b612a294ec22f24b5498e0918154a3030fe41fd9180a4b71dc491ed31d236948b60f38155243300840614a5394a614d253dc14114f547de36f84d0a3971a9c36350c3886a10bc861510980c24a327e0d2c10a693ce644388728c6b213c43a86349e1b3c3486184331f793c3621c842b1f813c2604c80c69e0f04ac1834f018086031a778cacb161617bc5944ee580c20fba770c66102320bf2765c11905f53b1e00c82b69bc33b9c6f04ec184524b9275ec22526a1228e2ed88a2994b159c652478f8ada1e3a450d3f9114137560978dd48fb715dc3ed45a78ad6169a75cc03928f530fe01e8c3e88eb15fc23a4eaf80765212379c3b70de5322e01d940298eb322c63a47b38ade1eca1dac3b52885397e1608e5e8eff00cc3bf45cd8a26173214fc041053d226e1e3889a90a708f44294eab826e11da752c52f23953a561d183ab03860e7273ec577093e1f6a72fc08d0b960aa2721c12302b938de02281a102b538a635d93a69c4b15ec36d92c69c4316442c9875c86e70a1418683729c3b1a9c1944e17838a13aa708c06907d9383e104820103d138262ed84249c0716641f74df980ca086a6f9c15b03d137b66f683150626419a6f6d039063e450a6f3cde7229a0c7c81f4de7862a0c4c83d4de587f60fdc8844ddf864a0a241428e6c9bb74a6c140816d25b93756107820d1a074dbc1844cfd8a66038410d4cbb844e0612465c243079e168406648c99192232c2b04ca9908220ba5f4cbe919522ebc09d8a3e9953050c09e8a2497d327cc5408141151925e63118560913317ac3b0863a8fff034c309844a8fb70104a34478181320ae2360c7430e961caa332c7730dd1185e3b493d285f7198417d432d8ed208a49c193de81af0c7c18b8da281a3035c67e80d081af16943c080d71d3632a43c080d71d3615fc30b8dad0ad63b9c7448cbb0d82046c1968d250e52075c1be83190626395c71886df0ba319c434c437d807a47dc12a432d8f02035c6818e9a81af1e0430b8dad0ad608e47738e89197625e406883c901ae1744360811b007a19948dc87b5065a383c3ff8d251a863a0c049877900a2015466a804306fa04243ed8dd48fff1e0406b80d1079225e465d86171b5a15ac2e886c1065a383c01e8ee71d1219948dc87b5023608e4298808d0ef2015466a837d17d23752196c03d1dce3a2433291b90f6a08e4a408e830b92215c32e86691c62) (ReplayFast.packedGroup 6 0xee41bf8a2f1bbe3692ac9c6af0981148642085209b1710e46c5559187d65314ac7c59d0eb9563671085b8a9ef151c2ab94f6aa0749fc0f45167aa06459aac5cea50e024dec39551ad892212748d6558982a605441dd80e3043607049b054f78dfe53daac3c5ab15b9561612182deab07005400e8080ab0308ac31d5365a6ca0d1aa89c06507d94dc61158bf48faf1d9ca8942cf8c324dc43eb82ce9e7316ac79c557f82de06b28fac03d04aa05168fa8144aafb12548c6545b8afe516c303557b8cde121aa63c555298d4c9e99380f8aaf315142a786069e733ce431e551580c2020220ec5df08390ca62ea860683e71fdc3f987e30fd207cc19453cb8ece5452166c5b70b6a03320fac16f070107ae14e876f0c2a07ac16681ef03ea4f2a0f5c7d30fa21fac3f9838903d62b7a3ebc7f10fad494692893be81a303440a3533b8ede4cec1df414f8aee126408d8dd88293053c0028148aaef16542de51b18af2153c2ea92610b751e163c2824ea33f46c41fc919ea8e71644a395575889e17e286bc3cf21ad2a3e28484f1151d55ce2d786389e733ce4361553d8aee54f2a77c76729dd52ce35d94b28b4f00cc2d34eb98ae23ae2ab8c701262d51ee35d947aa81b1684a0653cd8e124f32a07c34b281d09d61e48274aadf18ac30f82e497f30dac5ac4ae595ca2fe4ab78c1a97f30d4c1b68bf8aadf0d6c5f5556d82f61322a8cd519292555ae8b990b9051243e2a94c4531c0519063209528aad355a4149828d211555a68708285221d435e2cc8560949b435cab48a4d183555a61b683711475425e1619094949b0dac5264fd59faa0b0c16090969fab3f5415f8fbca267439c899900aaacf018470155658b2218b2ab1c771160155866148a8d09ee309aaafc1890f520ef2aaec05f2a71556e1eb95598a3221064208802a26314042868c769fb3075c0a6800b01653f0e7e191309f973c7caa0459b8b3609f23e6c5cf0f9a214a7abc57d0b793c7e78a8fcb1fb243ba789cf1f051a3c4a572cb0d15e60d5c5724f479eae42f4aac8f469eaf556caac82851ead556e7bd828721f95566148828b211d448e85e8fed057a448a7e5c2c31f9542767cd8f5305123d0a7ecc2c12a893c56aac8f149f970a1c7e54fc39fb242741608fc2aab30b041618f36a26344c480482bd21c55506aa0911121ce0a1c7d05541aa823d1c1448f56aa830a54aa0463b8c762b7aaabcf1707f63f82aaac63b0779554e57e8aed06ae2c92aa8c22f044629a2aa7cabd253a2b22985c49d07ad3c6e78d83f51e3d468e1fd83f7234518ee985863aa893024ca244f99893a12447cc554d9f8a0a1c7e8554b85220a1c87f554985164242aa3cf1305123c7aaa2cfc5051e3edaa95d027050e54aa965d1cd2595550e2b990e8a1af2814586836f15e5422686b828f21115506847828f21cd54fe8229053092e412a846c36d06b62d2a79ad08d1e9a3d1479a828d1e753d367a68293050a3d527a6cf4d1ef14236a9f829705160a44846553fa1f6420c14790baa1f70a5414390faaa7b15bc2b490e6aa7715ac2b88577232d54e62cd924e9e9b0a247a65171aa72128c24c9170aa73457424d9154aa6f54dc7948f2d092e3ccaa9bd537094612647cc55379f12126c7c05535800636baa99c6610d1d54c640091df081554be8649085051e3cf27a5cf6305123d2aa96c65f0d1d54ae813828f21d24b3c80f55298b22549e2bc85bcaa4b3ddc85c828721f1548e26884c702e2130a62dc5b10b5e316a877d0ef051e0a5483f50efa13e0a1c8774f159e2a0afc7884a3586ae28d27e5c2bf1f9544ce15e91329b733c846dc8f469fb30afc7ec5521a39a06d25ebc2c317ad541633d9504aa3f00f4794551d8aee512a9bcc5cb058202349bc80b4aa373d6c15f8f3a93f3445c15f90b08f5727e43d555198eda4bba7b2c76f1eca2edaa74c4f7188d2fb60d681b302e2131a1aec35d17d953061ae94c0a60b1db498247aba9d21eaaa8bc12d09114c162f69304aa2b524c2d592eeaa2716ac31e463b8ede18ea7fec3f71ff954463b69304aa1f49149df46378ede18dc9858adea8970af4a2549f9a9d2089c11089f89f831da47e08616a313176c227841c83e707cc1c34ff39fe610c421d8437231154368f18b94aa17010c0625509845e14d2a83c7690d4a294aa82c1330919540e7be83f722b95406a6d84c2a95b1a9c1ab94eaa90f0164a43548b808601faa1bc22d286903c63b4807326b207dc0785351801e50da907c03929591d668b0920f22e51d5e3ac87570ea20d1c10d93510eb21d5c095948aa9ff45e47f5843922b153f63b783c0a9f716ac6f354f98252055aa7bc69d0e5553d6216905ea9e7408418b90aca9e319c418354ef8ed21dac61c54ed862a4102a75c76b165d53a61178223045227caa73ca2f01f5539627e8c34a9c700841845443a8862ed2a62c59907d552c68678f4307f24382a55d4b129551eae520821d1521076611094c50f560762a70c5db0841537e04b8095043548863ac8757299a528c91054dd825e0e3418154db80ca0fbaa6cc5dd056d535e2868b04a9ab028410d51b3a3660c6c87154d393f2050c51554d185de48eaa67c01907dd53362ee82b4a99717ac2f68bc4a993012c043534987b64d2429a53af8b2216f29a4d3af2691531e00e83eea98b08841e054c38aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x13b4a088ed909aa1244a9a4057893a15bc1e383b707720eec02b8e1910ba3b0c2e4842b282a34e401d889b011e2004404880523be1e94431840b175206e46c1826f062e51bc71f426f90561724192823b19420eb41368e3f283a3b6432f811b08fa54b426e827510ae1a340a586a5292a1c542c6883c84db1f6411d86610232215c3bc826f05f506e63df8325047606e46de804d1cc238fc33088570b16476477641b9876e0ee490683151fa9015e7fc85cb0ade328419283ad1b0606e444d805704da38fa0dccd830b9615bc6508325075a01e471f8057086a47fa02bc3170232198401f83c70476200440488050fb2215c3d2805710c60bec17e858d0f0e052c346868f03720e1410e875ea0eb155c2464ff9876e333ca038d3884db172c2b783c7064a08ec730941d00f2360c76c803b011a226c08d865f10021de48ee885704da397a7ead3a91c7d3b1e06895a29d4f14c49b94e9d8cbe046c96b4e978246056c0ae819125c53a461c6830a9d1712442bb8c8a81f30114ade40f381e607bc07c46c78ece1fdc3fc888710ea429c3634e8581a64fd23ffc0d325f21ffa5dbcbb703724f1a73ccd5501ae374a729d0d109921bba716c5450aa21a7a705c27d04f6153c7634ddd8c2654426d4c0eb2b52513a6b6c2b3013a5352690c6150eda4bbcacd4cd7a2e254fa668d5051729316e0c38227272d2e7e2eb84228d8b089c3624b9394762fac1a78baa9693523c10d4b398ab615343064b2d8492429489f831320c12cae2bb856b22b12c2e2b495429577316c58685ab16152ad68ab916f0932413247ec54f0a8e16e2444c2452b091e16161907485eb1ac41a142719faa44ac86582bd1ff109ae444849b02fe37745c9424f99a236a41dc8abb04e22ad4a26803904d635b417a8e2d28a60c7c1278b3685eb0c941dc831316560bd459b426b99a236a455a8039289a09c455d8325076e0ee49d48e2d16560bd459b8315061a3a74729826b15710bd611d82f505e2098c13488fd0f092cae1dc83bb16560bc45964ab599a20edc6909407012109c66688da919ae3484a0a8e0b057e51fa127ccd11b52093c1388e8a849f0ee41db941b1d0a0f346688da9064a01e401c944d023608ec1dd824f0f6a1de41348ab49577334455d809119ae35b46d483b716720c4c7534abb96920c941db83bb15760edc66b94071a412d2666883b707722d2466b807901222e7c7164cd799a236a405482c319ae4d8c74b4b9f87720edc5a48cd11b522e7c1d0831503ce3a74690945505863a5a668c3bb05c60b940af825b23f62244748854519a2003c23083f907de39e2b0ac44d22114c462b8928b1d7146a636d9310a0eb41d48c98499235126b6113822b135922160b783b91109294e0b783b90d7622163ae834707323752412c61910491f863b485b106b6098c8e58a53110a07b43f056138b9617dab08ca971896143c6245377a6ee37fab07c11305cd40ee2bc864f0c0d14e608d849b08ff197c23f45378a6e410c24b903a8a6f128c24c914684e70234b0785390a6e09cc154560fa37235143da853d23ba0aa26a2cd452371583635784baac170eec314875cabfb16541f541cd839a57f2ae7c0432b9d58261ac8b14ac0f08c40d75605abee5794276560389223b7ab00c13b17a518162bf8604abff1654a1355e587a215fcaf255fd839200aaafdc2cd0eb913be10584eea68f073c9a355f98a52149c63b55f78e0a1c242b055f58f7e3ae2af9c6bf24e933060088cc0abe3164c3598560abdf14b42938c60abdb0b44a0655eb9b2e1544a1455e9ab8a075c40e95e79086146aaf2c5d70ac11916322875cabc755c462855d59a6a57546948ca70aa250a469d55e18a5a14a404985cf0819577e2a786088b6718bc2d955ddab9256feadf95caabb71ddc35786e8abb30b2c17355d783a60322ae2c52d0a525712aeacd351a0234a46cb8d3aaba7128c18f8148ab9714a429395caaba314a4295865f08f132a6294852b0cbe124cae88ca908f1574629485270e32124c28c55cf813600aaae6c01b2525572e38c8518ab9314b429485c90809571e1498c3eab8b023c20355c383ae146aae0c5290a56046c23d55bfa3be20faadec129005556ee9218d4c80f701ec94855938b92102a9c4c4c52b2512a6a49938909510b3e06c82ce8f9b08f43e655b9808e017c04055b38d261a544bc55b187721ac43ae4d2d814a34b2894c06b2b65449e2db85b50ac1434635786ea8547004c15150a5a14a0c7c18a90369ebb449c89483f91eb93fee7fa8ffb07ea401a860d5b121824342adbc1ab034629eaadac9b500e627faad9c5a107dd56c67a28f3d07ea3cfa4d2c07700ea26929dac3932769429680b8317214956be9b78304ab5b01d46da4b938aea2e4aad5d05f085241a2ad4c6770ce61d72ad3c6b30eba19dc26150c589264312ad2c5970501568e336866b0eb956862c1869ea5eb1c0c1ce4e6b81b24bd2733ce6b1cce086a91ec76f045e48f2acfc6ad0d5615829dcc3c103ee1fdc3d393b8a64708ac991559d86ea4cca97ec76d25f947c668b91f117514c8e99180f68d8b0594352876b07821fdc3d38839110e32ec9ef849b0d8952560b29494a77308949dc47a98f5253f2acdc76d27c5106620c845aab331dcc39550a78e6e18f27dccfa5062e3ee2849d0a72125565e3498664ab2b) (ReplayFast.packedGroup 6 0x26044bf8941123122b630a8983131a24744568941131d14064a2899b128a140430a83d107a613eca5348ad87a20f4c45993471159251628085070a020f4c1e8861512964d1c2788992928316ac69048dd89fe18541e883d312824d1c4b04501930a0f4c1e88615128a4d1c4bd84f512fd13fe27f8501264e23724abcb95098d2376213896d0a222372280c50509f2263227fc4ff130a0f4c1e88615128a4d1c4bd8501073e235a27fc3d307a218544a2934709fe25ea30ac95d12ae18524aec61525c625744bf84fb13192576971861512ba13d44bd495d8a0e185246ec8dd25c64b5a30ac61512ba23749718615133618544c984f11309257630a895d12df2614284899a92db25b428b8513130925b64b6851512bd185699386148e7b089ca7e46159306185439e897b131a1da4282896112de118c459496fa7c621543fe937111a91cf64b7873d12ef13c4279895e92df1cf44bf84f912d11cf630a88d50e7a118c45b8983079e0f4c1158953098e2e5449e94ad0b6223da39ec4f10e7a13dc46b473d8c024fd4458924511a9185630a8981132e13c44c746159322267430a898d281e235230ac3b10df61854294899d293e260c9cb873c926f11cc2534615933a185449b845f12ee184c278896e92ef26744c183cf07a613c44bb86a50d4e476a4bbc6fb0a520ec442d88492a12235249bc4f11161185637d85290762260cacd8849126e1a942788614926f566c424852913060f3c1e984f112ee2e5449b86a70c2b216c3098615292a25ba39ed3730e7926464cc899112f614144c6499992be25a42788960932313cc27c897e930726644c89327133e141c4c149919332260c2788990a05f0db494e435b8b620d6ca1b5011a02240bc18a9032aa5b059465d534986ca0dc44eb492386ae248a30cc6192691543e1ab929ca72f0f3c1e986a50d4e4e5a4c3c52b0a52261a8bec3f922f9543610481b0a9ab038422d54a98eca4c8aa53c98d268e2522a4fc6130c2a25d49848920a92b4c2448c5125a17e449415e8feea91f15dc757547f85c20202a37c20f0eb90996020857704c939c61618fe884cb10a41328e70a8db194c17653f18aee51b21a0c6b106811206295852909010dce35f8372a34b15dc9f8518585c2440a4a9d4530226254ca294ff5a34a51bc8c284331fe94006800918508623fd2a3cd137062a45daa37c42b28dd51d6089945284e700e41395001885210dc800546f88724002a2ac8f307b623ba2f9c5c9085617caa29c54b0aa60f3c8ea8f82a89f079c061544d8aee46e2a0ec7490e7e1bb2a07d50f2a114bbe3b6959b0c264bba8d5c4d5284940a6814919520ee12648d554078b5e18f29fac3d1017e11129f2c33505014f1e16b821aa753551414a954ca7470f3c1e9816302ca4e5e49e8b9513114e4e0ae869f0286527a9b9c8750fad229e28484f1114e4b8c459499da6e626643b6899ca6e71d9c3b4899692af255c4aec5150a1e25fa4abc8d70a0e236a4a7c171097923564a7895d11aa255a4a7c94f12ad254e00f80170101253e993895309e2253a993c3d107a6361a984c62b2611235627a850f12a64b8c46a482787b6209c9a25309879e0f44075845aa5f30f3c1e8861f08b549163b893e5248a4dc2974c6db270d4b8e0e293a2a5af144427c8992a3c303ac8f051db926e2e544bb51d9a78a48ea8b8d45d23c604bc8f6516f86ea4e4a86cc231279d3c3678690d8a25708c4a5450db8a2a2a6a865c57f0c1142ae3ae84df070935762268d5ca14f0d8c94e50a5868a167435d94268fc31a9c3f0501da40207a2552c4f30a1a14145524ff98ee613243784fd58146109277cc59d0d5e509a58ec50b0a0a2c72779c61f2acd1d7e852875e9ddb0d841a78ae29db3174c2ea875c9d87537ca534e6186d22b4271fd077203a0c5481e4e198ee61bc26f6d0c721b6126480e4dbd8ee61a7a6c1c66f091934e604e809f0bc9330e3a887430de13286a9d953d219615948644a898d261a542b044bf8d5e12fa53fc44128bd268e04780b490ef05c435784c5097d21b62ec878090bb0d6c5d0483d845a42aa3d8c16f28811e1e3c389b300ee268a3c3c07500e627f23bcc6bb1bd91d7e59690cc8d1b51e4661458d8222069c92f44dd8596397a23ec44d22510eb6089846e870b56a424642fb8aa215242dc42bb8cb2170213ac44d07dd09be32c846e84d71ac4ace4269845602ac9934217aa1a0f720dcc7730c8e57ea03cc5470aae1a7a02bc24f00ae06e405483b7040a08340f483a080af015c7798e4b00f106e602b8ef300f24ba469c407980ae3bcca2a80791df1024624e8c8a80f336f4048807923b634e203cc49d00f238fc18a80571de64d8c70c82bd086e1f6a048cdbd00f238fc6c18877012101e61db83b928ea3be403c831f2752360a03cd41d1db251d477c865f092e01e4020857704260edc10b8205041a0ee41dd93a9060a0c0c6c18557022e00845d18baf0576503c70c8e67057a09aa02bc3b70772015c77c81b9280a38fa0dcd4131a7200ec21c81b91c3215bc13481d30f6109a616083b71bfe1e4c43696130e220e8a0dcc3bb076e2174761842b0ade179c1e3832504760ee4a0a8d390076023c0dc8d83023209bc22281d7093e29fc5448eaf04d24c22137c3bb076e2174a0a81b9040a08340f441b99d86015c77c874f041a)) (q (ReplayFast.packedGroup 6 0x22bc4a6895b11d308b43b4807511ad23960b893888047090c12288bb0c420b7c108820311fe194c32c88eb0482008c00a95832a8206bca278f1e91c3408418790ac91bf169431e48dd8a0e241246dd2f507412366069932291ab184caaa48d1a1fa45e414490bc919f43e414491728767089c1b583b291933f6c15f8fc4918f091c12182450412082c9b248c3a752551c78848c19f9a3eec1438f16917f084416f48bd81d618ac44448bb923e22ec98f891491772454117891e916f08bc31d47618ec217ac38d45bb8cb216ea1e8c1cf07a122c631282de8373005c0dc483787b6208c41b844b0e6e4a82455c2ff0739229e3b491ca914b18aca70489d895638123eac28f052a422a3d4c2d105c9186651685eb1461157636586d70eb9156604d93408aa7518c084920300ba016c801454b8ea21d0c37445018d5a168a27fc0170e0e1c2c89343d389fa14542848c9281c303ac07082e287a3091c122870d07390f3e58c925d14d90ece3b792fa84cf089c3d48cba802f236400b892e8053044c176401fa17245d415f911e802f005c42a87fd003e23748c888d4802f0ecc014801712de25fc99385008053007c1119492802f0ecc0e98267003e18bc2ae80290a96156400b87110bd6143c303939312fd0ece13383b3003e17ac46e88d911aa527c99d43b3876623742a9899a876723741d988d5253a236a1d9c8dd07a255c446a929d073e13fc1e7855d00520c2483683d310ee261c00f949f131226344a4893d11aa1aa41d943cf879e23644674553a53a23521e7c8d5003e23743b7929d044e4e8c64e814112fd0f163b693ec84cf15742a585590aa62364486423b87f24542041cfeb004b0fd47f1401f84ce007c30c8083004a235411d9321116d08ee23082e104760f3c13183c4879f4c8449043c5a642248446e84ff079e0f4c4ba8e6b0faa1e9c3f193e1131221dc35784c3119e0584113818884cf248c46a401f804a007c46a823ba64224f200fc017003e03bc04094530c32020c0128553050213fc1e7889d0dbe1b9c7c8826704763e347a8828923163cfa133d45309fe1b9c7c28f4f0512462c79e423b8106186400f80250aa60a041e983f51eaa3e5c11d8267092e0f147d0865313010f161e98f97092e197c1e88f930ae613fc35f83c50b92215c43e878e913b020c00b801f01de02042a988dd0a960f3c7b78f7107ea47547bc461991b223da041c02509fe0f4c04188770c3223e447488f311e223dc44e846105c223bc41288e0913b22ac41388ef08ba141447646198c3201d445b88a71161186627f808307a621dc00f80250aa60a0444e846105c2235445d88a5127a24e449a89130ee2186245dc4ff11aa01bca29854b002e0f4c36f86e70346474ca958936914b007c2a9828105c20f3c23088dd117e0a1c131891b122e0f6c8c590b2913b01bc00f80250aa60a042a583cf0b7a2294143918b2181020e0128083113a231c00f855305020b8445f88bd08c622ea45fc8dd079e43d41fb90f2913b020c037945309fe1b9c00f80250aa60a041e7889d05c2118c45288bb117b01dc45f8263118522ee47b88ed0a0a23c2452d49d1bca0fe4880489d91a201dc47c40839182229445d402589fe009400b889d079e0f4c5ca801f0106514c37388bd11aa089c00b801f0106237446488e51256059403b955e9193152c00b91d311aa23742ae854b0ab2154c1e790c1253a23dc125890c918301dc03988aa917b009427f8017113a007c04194530dce152c8e983cf11762304860824b1179009644e8025118f23e446888dd003e152c2a98017079e020c2de807712823dba012c89d004a13fc463861522064c2495383cf07a62e5446f890300ee229603a88a4918f4a9c1e783d3172a23742ae854b0ab2154c10892f911be241c46488a5118e01d44a2490780ee240e46e83cf1ede3dc41fa86591ef1237e95388dd079e22ec45594551295009644e8025079e118446e801f002e22f448388df1206020c03b8944804b13fc3588777079e0f4c5ca889d12a6009432c86ea804b005c00f808323160f3c23088dd09fe00942ac86db05c20adc8818f3528aa43040879119057a3f8a4a5c0731ee125161ed8f7092833dc41fa8f78924b0fdc1fd91628c3308bc30c491daa363dea44ec4ff003e005c13588d512462274a2991850101227627f826b2206007c00b947f113a13fc13591030c421ddc358837520da0ee42ae802925561d741c78308913b00a400b815d09fe0dd40d0891d033a09ac88186210d6241b40b788d504c20f3c1dc88dd0aba00a400f8017113a0c244929167126e125c72b93c6926f237494e897e924b13fc2ae854b0db60344379869e92474c844cb491d91ba0f3c1e9915f22aa0fdc7ba49198d5224da46ec8d911aa23dc1af892e91b34c8446a48d781a64d3a459d3c9247522b678a8db890e70fec89646c38eee0ba230ac6b10689140627e898c89ff13fc280896912ee2372280c5010c2a260c231899d132e527c2d5863d13064e5c4bf8873110e1b0c341892e8c2b51d41e783d3098e2e544c1876911aa542442a87fd236a0d8c4914501915a140430a8983073e24944a490a711a922b6456850111b6235c99384f111b122b627f88ad12be13f446e48ad8a02009400b83d1115a18040618444915b1404993898308da4c2445684fd1162) (q (ReplayFast.packedGroup 6 0x26142e643b18c9e003206cc3b101b21ebc9af49858a5e25bc4c6896d0a6626144c98dad132a261c6dd8e452902495c2488dcd1b3e34241608b6a932b14c42978ed3287255ec73c4993840e083c0af82591d5607a24c2c98509e22db41258b06930b26145b54991840e083c0f48d7f026e00324c7c0431a6602024c6cbbd09e22eea4c4c1a31b4d260e4b7852f12fe260c62849878a5e36ec6d68d791b6d26161258b048a43148418a8eeb1d42099476b45219a3638f471d8e311d161354290498398b213ec624497f92fe141c2788c529303092c584497f989613d4623497b9dd60c7c6dd497981ae36546aa83151acd035e06b8e4f0626374a4b6c96f0a5e25b44bbc9770a1253a24bbca9909e22a5a4bac5570a9218224b7d3010ca625ba4b8c00f1a6525be4b789711da210a474d4971886a10bc741496f8a5e14cc92b896f1d3610ec692496f886a10dc6a4496d8a5e17345538a9b09f22aba2e6c52f0b9a1a6462449698c5614cc1dd8da891e7377c47946518ec64d62253c6a9094d1916328864492c353cc18f94ec92bf3ecc18f8fc692bb17f43018920810f0794043414b829605d425e41f583ea0d1a4adc31f2069256616090ea92ab059464e49538eda18f24a8d61323ae509249dc1c5127525362bd869e929715e4303494980d237e24a3c90903d1251649181e8928702942f182b6927f03d439793750f2924f622e82ec927708cc952493984c24a6c2cb80d0926f110c784493581d200aa359c52f23de44343ae414b897638a4359830680030004004814a9267083c529488d872a0e9231ac76b0c6a0d5c353888c842f085c894947a92631d443a186ea8faf05041b08165292e0ef23cec79d0fad24be2cb85bc8b331664ac74017802e2a2207cc01701f124b600b96049257005cae74929802e57da493c0172be1073600b81cc9247005c9be42cd802e0b32490c0172b3d247e00b95889237005c9a54917802e56ca48ac0172a41244e00b92ca9223005c4bc490f802e4d82486c017247d242e00b919c9213005c9cd4907802e4b4a482c0172589223e00b888e9207005c93241b7802e06da480c01724a523ee00b920a819b005c0664177802e05da3f2c0172399183e00b860e8057005c0154561802e1582013cfb91f910056013801502b500763f2802305960072469d04f051240521e8c54d11f5007617282e3003a0e8446983d1121213f448248ff80460b2c17148f79f6e0b0483f47e591ee008c16587e491f715542de48f9a1de3d2c79b48f780460b2c171810f00460b2c17282410486091447b8f1f0ca6550247bc0230596500247ac2272abd23ce1928dc3051a3692478cfcd05123faa477c20d28dd0996248826486b71a9c1ad48df864a3b1a455c57b28e51cb63968f4c8fa70b543e941c7838e22aa46ec0412899235e3b89508919b04bc74840918ae60242462c577161522f62b595c680f705b403d48bb845e26b245ac6ab2b2d22be04c93b481c7005c165802301c522a601b8fd8865b08a419647d38bba48823e8c66f1bc11cb614890fa8d33144c89846358ed64faa163c3691c390076087801c853b1b7434c401d853a00741208243048a118c59c865902263f2a14ec01d12222374485401d80460074163829d07e723fc990890a858f0e7c49f9321128d0b162b785f0803b008c16582e3073e008c23088a9058a007447f9251120100761cf846111520b14011824104860914125907f04c60072162c023128e25544b9835f188a1f4c3e887eb0fe618d41de872d2659007623082330eea091c00e82410486155412282c5126225343bc83f312a20f6c84c42c5848e0e7c0118243277e1fcc3fa87d10f9e311416382c5128624cc2f380a926361de44b881c52b1607a2454c023125a249c92889288f2f15342ad8d628c6b091c1218bf5077e4efc113834911ea1e5c46645bb807637fa03ec2cb242d008e0118955117622f40118973003a090412180150b760b8432c88b511ea034c115807d015203d43cc80810ff23cd41a483bc80fb18d40118243117616ec17088f50cb201f400e8241048a00540408f1e8c6b008c12188bb0b760b8447a86590ca600741208015010255022ddc07d117622f40118973048e090c4ca861305da044c08788f50b76089c466863526760d243cbc353258624ea31ac02311ea09042a682430aaa09142de8f1e8b771dbc45d88bd004625cc309807d0482090c1228adf0c761fe478f887511bd01f6485802380fa22ec01180df1112184417085bb121e23fc3b693bf0ff221d4a0345bba64201f445d802301be22243088243048a043c08982e1117a091c120854d0ab615544ac94c70b7a3c7c79a85af0c6a550423a88c51f0656dc493407da64223aa011c023115208b498f88ea804722ec45e8247003a09041218015004601f42dd8f3506924a74457894d118a08b403892250f2e1e9c0c4816302ca24c43bc89508047008c2ddc5a50cb24c8445d88bd115e25349778958804716ec12382410486560c79a8349253a249c457802303461b7cad640238482090cac18f3506924a74457822d117622f44a6802312b21db4acd861311ae213c3ea930e91db55a4ab548b98516422a2ddc5bb048e090c47688eb11f64a7492d834906ae22e496188e68b7715342aa85ba91db22ec45e82410486560c79a8349253a) (ReplayFast.packedGroup 6 0x31da164c2c9027e03541078207001a07a405f80a9027214cc26c84db05de0e1c1da43c98fde1e6c9c243b5975e092c57b43878ee20e1c5e3933f13a10e1e18c8313236a1fec3f9879b0fd248ec1c3938513d60e7c4ec438798c60e7c60442ef93d22f4c641831906260e7c6078c29070e08ac9e283bc859304e411f82c917a508fe09c852f09ea0f2209fc20f040e00340f481390a5e04fc11f8d8105de49046aa83b51afa13541e4cbd104962c5a1dac533290229fc6b082bf1b210ebe297853318be279c0698c2705e31dc49f942ef801a08fc6c0813f01aa083c10381e90e9a1d142978d9504ba35f426a84431b221cac5ff425d801a083c1038d4303d108fe09f80d5041e081c00681e9018214c42978533287255ec2438cf11ace365432e85570a9235dc11f8d1523a60f246be89791aaa2f3c5e98bd1178e15d427a83df080645fa09fc00d0a6214bc75a8d812af604fa0f9c57325b652420f6c00d037704fc250849f1d4104fe6ca849d1ae100360f3899104ba00340f3813f05e2196428384f1037614cc2978c690b4a035464a876d0c26254c5e68878837731d4299852f18d216942f3864f192a184c31c951110e207bc0f68836827f04e412e800d1da6079c0e980d5084e04fc27a81bb075e21c443d87e90ffa4efc617839f03e630145d7923b087a0bbc29080d6875f04e412e81e71da604fc0dd864f0bce003427a85a50a660ebc6318c850eda4af21d7c13904ba079c769813f0376193c2d2813904ba079c76981bb0bce003431c8bd518560ebc9e293be875f04e40f38ed303e60e7c12e81bb0bce003427a81d301aa109c21e863901ae1484a688c10827f097400685a50a5e309c9df87f910ea1964297853318be4bf463c400d801a2f4c006813f03ce3b4c2978c77027206ec4c8903b0bae0b2406b413f801a14bc63b8ed303ce04dc09c80d50e9a1d145e98c2903e61cac3008e4b18fe1dbc09f42c984962c6209fc53118e60ebc52b8b1904960d7c09f41f38e524b9c0dd400d9da6079c09b81390a5e07cc1cf82f11d56003469b84931a7a353c394802f0376347c1648bdc85e3079c09c82f1092612441da8ea108e71b6c96443b59a7a3bf439492e71dee0b0c6e042f19da63b7414eced3076a4b220f9ced303ce04dc14e81f317c634dc00682f11cca0ec476992e7129a36ec338830d1c790ed636d83b19dd6127474442f18a4a3b743738c9a859304dc755800d1a12353c18694671a350a7629784fb17ba079c61a83b50eca14bc27d8bdd0d0a04dc178829d0a6214bc6448137075e296c0d18d3d07623bf214ec219042a081c1078d1f1cee003436d8e668273173409c847309f60b2406a874d0e8a081c107853303d202a405f89cd16f22e3c14e8b631d0a2e2c300872b1dce360430bc49f1d1117361648139026e079c769829d16862d8c69b800d0b9a39941af8ac88b9b14945c686e71db914963418edd005e3baa239c2c90a5e2e221dac35f16410ec636e800c875f089c4aa42f18a621a6c73b93991df90b2609c852f09e24c845b041398a5e2df41648b8516fe0354103820f0a662ddc5ae8771027207a405480bf267e272209ccb5d0a622dec59f8b7f0ee20e7c5ab86fb045e04e45a782150ea604dc178834305de22ca178c53116f62cfc3b886fb045e04e45a78349236a1fdc3f987a7110e1fa4a96923b143a0dd45c189930c2e0c5409f42c989ea2dfa14ec5310a5e2e1c5c4847316fd07ce298852f191a324c2398c8282731aa41a582f103e60f0206ac98512de03545df40d986aa2fda06ac2c901aa03644b640d58a5e14c414e8ecd01aa25bc4c28c5116de14cc0dd925702710b2606a874d0e8a0b2214ec0d50e9a1d1414e82c98e56260a12ec25d0afa3aaa14ec52f0a6255ec4b680d901aa14bc4b7898518a22dbc14e81bb83760b24a408cc71b9a0b046cf42c98ef60b0c06b429d92da0364297896f130a3144299925701ae076426a8e3d03ce0c4c6c041d99c76079c1898d7c837735246848d37057e135467b40d9840e083c973924103d103564b78985260203542bf80d912da50ec14e81bb0aae1ca430641bb92ca07640dd8bf6853b1d34107839f1ae60e720ecc57f0eb61d3410a87450ea60d0c1a3826112720344483829c83772dbc60382f11302368a09cc98101ad036606a86711b35035e6db84d51b7503564c1896f130a035460b835f161103564b789850a5e31442f38b6f260203640f680d528760e7c60b8c07077a1fcc3fa87e90f9e48ec58482ef0496035c1d882c881ab25bc4c28531189e03640b48bf70a5e314409c80d514964c042ff85331c722dbc54d8b0904b6092c6db8da709aa0dd46dd8c1718ae50e43b580d70762076206cc96f130a14bc62880d9027306ec0de8a9b073e301a06cc98512de0354525930116de04e460b80d904422a6ca1d8981027f37044c48d54827326144b793010bfe14bc2998e3918a22dbc2988b0904b6092c06b8db71d9a13544bd40d9875e14cc6218525077a1fec1da81fd0f5e2e6a06ac7110a5e25bc4c28c5112ce258c2998c4316de14c462793010a4a05942e68a9b28760e7c60b8c07075e089c1b086fb037a03645cd87ad027e04e406b814105de148c91d883f0fde03540fe47ad8a5e31440de8227075e14c462781650a66310c29287ad0f5f034c17089e28b9b)))) (q (q (ReplayFast.packedGroup 6 0x2b545678adb104e26d2276c92909d9150e1db84ff0711002e2b685c90796135432f88590a86206c418800a933338fc18f83132295265e1d08531075526567dd81d7202925f61898319226d076e7df90d305824262062c049031a06643a9897d018a076c26d49938146108a4c8c203269926361dc816f043526261198522930f08d406f821a89df105c38484ef08b5261632689838af255da4c0c38b23c525f647f87530092243c062497b87120034a9449798aee52424b7c0e305bd25b6168894292cf019c031821a92c719640144955872e086a4a4c3171d95251e010815a92731aa448fc1db0435243621491aa911f223c838849d20b1223e248849320c119ae050821a883f108420f85df09d50ca62bc888f065119162bf8da100f219ac33686450c0d2426336853284a315c4128490795de2b3c4eb835715a1003600689488b3300342cc4903801a251a322c00d0c89154e0068552837300340dc455d801a157245bc00d2b5d22ce0068ec29143003480e4895801a3b62442c00d21550e16006838490f7003486c4871801a2d22434c00d1d2d20de00691e49047003467f47f5801a35b23e7c00d2c151ebe00688848f5b0034a8b477b801a569a3b8c00d1a051d76006958c8eb7003448f4753801a537a3a6c00d2b511d1600695a28e5f0034ac84717801a4c0a37dc00d23611bce00695b08d5300347214657801a480230bc00d1bb517360068e208a67003432b4531801a1bca297c00d1a211496006936e8a4700349e74521801a2432096c00d025913d6006890889b7003493d42dd801a0b7226cc00d200511fe006889488ef003494d4473801a2282201c00d24c10f7e006890287a700348f743c9801a48ca1dac00d24050ec600691ea875f00348f44123801a048a1c4c00d0eb9086e006821a870f08c470781b085fb011456342f1801a076c93142ef801a25241f742cf801a090c38e87230bfa4a6c2b042c9807200dc80a429d8b2a50a212ec8430a3108fe3388cec844705fc97b421984c60b3a10ad20d0072505a107c5510a9216f2103c66905f907b62a8869c83b3003c9ae41bd8582362a0ddc04502b9051e15f9612827f0d3c5f84139a8ce07a2005d593001611fa06bc575062a54ca06ac569007e0f5a068d1ff007e2e62006c0d5271a035c06a813f0e2e00340688147037604e209fc0d5001a03440a3813f1cae00340a3897d001a051c72b8aa307ea396a09fc28d0271035e06b800d19d5035e06a800d01a2051c9fe813905123702006c00d027100be9f8857726a65242006c1bd03b200bc10c8215040e083c06b813f0019076632c8533089100360da800d06ca399a0dec0d50dba15ec34e80d50dba339a006c02f001a295209cc02f001a14bc09c41bb84c237a41478cb4827329b458c84f7162d00be09c8491092a035400682150ea635c4747802f02b2395c0d08cd5027e051c0688477051e09846d68345238a38c4191830d159d04fe23980d482730354773800d1d12127c6c08edd02b20684672829d190d03563a2874d027203543954139801a04fc09c8aac827f14bc1e9813f09e213ec559413f8a5e0f4c5588507155d035606a813f07623b4c0dd413f8926124475040d58bce003406a852f0a6604e45568601027e2a9c54f8aa90c2622dcab0413f801a04e455680d50c02179c2978533027e13dc1118c5f1bba31e209fc53318c203540068139155a180463f86130bce14bc99e95608273003429781391c562a9a09cc52f1555035e006852f17a62f4427b8a82801b03543a68745040e083c297800d03d204e40f680d709b22f4a06bc0d70272097476b813f01aa083c103800d03d2030418f88911b6d04e609f8ee70272125430b4139841e081c00681e901aa110c1078207001a07a49208ee7027e035405f80a9027214cc0ec823f075e0b241c381bd1a861dea0dec0a9075e14cc15f8c2f073e30144ee8c1f0df606f41e483888593083c103800d03d2490406b8d431b6d08fe06b813f01aa083c103800d03d202fc05481d3084e14bc29989e918c231dc6418523073e210c6078c2910d21bec0de8e8505de36dc6e68d150b8a0b146d641d9841e081c00681e92482035c09c871100f234546db8ed1047e0afc5e98e131b1a076206bc0d5041e081c00681e9017e02a416483b50806035c17883ae81af100c16483b501aa083c103800d03d21d343a2852f01ae0f7c26ccbd109ea4ffc5ec40d788060b241da83fd01aa083c103800d03d202fc054899301ae0eba201c2c9076a0ff409f820f040e00340f4874d0e8a14bc5e98c7709aa0bc41ef897b1dd650ec3bd872b0e32320a1efc5310a5e121c9db8994876b04fc1078207001a07a424a81ed1dce49046dd42f185920ff41078207001a07a4773924101ad0b2609c852f05920bc428384fb17ba092c59042f1827e03541078207001a07a405f80a902720bc41da8bb304962bf21dac3b50a6208ac1ef80d327e603d439787950f32208c3fc844b077a0c641ed8bda87bf14bc2998c6718de2f2c1cf83190626302c8ec83bc876b275412589c085e30b2406a820f040e00340f480bf027214bc27882f113a6092c4df42f189e204e4297853305e22f241258b1285e3083c103800d03d202a406982f109e204e42978bb104962bea164c0d5041e081c00681e9017e02a429782c9075e) (ReplayFast.packedGroup 6 0x4b7a558cda3122925568ad8fe10582445a47bce1d115a0a4414588f71e8d241e2f0838891933e7414890e28feb3c5c79d82c31ef51ebe161915a856b043c15a865908c611840898d6311910ad615a87af0eee0b843258d4f0de50ad608782b484330ffc10c42b5856a196408987af0eee118417087f5271624cc6fc84c50d5e096c1bb85830dd51fd608987af08c21fd4499938d07350ad62318461056a044c32c88c887371ddc374875512a90ad60898659022a192c08182e10f5e1ddc2308ddf076e241c1bb82b51c72208c1cd8b98920f241c5588de89bbf377c6f442b597fe178415b82b50396086c4308e111bd138e6089865908c21ebc3bb86e90d5a576c1f58de89c630b0c8704e2b9f8a0b0484f4e21964e4c8458148c99bd209c489488c91f962b92558cddf076e2ac41cd872f0aba2e648684ab1801a2ac410d4db9960a434439749558eee1ba4aed8954920f1bc494287550d5e1cbc6f447af8f5e196423089071b7137e61f583ed0a8a51aa6dcc113021e358e12d88910a8a003c1f7893399ca21cc1608b4e920f1ebc3fac2e127151ebe08a865b0c961964081811305c2043c2318461120e0ee43fa8d63131a36e4894893312aa1eba6dcc113021e118423182e102061964325865b022a241c3fa8d63131a3f0c27184c68ef72eac9908bbe89c705bc1dc86bb172a1dec1c4813109c5358e2688fc292ab1d2439747f592aa1fd41dc8d4f0722358a6b0d1290ef11fd61dc82b50fea17846b04955877236e44c6816f24ee1fd426383b912a9284e4ff8a0306c6284a6f0d0e1052e3d0a6dcc5f9077236e46f0895582f625541ee4de1899e3fd45268e129b7317e41dc82b505661fd42a7801902f6493c2678f351fea3782483c65908c637e41bc890689c7082426184e309192b96584932115e5241e089810f1c3a2b94464827090bb241c4eb836d10b923266dc8f1508720fec4644db99b720fec8994e1da246387416090969c3b3eec15f8fd29c2745d473890b89bf3045432d865902260b8408784611bf237a26f2cf3511e637926fccd4f1bbe0edc2cc8ddf07220bba6f4d0c1169e0b0c6724de588ee09f26f0ca0516122c3492d8af29bbf0ad4159854f299d05f6357817c9bb705ec2914cc19982067a6e9cc4526853736101821101ce06d40d880450101370e05092ae9b830e2c18285570f01034625180d09b7717942b04db7840a084c0d64dad8b9a16f26d4c0a1057135de2bc8d769b4f15e430441c79a42071a6d1c04903651c2e2bd871f0eb91c1e1ce87070e15367e04d845a9b2b15e493a95790e4e1c843ae414f8302053a6c8c7510e861bb26c6c701074d362e1db8389196b0f2465a49278bca249a6c0d15b1ef60fdc8b24bc7978e1fd26bfc9210dd135f6554925e9af31ca42bf8d77912a181a6a7c5e11a9d35c609589d09adb1c34a0c4d67a55a0e724dbc9b7069e26826b1c21b1ac30cdc1c44d5587ba38126a7c393056935263a692929a8706a40d181e89a7b12c43974d37801a0fc2699c7450d3a151435e4d2b92ce09ea692c23303d134863a4838f068d347e20f8ff29a3731141c44d158e920e3c1a14d11a17e428c18b901499cb339478d83fb1ff9342608481051a07010c38b4cff8596008c0ef80bd16f9302685e8c0920a133de3b986f299e31884165802307761ddc490838899db11dc1404ceb871211dc622828099cb3fc47fb83f91e31335619a8388829748540a54cc7984e304c2798c289977127c447413f976604fc5204cb58e0e158264dcea70d6e15824ccce3f133242a48724c9589a2323686884c8990f012c78449a78452269a642c01712611c2e3858560980b153c6024c798e9a31d6096929298d344a47c14c63a9ea41a262fcfa91f6610ac7d54c53893e12848ae4c4b8b320fba623cc4720ba3cc41fb9064988f311c1fd83f51e55311e79483f920a9311635c86b50ac130be165802307760ab41c887e504350c2e15c8557061530463b982cb00461b343e78016981f4ed45cc4c0b8bbe0e22604c313227130162ab86bc97ff1b3436c838897fb42c485d83f52165228611888a097e3438486383f5219d2f767a190e107f6431a5edc75f1b6a0fec6f34bd5a162127c80a4bd187220e825e7c6030ac12f261c880a112d52f1e1c8821a977b1c84393838897331b4c3728388970b49d41d885d5160d2df61dd87e5130d2dee78b8fe107ee3f8a5bbc44d24a92d5e3078e10969f46848c08f8707ea3e3a439cf5d169e21cc7af4b4f87ea0fdc7b1460d8c1a1bf42b04b4992421baa5a3c191033a086a59cd5571fd52c5e2d180cc9627025c0614b0b8b0204722cfc59f27c92c1e5678606960b1d2439f86ea95f708c44304ad9824e2742567c92107bd2b1e3f2887a956312cc1f64aad834a064c3a94aab834a064c10d4aa9832a069c10d4aa39246086a54fc12700552a6608580fd04352a5e9439450951308cc0e181e894ff1dcc52ac0cd0e55294e5e58a8517be27ae3098f6493d31f9491449e7968e2cdc59d835713ad2776612835517f927662ba803d1a5527562ec92be934700e44d149d38eaa1d1c3764215858608520bcc6af02f1062e2e4818a92bf257c80649d18a4a0c1a4dfc4e5133d076e0ed89bf1ffe0af489749bf857e0b0c7eb49ad8c924eba4cfc5df0849267627188ee93370e6c15c485995b2)) (q (ReplayFast.packedGroup 6 0x33dc1bb4f3f868e0dda79ec71f1da53cde3798cec9e571a541ef4f298de60dda790c54528c93c7e8e18fe09db3010476c4f1d8bc2266a761c5b11d8630f278dcec315fd3c5624f92689e231dcc5a44efd9dba369a77bc44d288a3b9268dc3b91a353bae37d8da697f3286c5fc8abe9dcf1ae49974edd8a9e151c2de4e4f8076393a76cc039007a3ea276bcb7f253a2d72769c7490e7e1ba2768cb7314362d6492d8b6e9d972bdc94e8b1896a71dcc5a94ec78a92181a761c5af0b562c0275ac4a123313aae2a295de96e3004c95145ad96e22afc2d68b728f93214c3e494248a871ddc2a142cf8c060b3a139c2bd04e51d6e118875a8bd3532c2f445178a1a145a6b8c2131ae133fe05c8cfe96af531c5ab41478ae2051a753c76f25fd06f601d81bc966b19e459a44ef8c4613ba4c3c3bb130d3a861c585490a8e538c15c4e9d8bfe17ec10c88ff0ac111de13084768937126c74e4e9b82260b8264ec22719390cb63b4832c8ecf1d9c9eb468d85821a3274bc2c326211f361e587cc9d2308c4a8146fb8ba61bea747cb6f253a2d62559c51115653a2654e8517154d36ee8ca84a120b52be610c88ff1b752b8e4dc8ae315f2209c57a4b0d961a29045d9836515f9291e1af8365148d2c36586836106be283a586ca2b06d62b6a1b3ce8906ce0d8c3878b0c86cf2bcc1b38c1a9d132b4c3878baa974b125465d918e946f19eca4191e2923752e448d413f827e0d561aa8a2b069628da1aac35506c22e9206cc0d914953a0e567801713a532be00b86ec91d72c2494e8af291cf04bc10d48e391c6239c1a588ea839700840e58cae99071ddc37546a59ede10e47bd4221844252b4a7586a515d5145e2898517190536ee4828dba9bcb08a451d4d7f9afe3c742158f209aff10e42168f94953b4f4454e4d2b825a0e1254ed6110a0e142454e4cb18d5e3862510d3f9144252fc5b34c9b88fe005a088c9050711040608881010435323664d8388970f0b3420147b18f6208d44b38987249d032e02480ca96a724846bf871d07112d461b3870f16cd2cd61c78304931302e405e802a924f2dd45bf48db875626241d147d58e8a4e1a387c35f06da275a231c36b2539118694e8b8c86e34a7450f42e1a13a1f54887828721c10ad63a4892684c7023410a4219856a19941b886590cb604543258103021e044c329846308c2086417082b50e1e098c0b7957f131a4a440ee83ab07421cbe271853084c71cbc131470f91b613141ed870f077205bc836957f11e71bcc68a87d78a4a3922387c70f271a37e437586ad04fa23cc3eb932106a62d42479d4ff16722d3c21c8e7686e3196432d81150c96040c089846104320b8415a83710ccb2af49908ac886e319941b8826311e65034598c4d11f0523ce79a947b099e37e43ac466591b623cc35886f30dd61c7c33683ab0746488c33248f396621c3e4798f351bca34ac13e8b050e3e0e549ce870e96634e3464648db8dde37d4942938d0d623792412c8db075518d6192863505160a1465847e182822d72397d08d16ce0d4c5a94635864a332c1438da4883b42e48b982951eed0dc61b88b6706d628821b8c36d06e228621ffc291050a3d4a1edcb5926422dba10cc41d0eea08641ff86530c960e841db87030a622e641ed84e38d76131a23bc32508ed0ffe10c841d0eea118432981130c9619641d083b70e0614c41ed86bb0e5d0f6e1bc8bff0e55086620e8775056a0b841198461073e08641c0837908c6040c3258659131a37541ed8779281a138a1edc1c524aa0d241c0837902de3a0c31a8ac9171a2de45b78b89170e16c41ff83db233518d694e8b5909e62d8210cc46106920b8415a86350fc20dd40d184c508c6043c895882504311f8631a841d04661dd417083770206192c37987010dfa19961dc84c902f6086c0df9457070a1de4a068b948c6b107411982b507e618d41bb8113021e040c74481af03ba015c10d463587721ac40dc8665116a1c7c34a890519ed107620e83aa84c71f845b18b3515922d445c682630b6218d23f0d29d16962d9c55e87e116613a2e0ef8a9884332dbc59a8ac916a22de410c8b88883b10741d18235021e040c2918e89831e383a742c5991a6d3a0ea0693e707d51076231841d0701376e50c807715792d7e54483a2883b0eac119841d0206376c2644825a53a1f5e5af8b4b166220945ad441d8466044c15a8461021e040c32586591bb61ddc74183a306ee488c379841d0fae40044bf4e838e921d54397c72f1f0539e63bb86490da2150a3ebcb63143e2e1c5a18b7f044e1f5a5bacb75291939de879828f1edd07360e684e89ce3082405381769cd70ee40bb802b043604bc1a34e67891a2e526edc3a31bb60dda340d36b0d0139965078afd06aa2bb272dc395074e07149354e5798264c846244a738a12141c5394aa592ee314462484fd153525de552897694db395c535850514d9395e28494d68d8b0dbc36242b58ca60ad2727c03f1f4938fe9a48e3f06be0d9c5224e3f9c7e275a35bc6b70b45391687990b105124562721c28d0526421271fc37106da2892478c8f11f75121624291ec9c7b445c7f082bd216138ee310955c9c7324842a14aef876e086a42ecaef10b929c626294c494d301243544a6794e2299c1ab8a689bbf0afc1618fda9b4705dc3f2837e9ac742247a04d4f8a8a) (q (ReplayFast.packedGroup 6 0x164a56acd910af64eba568c05703664bac15d841c9447288c78b47b18b2e1ec47df470f8e1e2d4459d4a3387420eac1578e8285630ac416f4a239fd60a547dd428ba9fe0a2c73b86a508720a3c87e46358c6a2b22508cf63043503a6074932a87ff0ffca924a0d83ce0322505d47b07d638442ce8344936302c405789b0940f18ac45c4a019aaa47223fec21925a2032422e83ee883b10746f082930ff927fe22e8c6893ab32f47a148b981d60b7a145c8b91e260a5c1458fd093a70b7c17149b79cee45624dac43f018d26be1688e0a8d7b0e242cc86bc934315f449749599f92256485049198ad215bc8bc4909806a00fc79348c9a2423d6c14790ec91733fac78b828f1f9921be22182a482170124660815701fa042c091484b85da212c17148558e52516a425c10305bd1a461b28d948d171a4429d868a8ffb0a447cd47838bda31223b0d28519861bc437986ad1242510415788b08e670abc171463d98c63e4a31bc2d529b118d6561850914c50d665198359144a0d4c511435986d60d645d043ff87fe22e2299cf3b1efa0c5418f8f6715b23c9a277d54b217d0f0e338945681e31b5436483c280af015c50983df00ae03c4254cce7270d05a62f38f3b123a0b0c4578f1680af05a402b83de894f1abc6fa405780ae05a425382190f0e3dda253c0f10af605a42de85951eee45841fb915680af03c40b4805707bf3ddc3c1917280af4e3436486d50af6015c85c89ad07a60f7c8ba864f1f1d0f7e16182bf1fd222bc88f43c387be1d144a6436587760b8a0b4c0f102d24e341e183650eee129c79a8cc3250a1bcc8e48f82894f0d9447f84a70cda0b344a644a78d9218d429943c3a71a08641b2c3c307fe0a4414983651f350f0e7a182970516438484583658af624ba0b4c36501e24e340b48ab715b627fc4da80731e860f0c6619285094e1ddc379940a894f01cc56e876d1d7a0b0c15e8f9d19b63d821e1c073156e4e347a180570af61b5436489ad0cb20e2456e8f8f0eda3e741618ebc82d30d9447f80f10786330c94289fd0c7a283c4d0816914221ddc3798f9282d308b49428cc30cfe566c426884b109e20e443788750c6e285470c869519ee1a8c3578921141228045059345094e05a42548919140e11c41ec84ef141918de31b88988c7b4a14661867f20320d8457e88c918c61ccc3bb86f2878703c41b286c911fe015c1e185b5193615ec02b89090d3d0f0e2bd8057275e083c7b883d286cb08641b28ab715b627fc56e82290eda524c427885510ea1ff431e8cc3250a0f0c5708cf728150f0e1e18ad08c7b086456e85a50c7218f42f6861315a6117c56a436581e20d944fe8761141e4c845014761a50a330c33f836115fa1d84464ccf718c51d861b0821904521cce57f8b03292617ac425951110de18de399876086cb015c36486d5043215ec9d78389041e3dc2078c3650c6e03c407d825b083a4b1ca9240f19eee45dc46480f122ea194c07d825b217245dc02b8f53063e51e482681271bae3fa415e911f023a27541c5872705aa1dc2078cf77119203ec12d90b905863fa4087922d209a0c7c4eb8adb13fe03c44da48c98f0e2b3410c8a750b8245ca31bca1306cb364437789d30c6e0d948bb8f770dde057c85c8d91283a56648ba8719119208643bb87870de60afc161911f1fd23704a3c89a5135d232607d85bd0b2e54945948b27247a2c0a30cc7191ef50d9637789d31b2218dc30c941d13fa1bbc0af959906ca26bc46489a51f3e1c64518836b177126be56d89b515c227fc3b180731d7a3d0c1618f9c86cb5074acc861913fa1bbc0af91b3136e092c1b28f4321ca1c6403a89ae936f1bbca0e89d305da14cc3588c63136e39949228a028c6f193c2c94619a83a36444fe89d30dde08642c995991b221bbc4e982190b26057c31b8ef1119218641b58bb90bd62ed2778cadb26422b4231bc6ef02be169431b91b2917322e47a1463784320eac1d1863706ca0d7c52385eb148518de10c8ef1017e117c7e1863707161ea41a08c628b273b742bc86070b7a164c5de4637942a28445078a07140617ac11786130c6d3d763bb82ec9ea717047ae9172942f04ac18449fd942e3d4c4fe4fbf8cb20bb2778d3fb1de10b96a7e83c129de325a171c2e304320b9278dd0111e360c4c18f91149c63401c71891ae9d8f155c7634fb9a7b22c927d5c60105d92c5e3608b168d331a645534fa987260e8a4fac143028227d27d2c32f071a086a7d0c71f0b9939ae3588e6a8e8f1d543a386e891cf07940ef821a825704ac4734f978c3a168a5d2c12302b5223e44784a117493e5635886e89ea33d445014dbd8a8a15446de4f9394020d2c5014f1f9e1a0c6462f4f1ba1264282776d1c31e3e10a47f24ec39d863c6a631c3651dd9317e62f8c63086610e482b4f8f8afe225438e86069ebf09e42804f4f9e9e3d7a7c6cad1253a2b6a7b8c71f0d3d3d9651b8b949ec726746954a179676285c1b58ab69ebf289c1b58baa95df53c4338812f825e04ac57783049ebb275c2d895869eab176c2114f5386ca0d7c50c4a3386ca0d7c1a68a329ea34a745074f158ee61baa75ad2691e2a3ad27a7c36506be28ea605d4c30e89176e2ed8c0a9e9b075c9d64e09933e38243794e618bb6177c5cc49fda58227f2509ce3f142639847a5c36f297d39867308b009e83) (ReplayFast.packedGroup 6 0x27340568a7c9b7b278c0558a9a9b6f2a746cfd0db18b12c4e55f89b11671299e32981690432299c024939f16260254665c07b17470d945a34a6782d226446c581690cb2086453380c917461c446db84270c5e53246508d9f2182311c11d8b4f187e1ee443385f10b8a1e041c58cca9b3f0864064845d0eea4b443fe8c4b0a9e1c0c3c04a6782d226445338d8b85c6192c16f4a67974608640b480c908ba36dc96886590cb638846c58a670fba4b0a533ca670a1e554a6c5c23b115e312a5d1c65904b23cd220fc21b1a92027c20f435793ae2ebc1ab8ba29aab11541774d339f4246a2566cabd159a0d8c55b47c38f8617d2673d41b2a45332e961885c99831f9494c466b813a19aa128c5f52456094265ec0132431326e06080bb0fc9321ea3d84c6990b0644599c753273d25065a7843b19c924961f583ed0a9e2cca11dc23b124a2502631c90918763df41fd917a9877127438c82c48c2b12b4442416982d2196402b87770c2905a625c816886ab4c841aa4b29969e21cc15f90c082d3196402b877702d218561a086150d6205cc375945d071e192c379461d8c3614c20b4c169271a30ea0b4c65302d114ce38f855c82d3086402b86591e6a01ec30e87770c963d445948f8d0cca435403981690aba14ca30ecc63049d186e10c88ff0c3618746424c6399960fec73640d981b2305a2acc43f0ab1314e5b4929d171d30ee32c80570eee394a568c6ad15a126c64d88a6b015626ea5c8c43f0bb6492a5bec073140518f62e5863c96db110c0644b6b812a367a162c2c511052ca64dc929d13812ba66299045093a414a483d415120e1e02352c6a51e2d2b764e2929d139908ee8ac823b1edd10062e5840095b344841fd8f5a91b301cc46c405789a2015a56bc2111ce12b5604f821a94eb2c9c94e8b0294bf29d456a8a5f14812b561b4836118751ec63d88437086a3fb2565c70307412b168b590f7051e3dca558d17b21fe0a3c7be4a7994ee02b44e245a38b46362a53ac9d717660dbc5154a5f86c6297a444ca75086a222253ad15b085245b2025cc87009625ba162d21b058927e64fc915a818f026c063406d841601b2519c6590eb1282e8ac8f6f052a42c24ffcf7b21fa0a3c8bc4889885e454a3d8d15b08763f823b0c341097118f62b8928b04ad13663a6848689730d6431e940a883729d456685af17210ffe53c8b6d09fa2daa158d17907f63dea109c4b918e908168948a0a80f7015c10283ff25220ac403d87210e4e05c411a821324ee106a03dc2b10426015c1ff821900f64a44abc817107e23e0a1ffc3ff05d9106e7428f8287ff194c158c41b05da015c10283ff0426106c26c91c10f6249dc0d992eb03ce27fc94286ef1652330c0a9823105c6212c4448c2f16fa0ac41d18e190d2a1ab4741468395d22bdc1a58ad689b3084c26c8cc30dde015c3d8868325220b8c44483a107561dcc34a87608d07106c17644d988360ffc02b82ed252205bc26c8ac9159a2b2c55e8ab906ae48f226cc05708360bb40d992eb09b2043c7e144d985c60b2c011805708360bb4948816f03664bac26c8ad48c9330bc1d045938d361c7c699838889b31ec40d984d9013208d4558441b8426015c10287b107fe06cc93b821911fe164c324861f146608c457d8153122a4bac34186ef1bea1ab422e8d3708b6029420d8fc3002e298e5ba8ac8946728cc02b81b325d619242c983ff1f86117453146498b260864109805707fe06cc34186ef19864a143bb8df525ce1bcc357864900ae06cc2c9821911fe28cc1188153122a0294222846694671a0c1098df50d5a330c377821911fe0b8ca018a328d07164c10c8057040a1ec41ff81b324ee2b648e08afb25d62b747e18ac9159a26cc5618ab9158a2adc11683510d063f0256ec05703664bac1ff91c10b26084c4d782e310ba0b2c7098f7722e642e487c91750aca00cc2c580531a892b6602b81b325d62b642c983ff1f86199256cc05703664bac17182d10b26015c1ff9433258627fe4ff8ad590ba384a4ffcac9159a2af4a878ab88c933f0c413459380ae06cc0f3805703661ec410c84d90426032432582e313fe0b7a109c21300ae08142c942138426196415d805705da4f4c03d95a50c91298e5648a630a1a2afa290c10f1f7d084e10982450cb20aec02b82050f6206cc93b8fbf00f608d42908ad515b2318c48780a508b62b72631c2bb18c615eca0e8c69ab320eaa631c05724ee08147df823504262b6432c82bb15aa3b743d882451242318c22f845b1a5a4a2491187730755318e32c820f1f7e015c948816b0426318c944947125264fa2631c65900ae06cc7df87b1046a01ec102852115b92e86222846e8427196402b817125220bb2102c205042606d25a8c27705c5209e5648ab9158a26cc4138ac095a31d243558af889b309140248099282a1f9426c47b184064ada1ffcad106ca015c0d983ff0dde4a149738f350f622ca693b91c1046206d430b8dbd28811ec617183ff00ae06cc56886ef25ce3cd4168928519860d9493b87b105da4f4c03d91c51e6e0e743b983a68f630b8c1ff805703662b4437792e71e6a0b449428cc324ee1ddc37991c5073a0e821ffc05706ca49dc3d883fe95bb111423246498c92086456a884a87ff015c0d9928107fd192617182ed1b9a192416f4ad98b2a34da2c9c64f0c82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43044398ce5169e3c4c1314f19a18221cc15e8ce49e2708ec860831b0be13c3e03585a108be0fba744c21908be111476e8fd48ac70c542b14e2b9c0a0b7c50394c49bbf325c7fb84352015325e21d8437232d294e5a785f10ada27565a78ce526f221ca4afc7490e7e3e3a45dc9a7115a0fe40ed464985c619244124709857a0afc4af45678ace439c2b690e88acf15ac2b3856521d509367448709049a4382384c9d5062a3da41fc9140874b4fa494482b90e12139a126c3152291047e78782190b820d24077853514a6379c45d811f071a43bc4619541074a1c449bc824d0ada264a529ca53176514d62d885af192d088629a822129de558a29ac2212aa24a747618535160108865928a6f15fa2c8c2d582209baf4a747dc49a7a26638ac6ef913291773e8c798831f1e89229e45d89a68a6b14d4a83884d15d6221c45349df9176375c11289de980b07048df8c051ea9375e45d89a7148122fe2a7827927ce0ae445f4cc79f0e3dfc2198f18829738a40a549d18956223a4d3c22d134d04d647f802b026a030a181c30313a12dd65ba8511171d31f604a80ec98cb1d3435e4bd993323e3235cc6b90f9d01b60278e0f03d201b44a24a35946a28f25e9c49522a92f16293852b0a5a3192539ca731bae2c9a4eec6212a711a5e78989d68c0b18145e98be30a222efa302c6051776141c5e246058a0a142c5ec437d823612541be45b78d2e181436b86cb112913ce279850b18f904d6491813486bb16dc663400b885e002a178c35d13b9083610682f092574d4449544858c523d7a0e4c1c9090938e632c92049abb10f46ae49bf814626fa54fc247153d09b618b826c9a3f109c68f46b38ee61aca15ac7510569331e3bb8e388e171c94385400b8926002a49cc04912710bc60ff82f0925b15fc4964acd959a331a6ffc63f0e024e844b5435d86de0d725d3c08d1bfe2e9c1544c81940e0ba2589c63707112a968dd915c8c5b0b54316491992322a94589437186e228625cfcc2d253a320256ac2db05d122e645c8ad5173d3d4602482a302b5325e64b929d18791d563a087549e87282c21b8a229e47335c7654f1395020dbc4f840a78382029a2cdd1c923c2166a75ed45703d13a268cf8f9e9803078c0ee84da918b300446290cd0ace4322508c4af095a2842741c131005539de198838f07110c0e1db83029ce30184a94459d8b3a4e024dbc741136e4e52495c8ff0f1624aa539ca73079d2abe243902892ef00d401f8f228d3325dc55786989cdb08241c683469c17251c0ad8177024e0d1a6fdc32f06620e64477821a8b37503413d859b00c6116a69ecd3d071124d607289348ac70a7c2ba82570ac6035a0fac1f506f137866fd82569b7345142168fde928f00444a34d3d88ee18b2344c5750d12095a60ac58b1a892b36566850509e230521ccc21b0732285a665c177068d321e25584d8980323142ba856b2331246648c8c00954b0a545524c638e9a4a5a589d1ad1625300686290cc962746342499198954b3e647c084931f111a664bb869915492bb67028f8295c721dc8fc8378959b48bc60b4aaf954a13e42898aae958b2bd41148ddc95632bb45078b2315fa058c13344e9838a13a2514ce892c2127fe5d7929d17a526de3a48751191926c6350830702d606ba4c9cf4921d20a3c8484919893a124486f47558e921d443aa8c8c9173175c4c9412f825e0c1a413ca0723924782387c70f1599186e2ef924c8bff275c514836f175917ee2a2854f0aa239246e943dfa4da3e1c21d8f188097086447f83df0eee1964025861b0bfe17ec3948b488c370f7c32c804b0eee1e8c1ef86590096186c1b2853300f51e8e88686ea85170774956404b80960e8a0b4c45d07d5012e329865907be012c30d853100f60edc299910c8097209c32c83df0eee05a403d84c5076e0a2c35f817f043223fc1d581d30462070c233861f05c622e4075838b07260abc2918ccb0aba3a145a4816b0b0a352402585f1188e0c743d148278cb20f7c3bb83ab08ba070c0b4823100f613141db828b04d6086432588271b7217c44d886831c4224643428ada93633cd412c92eb03d1209e1db938d0e8a157479a869f0726209c2a283eb16511e8e6728b4f188e17c401b856d093626c40a491f30f462014440889b281244f24d8d537259e128c8be4919a6422b8a2f8cf912346460c1fc91988517194c0b483df00f6131458986590eee0d94975938d255a2c1414582311d0a08ea145cb130cb20f7c0b4807b271a4bac2628ac504320a2c332823b167230044d8428b8cb20f7c56286bf0c5e26dc4ff828b156224644848c6307ae201440183ab10c6219c38886870a8217c2631c4a31e4e0fec8274c0188ba37e2589cac50cb23cd486a943f16720b0c3324ac5958a079c0b48ac504620f7c32c807b098a0d943bb92ad1322362c11d88af1d092b160b483df0cb201ec262821901924b4422e83ed04750f7e0b483df158a054c0a881dd1996299e07182e286af299c1ab836306963002562c16907be08c45f64a6786ae2fbc1a88c2c87bf194c03d8c8707bd23262638f8287bf217432c83ab14ce0f7c3d8864b21aa2ce43178b131e6a26dc9c68ab125d6318c8868ccf0b9214c4464928915890f7e32c845d07560f7c325823b0eea0d941d087031a7a14c2589c2191625375e28a8a6e9b9b) (ReplayFast.packedGroup 6 0xcfc7739342883736a416f411f8ae22f5c75c40a186ca044c08f80a100f5098e3778e190d3d08866da8de7052a0a3c8408992823f044c050811f0432040c2e093d3046a083c4d8815f0dc61b4436e83490c4e063c8db8a6904365694110845f251a16945e8884b0c823d4c131841a8c4f20ec4cc8c75205227fa110cedd0b821194ab786271025047e4778103021e028411a82190c92063c10d811f27a646dc11048b18b320fc2110c2e307420eac5e883950ee633b4458884b1822152a08fc103046a043c4778649031e086c09180a1043208841bc8e2923f21aec51b81f50f5211f4787811f1f123fcc1ed4221831e0b8c1a480a1044205748db80111f0638147b846498692028411a883b035e49fc027816f04420eac32488b51361088610c822115da3a6a477c0a1046a4bac93f883b04b6151469b8f828c4f114c6858f6310ed0bee17d93868b6f35fc66341b78dae1b2c44a81b70b6e189c38e855c918b113c1af481388b60d7e05188c511dd0d36409835f069a2fba45cd1290475215694e8be28c6b023cac945359d8614d46eb4397988e339401b8a528143044c050439396324c8457b438d99a20f72131ced7253a0e5a050c10f014106b60e79288823f0b8c1d583a106f21c9c390838d0cfa4d92050c1ad04c6040c10c80a104c606b41c985d920764d8c08f823517da1b3c3208bbc872706b4131810304320e4c050c6350d9e1b841b282e31dba2d1c16a80a113360e2231ac2190b810e4e0d68263023e08d45f686db0dc20eac3958393074106b6131810306ca21540d68bc9168d06b608f823504c655fc95688550432040c0d6863512ea013c0978648835b098c17182d5023e08d40d681712afe26bc42a82190bb20d94122845f1c222fb42808b070c060eaa42ac855271a22e242ac85506ca098c08188b912262d1c05086371e3a1572489c36510aa08d445c8263048a047cabf81ad135e3cd448c845f009e244c0528ff314d62c242878f65161d246613189af098a38441b2824505c60b542ae85010bc2005c1d548b990aa047c5828c6890ab0d941318103023e08d45f68bd1168d18d62c08d688787028c210427f84c20c9444a8d3c84c70864131827f053f1b6c2e0427f84c6086413f885506ca1b5c3658d7884ff098c1b28103023e09fc9738b471f120f0c14f845f0c6a249c54e8b7516dd18d631a92e7023e03bc3888b4f0476339486088b905260a4421c8f84853f0f0c9738f89194208640778465084e3d7c5a7823b19ca21cc860808d0b960a7c149821505220c3454b8f6b0706519a45ccca113a90f0e9738f890786131470288b887874b9c7c484c70c6a3cd48e483c307b922e679a863484ff098c08f810304fd1aa69c6804e84ff08d466a426386ca040c5e78b470432098c13f85c1125e1aa445c48c589ca108a45cc3652566396c41b46a9843217041b28103168e08d409192b3106e1c0438181d100221aa220dca7d16c62e2c4f58b7884ff098c10c841b04fe182c7878427179e392c08f80ef1172231467288731e264304046829f1bc202d245cc2630432106c13f860b1e1e2f3c7258f1884ff2f3c20d8e4b04c60d9408f827f098a1dcc4988e0518c63c64332891914f509fe5e7841b1c96098c1b28103168e064408f82350432131c744845f04fe0b8c8f088b909c22e54798427f898e09fc2588bbc9d13131c121836508ca180c2fe87551a7b1c9c3908bbd05b234f220dc3ab04c60d940818bcf168e047c975841b14c71dcc3d1441b8b0a131c20d83dd130e090c23e827f0b42232c2f2856106020e8220dc21901de47247c4841a84c70d940818bcf168e047c10c8f8f1efe098c94085c11dba1b3c37084c52076298c22f8e891e8e2a7464c4e8988be4a048db93a7287a342c7aa8f531fe62afa531c21908ca4e9c7444263823e3e3c7bf8bcf0432098c975860b1e6a3e245314263823e3e3c7bf83650206098c5e74f89915a09c41fd89a684c7117c5a38235043203bc97591b70d523cd400882632af20fbc7c44263884e098c1f7854f088a4e9c9764f8fa8f609ac2634f899e323c4c55b4f7f979e46dc975811f04320b8c4258a071c063dfc49886410d813e061af834d16953dfe2e08f308c4b223c3124bcf823e08d45f6810304320b8c1658023179e0eac2ab8549041e3c420f6c54503d92756860829f13a93d9648b853299ab55fc9568aef10492f3eabf92ad025e209253dcb7f26422d724c3cf6507b90e5e2848a76861702840958397061519f616c8cd4823f065c171898707560e841ca838d023e096c9c693250a92520c0d1910d2b32223c0fa95231e1e11f4312cff31cad047e0cb82e3130e0e840e7838d072a0eac1658023046a040c1b28219023e131436986e517321b7c3d687cf2ade1894395867d179e119208fc1a3032e0b8c4c383a1039e0eac1c6839517a238e4081834904320de49b282d9066a23bc3928f7f023e117c34c411f87560e841ca82e305b20de419a88ef0e4a0d945de81cf071a2f441a48219225211942138a7b1f02047a53dca7b1f193e1ea728a909f034a745474f7f973e27fca7d93da9ee30fc4715854f27ce0e5c15c4f69886a46927b0cd810e32459a64bcb43253a2cea20dc41b19ca325c1314f5fa1823394a2588729ea722b413883f703b53d1614291049e6308ec78c89e684c7)) (q (ReplayFast.packedGroup 6 0xafc2e591b90f6a477442982a9228a022421f80cb0fbe410a150d13b00ce0b4488a82cb0f1a3db402f8b9d0542453a5cec54f229a044c32782ec8f1b153c8a6806705b23934037807b057620dc05a914f0c9e0ca205ac54f229a10ec05a427d833a09f22a7cc110b7e42bc2b5806705a2445416b82cb1c9a153c15f83270f1a3f7c72f843b23ba1ed44328eb90b5e34fa3c6c05f0486010c42381071ab6064c0d28aad026a3a0c10d43278a9e017c03382d1222a0b2c193454f981e453a193d13b054348742df90af008601147ef9043063221fa033c067229a0a8497b8067229a090ca06914307f23db499793f70a8a153c6e981ab22950bd63588f1485433db4a068b9c84fb01b4642406780ce0a847ef4067a656019c9988f6d0b2e09f472680b5084e10ec8a7864f259a3bac17a40b5864e16fc8578c4d229e0b0c01982d118c644543e591dd011a1e443da80b500ea3ae2193c3270b7e42bc626914f006603bc2df90af058631a405a878d23ba0b8c631c2cb05a2318a634c08f011a45144b69114989b165c32795269403011c90e45bfa27e16fc8a18c4d07ee3db22dfcc4d1eda16fc500913f00960fec8a6857d2aed31962ca91d4940316fc5004c4d989a4c1c8a64c4d808e313489f4c639cbe4452626c1132a2a0fd48a14c2d8432182a2dfd1fb1eda30b48a6913f07ee450c2df914a985b47ec608cf6d07f644fa2dfc57d0b2a16fa556caad24bd303e089946c841b076402d800f041a078426d4c0ba51e410a051c0a31af92fb60f28d5511cd2f8e02192bb240e041438b419f80864aec0cf80950cae497a5ebd22d03ce066c0c78b32979f10fc06448fb871215749c788fa8d074bdc02544cb8702132a1a6c34d0d052abea4d8aae8997284c26580fa937701cc4dd4bc99d7a0a8c1844a4593ae30b40a08a44973f153c2a3938f14a92c4e3c08b12970f56ac21a842f20ad2e0e295852918992dde4df8b9103d12dd602181090e2d02869c780a0962f15e46d64b139b8607a2587c0dd0435210642083d6952300e4a17848e922701140d84747849e51b2109c21304350bbe15e912081632d8c60b80b11521093e036824f0afe15e41dc838106ee3b4c2a58cf70755093ea3686530e8e182c22f8b0700da03bc2bc8545049e044c119891305de3e0a489c2090416236a3a3d46d00da15fc2bc87270e8e23bc7ca838091df01b41bb4747a8da0ee6089807a849f16042bf85790772093c3a393632b2a28bc1bd88ef12252c1e087946c95db281c236441b8416070c20d475b831a1d6a569cdfb025d2ac60898a97808e5452547d21527d24eca544c21911fe1b445c38543074529f6036846e94ef098419282431e5529ce3268da682fb1bcc0be4a6b8c560ba2534c2190109294e03682ec8ca31d8c529865094bb213c0fb931294a707dc9de43c186d60f021b7c22500e61dac1b793b9264528ae2eb90ca8df71bec58347afa1621ebc7f04a25a76a2c4a4f5cf4f15e628141b08ad28557172c15547618ec2284a4eac5d708e926de76c8e4e936326c460b8227149526c61178de493331dcc4ae85fd195d249e5ef836114b9246660b8a4b06c22efa489c24f1a3a3694a8e8e0691df10dc68e4155809201b405f81549027204ca529192918f399455843cf94e60f3a45bd1cf01e5209e042807a902710dc21a90088fe315e456792748e9b165413a459d892225e2017c49f086a00ba29ac389066222da247c03923710d5e31587f1299a4f041cf8011004205743298d690e9a4d8c3f887210e4e194c6b487290bb2091429a8bbd1a36123c4ae888f102647842ce89b7098e003c8e98357133227fa409c5d9048a4f04a518019136e116a247c7f117924c3439387210bb24d8c1228535177a346c247895d18ca00848f093c08e9b18ac22f82e8891f1d34646848e8fe335cc22e811c8f5b119410c84668ecf0c5c770473785a24e2a363c1ab25ed0206009801b01011ade02d80ec8d5312ac35b467d97164a745b2444b889628ac1138bb28bc3178415b4649970216ac5c146278e6e50d229ac7270e4217f46464461951e3e1a225c229045e28921dfca7d264229da1cbc06d09a10a2e2308b66846b4c34abc84ec81bb12bc63a40db8e56443458b40a1a422267c395406d86ca02843248113051601ec050821900da0f4414580db046a07bc74840db8142036c06e890f26690a2e03680a104321704373828b02062d1c6924197a5c2253436a8c0a80db044c087819700da040c03d80a1046a07be0c78626832f02840368153046a040c434406d81423a44050806d255a3492036c06d098a028411a821901de0d241ba86df22562a240f4820b038253743d68197084e117c1d18711111e27fc5ed93251bf256649da8396832f0b8c37286d308ca3d54ab78c0f104d01b611a806d262a06ba036c23517da065c050823502060b8c43d821b11b60de40df86a9098e01b4a2e87250e3e19f43bc406d86f21aec10c8349014214d422f82e3118e08d41a48eb5173e4f6c76594ef0d8e0efc6148c1f0ece184c43c93cb0fe22f340f7844b264a1c9c13f83d900d91aa60cb82350206086c1bc88db05c6231c05081bf0382086426384650d7655bc5de88b523c20f9c01586a90432204a45ac1c5037e46fc5bb85571ccd204e7f98abb1d6a395a324ccff05c5189e0ee821a867f) (q (ReplayFast.packedGroup 6 0x64e2bc9579122616e2078c4d32a09039e0a5848a80f308c403683b70386039c0e582e100f206bc43d81b109b61b4452988ff0a86187c310920701d901e617080e7039601b447f8079036639e4529407981ce0b840e5821100f208c48b781c300da064c979941d1b2203c41ce82df0d8635c2078c0e700f2064c6c882e100da23fc176873306b901e617081cb0462039c36e81b1036645bc108857b03860edc03688ff15de0e7c03c8e2d0d3e1c1c078820f240e188415b42e181ce08c40e5916f02d606c40d986ef250a0844170838700da23fc0218c9b1e110b860e1893682d708c40e581c303d205ac036823103860edc681416d85a60b8a0b5c39f01ce072cb03816b02da4cd4118916f03860b84a788327073a1d2c716828113a50c9e17080e70462072c8b7960702da0edc716828105c60b5419393b517fd0b8603682ed01ce3b4c2da84ff039608c48b781c3076e1ddc30b82e08b6b039c0e585b52c0d13fe07381cb2c0e13fc2dac2591c1d13fe07381cb266a08c41db806d0b6a152c27f8f5d0fbd13fe07385b51da6072c118916f03860e744d784fe8b6b039c0e5823122de581c0b594f1073e13fc71692b089ff294c07381cb266a0b8c31082df064e0d245ec8777076e1b3451241cb832e054c0a8818f14ce21ea0cbc15302a2039c0e183b7046201b447f8467003222843ad819704d61ac499886c30de1065e1db81c31142195c11880e702a2054c233806d11fe24d400c875b0b6a0e7c30e81cb283a13fc0cb41cb83963a5433886750d861bb2450c0e700f5187637792852506072a2dac231076e070c073815102a6119c04c809d114201ea233c06d11fe13d448a40e781ce01b447f85b502a2070c1db8b4702a624d423345b581ce070c1db87ad0b6a038441145b584620edc0e180e70f5a16d455480e5243e07a22dac0e700da11bc025929902da039c036846f046255fc14087770b6a1ab496a861d1c5924de577839c92271b843678d7681cf039c22e8a5281cf070c1db80e702a2054c5338b4689b30a3414990868793390c722413583b60fd413840e780da11b448981c3076e08c447f81e90c7e030405d8c9b088621ec5f18777098a0edc03689910da61b9c36f825907921614171862101ce33c426c838f0269244e0e183b7046201b447f843f1a8607a40d0815102a62d1c0718935013e03b42368063009521b62d78af690a70b54ab247f180da0e0237dc06d04321bec50147df8a4a2b4a3c6c039057a51423a6ccc316a51c163a594bc8df72bfc5628afc8c5b19644d0460d8ed60db459745bfa50a330c79b459785a20b8a29bc27d0215122616f896f0406084448943578baa1832193c02100220ab44b7414f85220c640a742738dba1702065c5c1258e012a05ac57500660c6c148825480cf044ca8a40538b7e42bc03390f100a60a248a682870169014e2df90af1c9a165c3de8807227e014c213897901963db41fd83f7229a452c8a1865904e60c9c2489146864f16540948d97095612242a487052bfa114c1d842738b2e1ef440385bf215e44fc029842712f2127c82140cb8b2e1ef440385bf215e44fc029842712f2032c8a683f52296450c030849f1815032e08985970f7a201c2df90af227e014c21389790cb24bdc2e0820f0102452c1f084c5252614da029d13f0b7e42bc029914f0ae2165c3de879104e603bc089810f1eda3f7c1fb82c30876450c065944b285a4452139c5bf215e44fc0208053229e15c42cb87b910ce1ef43c887b523be09cc7ef82c319e645141938f6d06ae450c1fa914d0cb20eb21abc5970f6a477c1398fdf0b7e42bc89f80410f7a1e443dc886700a6453c161857119e6451421d942d089a4454234862f24610c9e1fd83f7229a450c32c8c0c84e716fc857913f0082014c8a785970f7a201c139800f008601247b69043064e451424f9484864f44fc1fd83f7229a1d348a14273a27e16fc8578053229e15c42cb87b910ce1ed48ef8f09222a0afc0639145085617cca24862f088e11a2029c65300ce014c7ef810f064d014e89f827301de014a139c62d229a1bec7b685bf215e0d5c88a82bd0152165c3de879107ee032c8a18d5d00321d32029c06721e244fc1ab91150b7e42bc316914d0df63db402982730596371a37dc6530b2e1ed43e0806721e2044c4c191432bb2373a316c5970f7a201c31643578b2e1ef44038357229a18b68a585bf215e15dc64583fb093e3db41fa8c0b00c2450a1abc5d9048a194c2df90af1c9a15e481d8a73084e10f44bc8dff0922127c8a39043255215441ab87f08b2f16fc85785970df645342df90af0f1a3f7c75c914f0af2196472682bd222a04743938721162d0d5e1ab862c8f1b1bec290914c864f110c1938c8108d51bee89f86fb1fbe043c2df90af07ea0fec8a1914b1eda0184a458c0b03561e3237dc6fb227e16fc85782c3229e0fec6078f6c8f1b22f489d46fb8b7e42bc2cbc8dd227d153e02281a129f10c9e4368b6d073e4f72150c043126d032e7ef85bf215e45146dc89a280cf153c8a68067016b258c7b6406780ce393412182d90a9e45342cb80cb0542453c05a8fdf23a2153c32c914c8543193c2bc86fb2599032e2a7914d0b2e019c168911505b20b2c72682a11fbe0c9c7b6807b0196453c32792cd065220da065c5bf215e44ec14880330ae2) (ReplayFast.packedGroup 6 0xd943b986b111fe1bcc23b82dd0e56005c31188b30271234e1b28773142e0e6483142f586ea0bd4454c3ab114f01e41d1470786ca23ca368c3650e0d07be3a48cb480e328ec0388af2802b0d940b68015114e0de41c081ef17a2263200ac3650b2e1b443718a89144a0bb4008806d002a23ba453c19b0701189e9e585ab0c4d217e2b58c148fdf53f48da8c548fdb0d941188aa28fd7074c3f58a4913ea289a3f5c13b027a2eea3f1c2c717d51f5659f8b430a1213c41df8ea516811f4622689248e2f0d9425587d08e2b0d9403681a70e2d1c4e15f8d3e8df30d943ea46a7893a062a347c3650c9a2e12306c365114d171e2d8860c8657075c18f87a50f261efc454814900e22762178c2f1146a2942136c66f1b2d0876255947683fb234c81241d580ea01dc4d4414d8afa3192045c4a3007e0f1c330811908721a3c44d80d1029a1c543898801100a08740ea87d910c625243b3940902c61be435387ed0fde1fac3f181fd10be0cac04585c704d9231e222845d28e106fe0df84e120ea46fa453c709243d22862c0887b8bae194c21e86088d1f15b4347910711351c260898aac89e713cc4bf40279e361c244ac8027058225822f7c5ef17cd21a628683be90a7006c009921c8f6710bc3d947df8c9611ba3d9c435230d1d3ea0989388c3b127c30e411f8ae2047a2eec5dd10a50836a09820c84fb504c13e45f3a8262f5a2f0c56f0be50f0611383c089e7141427943998e9e0e62062d4130189154ea0985528833178499c43b5a8260ed2150c109054103960728418864b229c4ef424f8432093a088c21911fe0984192877502211e5e02480c303c30784a09891e8217504c08542e5a36a0b9200ac0151c15185630a8d488d671c9469946798e021aca1ccc679073117eea098b328aab15542fd475d886a30ea00bc0172b311d6e1028e288de329749ab45d98bb2062c24a90048bb3124c2508fac87770eec811849521bd0eee24984a120350e5e301875d0b9a2662127c11326c60e5c03682e305aa01ec1bb83810d622ef4127811c872f0e5c3cb875b05c60b541dd86f1053609142f387730bb225741c486f50e06117c37d932114de2c8c5db8af08bb31ecc3ad877305c60eec66d85d91b4e434458282f500da176408981151b863a1425c823a8f671d6c17182d507761c845cc47978eb60b8c16882d50776336c08987b30e421e5a3d9c2e30f6625ac00892b502260b443f885c11e691ece66d82e307760b54168875b02261c0c3cb806d07020b8c66d83bb05aa0b443ad81130e061e5c2e093251e691e5e2ec8245106e2e6479a85811e211d6e1d586f180da1bc411985d9073e25ac4a38b128de317642f38b0b0de2182c6e1894b077608cc06f821b017e01b4089845f0f5255b4692813700da0ddc79a86fb2642231a378d3c30466176412293c126c6528c008801910d22512361cddd17590bbe17790ba8c5708c44a243af875e08c40f7461d8852035227dcf4521910d5e6db8a28831741dc830835720fa10d40c54469889a1eb20c5c469204618ac79990610fbe0fec83d857d0b7a16540c5446988d21d6c3158f3309f641841ab907d05860fec8d283f720f6419c30e859520d611344e883ea89f71f7c148829520a6481483d446988d241ac12490610c563ccc01a835720fa1f7c1fd83f720f6419c2ca861d1f6a1b0c27d82910b8216f498e90528d871f7c2ca938306ae41f48308d93057e40cc04c88af0c6e0ec42a392d90f02239c1c592d100a6355c132907089f717242b791b9234a1ed43dc91df10ce1ecc44784fb0956101422383ea8c3b0d5c83e862b1e6641842b78e3920a60a4408f44698c563ccc1ab907d20c21f7c30e907b07ee419c2ca847d089a40b423483eb050e10fc2558fb519760b0c8d2462b8de23ed408480430c5641ec36190608de31bc4811906106ae41f42b7811310f6047c3cb906a90f71bc4811862b20f60a4c99490528f2f0d5c83e86f120460b0c315907b20c246941fa888f20ce12ac2268e328a071134772435786ae1bc479990610fbe0fec1fb907b1306419a1abd46d20c2044c799887b28da043c7da81131e6603bc83090230aee1f7c6c98579125e41dc8168193050e0d5c213845f0bfa512c8198d950e42214c41b43578af21e5c75594b706ae0ec20c5c3f720cd047e219808f1d72062c2e4843305862a44281811e8fbf41843ef8f330cb221ee1fd907a8fbf1f7c030887a8fbf1f7c43dc87b20cd1f7e48990610432228483b89151de618bc3ef86f1204618ac74b82c30b924694835844d08fa3b941f686a919752456315907b0de2408c14990530d8e41da489d061043221ec833843711433ed4021951490f7418431583f520f51f7e329907c8eb7043c7da473380be4872383c837080601ea378d0610c5641ec02381130d8754541fa90668c5718ac8304675abea2082315c659022641dc17382cb0cb23b742e0820f0226481c04280811b2629f426292932bfe11b48f084510c5610f421f8aa9106e41f47da888f113620048ee8e5f133640ca063c043018d18761fd90608c2f1134a2f45b58aa2086447f8c4527ce14c418440dd8cde03722a1ce05140e544c71544ff813626d21dbc04b05cd0d7655291bb09264552193cd8b05d90b867528c34856f00ec65141cb893e053601f814d24de0f5a0d7c1a109a1)))) (q (q (ReplayFast.packedGroup 6 0x11a21acc0a31cfe3c2a0a6cebb01463c2c74f852d0a5605342138443087a353476a95c510320fd44068f050af2193449794871c0105360518f0b029a3c14089864d08dd05362158eba81470d640518dd1029a120a26bc43f1ded120e782848319f60fec74f448386b2028c5588dd086b33aec1ac8f0508570fd474f435981463744add8ebb06b233ec1fb8e9e86b33aec0518dd10a5a14ac0238113243a3a7cadc80511c023bec2c783e107c6202c40086a711350bde02387328147028c74f82f707ee3aea17bc2f71a9a0b0c05180330a5a0d6476a8ba923e2208403a95f486b3028c74f83fb1e0a165477d82f71a9a0b0c226847d07d6380425582871ed2124477442fd8856572217bc2f70a423c1217bce9f07f6028e67d811319f6028c74f842706b235341618efb0d8e0f8473a818b063239f2051c0a304de3c12051ccfb06b2353474f8439058607ec398852b01463ae417b82890526380473a805f05fa1b1c0c5804f06264c8c02989e124b2052a051c7b523be571476a83f51d763bec77b809f01450e662c4852d0a560a2402c91b909ae0f8a1acce9f06b23b541c6c043021213fa1acc043021214b4294852b0b9210ac2028819101a54544148ebb00a2017c1f1858f1c010d0e3a48399068509de039830126aa060a027c527182d0076089806d06b2120c2f7810f00da0e3423e801d1e9e4c947f9401d803a17bc171827904ee0e341f88233021e040c10c87a908fa029c480834900f64e0c10d81dd009d0e360818349071a01ea428cf191dfa3d4a241c5ef02060d2403d845f22520e36119806d09920e345ca8483038a23ca2f7c06d069251ec264807a8bd317a45a285ef17811fe62bf86450e4623ea17dc3d305f61a6a065c3e1019511661f8845910c11fb698a9606828b00f40a282568f332ad46f6830d12fa40f2112c06d11fe115403087ec801b00341f6418980e60894426884f0f4e1e640c481f70601171e11585c68f070034946446394ae580455343c190da0f0458c806d1412089c10c8b1b15be1fec42888d687830864436806d078229642318c7e878301b4436878307820dac9908a568f0708bc1138a56878321b4a7e87f910ea1fec42883c111ae3a9c630845f0f0655ca1e0c86d158608645c0876f00da28741e087fb10a2235c5bf4ad3865e247a567c937129521b60368a3f043230ac614822916ba2b3c60f861310da5462567c06d147e30a411482191856117c60985ed2926213c43a957315ed0bee17d87750df109ce32c827295971c7c1c44ac585b20ba2556cacb0e552aae68d8302951342d426a90b692b734444ad818b0626014a4adc31512b523c633593b489cb139473f86c7160e0f2421b84fb951223c21e4c3c91c89139621386c715521ec421384fb1552011c08992f70e2a481c0d08aab0a8e160c6ef828d1fe6108c8df84e109ca409c237923514512aae98c84fa9553041c384c8d1243d13ee363870915520f261e484fa95531c243638e44931f2aa455547098d8e1c240838427131d2aa6142829322212a26554828505263f42468c095012e2a22384c8d10e122aa421c8aaba1ce0a348474aa99f8a0a347db48d191a210e44784709850a0a4c7e8843922210d961b28708872f0d941cb4aa586ca2aaa06ec36501b92a8e1b28cfc95330d945d2446786ca119a544c3651af90ebe1b283ae8e9b0d943a6419386ca064a0cfc365033d29f61b28c008a6f0d9429b4a6786ca2fb2109c3650425028e1b280a28cd70d94335459386ca164a47dc36511f529761b28b7482030d9408045bf86ca16fa529c36517c529461b28b76944b0d94512453586ca14d2458c365116129261b28fa4836f0d940db430b86ca0c2a51ac3651ced289e1b28c0494230d945084a1786ca321a30ac3650c291f5e1b287d68a670d9429949f586ca2e42359c3650d65107e1b2841e8d7b0d9435e49df86ca35224e8c365142d26d61b28f5482570d9409549af86ca39824afc36512bd26a61b28c7491cf0d9447345db86ca176a4cdc3651e6d26661b28d7893230d94695497f86ca2ef24bdc365178d25ae1b28e8a8e170d94385496786ca34da4b0c3651a1125761b28aa892b30d94625494b86ca33b24a4c36517fd25161b28afa92730d94567493786ca259a492c36512f5247e1b28a988c8b0d9432242cf86ca0b3a33cc3650cf100361b2800c8b330d942cc490386ca240a0dcc365037115761b2855c912b0d9444a488586ca22121c2c365070921c61b28870906f0d9441b482386ca208a3b8c3650ee11d4e1b287528e8b0d943a2486186ca218232bc3650cad17361b285cc8a5f0d94297452586ca1492096c365025913d61b284f489b70d9426d447f86ca11fa201c365080524061b2890087a70d941e943b186ca0ec2091c36502450e261b2838884370d9410d491785b2557248ac36518f1244e1b28cea91e70d9458748d380c220a2353c49f0d4d22ce1868319207e40dc1fa90388e0f0fd40ed41c980424e3c34e81c90849188e1089500860308949ad4139808a207a088c2d905c5005e4548365002e1ac43948bbd0c820bd200bc16f04d641b41ba86b100da005c03c83011a2a0eac67b811125660bd2088c8ff0d2a245c088846c802f0d940b7826b20da0dd403683a307421dcc11888d30416018c00b874b0e0e1dc4040957e802f) (ReplayFast.packedGroup 6 0x28c25084931d1a35bc0e68e8680ff028c24e807e839b51842a7805d00b607820dfc1e70ab1034621f80c680ff191c04480a30caa00fc2fa8cf51dea0224051803f0bea187403f8eff024a37f4021852901a23adc24b8811101620c4400853923fe3b8c21384291d9e4bdc38a81bf1255034630e88ff0a52149cb0a829d00c2073463b407f8086028c01f85f511fe02241fa8ef51d6e018403f817f032a06ac0d387531ce600ac18e87d1022e3b8c06883b10d1d1956323861d0ece1a243c6804104b219523c6c089014617d41fa8d8f19ea3bd470a8eb68d1302240518eff0d1201042fa47678c3a191c3b392430cab02240518dcb1b7e354c659865528c251f441f80611b32202c24b8db08ecf022405180410bea363c67a85531de91a3e2148ece8d1309646e246478146187410a80891a8e329c21a849d1952572c303883f007e01044058d072b72343424b95d48c3b187408782150ecd187610a861d0146191c24e8035014617d62b985f48cab10d4ae54647842a02240878d468c3b043c691458f814615cc2c74607814615cc10a80891a8e17d621a858f9082572a297c43519e9053604d80990299147e4068496894712ac63942458112028c77a8d851d8a00fc251824185fa484ca424215814609142b682150a3e00ec21c83d7100a210c120451f8a3e3a0410a82450876149cafc95ef081e312228fc21501460914219852d2b7e2ea224bc52d0a56521a220c9ed085b323c9788b2084df10cc21c8e80842b028c24e8493094209bc10a8e8684df12747464215848a10ec05180a9042a022429585271cf60ec42558445189d085621d87190a5a14a42938d6f025208546d5842d0a3e20fc40591df04de2ea4740426f825209bc1f08cd2885b01340e9815c84df0154296852b07f20f8c749858f1bc6268432386550c29085621d8719058600e439d852d03e207ec295826f1d2638e472a831b241a2f843da87b90a7a150440588670d120f8c2fa800700aa1e7410a426f858600e42b683991bc60fe4669811328f909160448e9901123bd405185730112091475b826f1dc60ec42168ece876312ac2268bc484df028c24b95d11062201404842458076028c2b9808907ea3bfc1fb8cf50226091477184972ba220c440283d7084e09ba122c08907ee33d404480a30a52149c0488437093a2014421851b03a6075c2a78d8e848310ecae5416985861dfa0a6ce0d2bc23a02044c61d0882028c43e83b1029a348c0448d6f08625714410881d10321e4c4188843101a09040b48e87092657420b4c12902d239ec436852e8483091412088ff1c1a36ac077878c8a5f05a473d852f0c0e1a3a436c5791d260fe471b8cd28d1f04a424681691cf6158449485d3262e1a3c2a786779d26190e1fc8cd28c0f14b4295858707c6014402a928f19a514be29485270aae152433b886d19a606842a781d30a3e1c4430386430a5d21b62a4852d0a560fe402a8e9307c619342c787a9925e378a0b4cd97095605a42a885570a92157c1f584531272131a30ec3b1014615cc30e842d893a10b230ec441076202240a680a31a02127430e47678226329a30ec52d0a5214ac29384290c3a2004402880b23be20ac4218407080a574428c80070a7a34d438883e302d234a230ec42912f2392c6834441876205340518e8d0ae612742168d3a881b190ca5b43b1811221f40a680a31a5e3a046bd85290a4e024421b849d1002201441588432ba2146c75f81d307623a8c1fb8cdd0a9e1ea21d8c86d093a0244400882b2ba23afc3888ec502d3365c25585511d8e05a4713408990fa053405185290a4e02241d88e810946024421b840c8763028c0a6887d094202241d8881d080710c4ae243b18112210c29485270862570a044c3b10a5a14a46918d2f0806109c8ff88010fb2477caf08407080a344c04485c505720e0c1c587671a31100e20188050c39100e32988430946182c3888440876312842018d231a5e35042bc864d10de29cc75594b70baa0ec469d486f884e47fc400880523be210caf084411a261c4408e4403894214a429384031d023b24437842723fe1036206880490df21bca114403880615cc2164403811e14a42938e930806109caf4440d83ae579a201c64d0af214b4294942314e652dc38885c50baa23f420686bf0806207472a8863063a1a2a43ec5d7029a028c21e8a730ca6182c388887d1a8221b4749487d887a028c0a6887b169a194c43e8e7b07f20eb4669487d90fa235e1fa8d2890fb10f4329860b10df1c44436c5290a4e127404884372ab110b621695c524263aba3e8d5d10cbe20ac43e8ca48f5315cc01d83d71002477cae28ec48a4312ac3e84483890632cc14b8dc489070a4c1488cee829b043c0a644418a52149c2148518829b194c0a683598152179c43793dd0e7614a40f881fb0e62149cab88c8f24ce27b20a6c653088211ba051ce9f029a33ec0518f0b0ca60fdc1fd8ebb13063c120a6c0a31e163a7c0a683591ba2120c76a8521084e110c6a695c523be2004a47859d0d4e3ba4af58efa8a431ea46a68113029a148470280a31e16261478284831daa3a7c2168efb0ca602142628aba8a43120c76a8e9f0a4e380429087a91a9a10b458447a981463c2c08485ef8ca611ba290c3591ba205340518f0b051226147824483829a028c785842b887a)) (q (ReplayFast.packedGroup 6 0x13840728417081e2594147829d02ea1abc1e994ab008a3e0a14ec52712ca085403f93a50cae1d542bd8f8282eb149c62b807f0cfe07c43988174851f04dc03f867f03e21cc4293855d1746315c0bad4c114950366226844f036a085409b800900fe19fc0f887310a4e0a74072840f01b2130c3a486af1c2e315ca608a4b00da36f45b740d9836a149c4b28137042a0a3c190807f0cfe07c43988209040205c40ba84f523da292ca0f94c118ae1b7c06c823a853b11340da8215026e028c29481f103f207ec2938c5108be117420889ed191e0a74261817104ee296a14ec5290a4e31dc4c5807f0d5e1d54648857b0b56580a147c07f0cfe14a40f887310a4e12ecb0684bd129e1d2410484eb1922530452d42158a5214ac2938bc5189e103c64441b5814610dc00440e781ce01fc05194670ce2471412381b5001e004402282150d6209d434f87030ee633dc2ed844f120a435c48584212aca10f45a7427580fe15fc2bd8eff07f633d210ac6710b864e1c0f6857f04ea2d3a0dad467103e4f541cf80790d35039e03f92e700fe519c8e285290a56149c07393e9036a11345ca8c88836b14b4294852718cd039e03f80a3001210e410a9467070619c409382470076504451b84df081e1054147820309ea039c0e9868d047e0e7c65f894d07f6387a073c20300fe4714338929702f614b42938159236e039c6cb927325d208ec2418b1481cf039c0da83ef12b21b640f6428f80fe4714338929702f628dc10d828f02b206740cd820501cd0a3e03f8a37238a19c494b817b04df078c10d421580fe519c8e282150ce2049c8e29297146e1aec0bd87ad089e11442268885043613040ce86d709a10856296852927d22e0c620844d172907863378d9a839b0fd405141499d8a052477a41699dba11d2051c00900fe05a4749857b0cb224bc6f181e11d02100c40c880d092e39ec2ca8f570b7236ac36a86c9039a3a6405188952075078632c807f03c2275474c41e18cb201fc2bd85bd0cb201fc2bd892f1bc617042ca8e7b092e20543df807f0dba39549c68dab05860a14907416989023a64746800900fe08543dd816919a6078475c82930d8e39520b4c7bb00fe05a40f042159062085474084811d323a34004807f04de334c089828f1cf64e346d5829d2652395214ec5890aca10ec296852b00720b0c1498c7b07321ed43de8de310161e44a3e83e31e9a35ba147c481053909be03f852d07f239ec226847d0762378c743828f080a35bc9398e55040a47141378ae6842b12041fe821489033a3403f857f0ca6028c4af94bb0aba516a202c4952b810c7e38f8948853b01fc10a8503053a1c7c3928598842b002410a8e98853b01fc716850284df0c8c717421580fe07340f0d38d1b550736740826f029106fe9c6807e829314b45d491df10ca20843df87930e7607c40fd87310ae20b0c75c89a325e21e82004c0091a4502262ca943100fd002669d80091a8e10d404440cb8cd2048424040899a76032c0448ca6819734ec03f80cb283e0fec6a0408981120f8468040cb8112340403f87110196052429485272ab225e2065c07f039a032c2bd81bf1a81073603f866f0399032e0448d0100fe06fc6a086db24e6032a0dfc1bf039b124469a41bf811206fc680400980fe1ca4004807f01123404a0f8d41092234d433781bf9b2e235a051c72900fd002603f80090e520224680807f26f612ac694941f0145002603f857f0112340429685290a5634d40e681bf1002202c8ef882b08f236bc23d85410a7e197468c8009080a091c2e1946707c634bcaf2869f0dae1c0c2cc8d28839b01fc21384291a5e1ca403f857f1aa106fe03f80891a0225e40a4d2e71a0d022603f8d3b01123504a0f87110e52351c69180d18a52149c24f803f0ade10d4aad4089811234a41fa8d22816b1c441d540899a7614ac2938d23093e022406a8801105657042518d348113348c296852708520222051c3f51a8102260e68d2e80ff085404480a30c3a01fc06881e11a463a642508e8d1ade09646d581bf0f6a02d40a48e54837f477c0df8e81048b10bcae441e181a21274051414983461e22068c07f0c3a022405180d10ae600d4303814904b20a742fa81bf1d9e10a41eb81e110121efc05a41e1814602242fa85f31ce50526068807f006a181c30e8089014614a429381e102920fdc8ef882b063e57442498427087e163c8ff8ecf048a3b8c40488052bc222743df88431c4637f428d81d32992372c14389d88927181c04480a30a5a14a42fa8ef51dc614842558ecf085257842028b831c46171431f87808293034403f80350c0e028c2b9861d0f3e1ed440083fb07ae109c0a4829d00fe034401a8089014617d40af8efe863f022405185f51d6d0a7604480a30bea372a0a4c31f13b201dcaeb814883c3022405185f51b1d034630e82150112028c29485271a463a6438c81e11d02034441f829c81a3085469180a301123a640f08e810e321874294852701a20a7628e81d3179d034605180891d32078474082151a4618744228881037e028c40580891d320784740807f0a5a149c6b780d11cf607362268c6081a314b4295805507f20f8c74985870a7e227c3c7831f0d7e4dfc6d5407f8c3a085404480a300fe348c74c8cd3039a07840688e8083c310bcaee41cd80fe334c10a8d230c3a) (q (ReplayFast.packedGroup 6 0x389402181091dc637ac24b880f10360bf427f8ebe80ab002403f810f0ca628ac1ac40058012109c221843f1d3257247404001800a000402a8d6e8003055c0028e8d0012570441a882d0f4a203424b8de303e2000474981090c85000624b8de30a5a14ac0f88e93035e0fe42c4817f19a60f8c0d595b90002395418c8daa835f125c6f180091d260fe44238cd282af001402a84951add01560028e8d08e20f640048157019620b440684971bc601540fd8cd280ab01fc296852b00aa0fe41f18e930b0e46a20abc07f0a5214ac2938e2f238a519c5ca93e9191100162488004818b01fc36d81ae800b0014400880b10560fdc24b95c103f1001603f85290a5606d4ae080cb08f611e400281170a7619741eb83f507ee109c062815725d233ba0abc1571b1205e48fe8d8e82af002402181a103ce055a062c0091b0a33a4720810900920ed4062820d153d06d6416880d07ee125c0da81f982ea0fd424b807f03f208d436d8e25035e356211ac0091b1237dc0fdc10928f907e624b83f7197207c41fa8cee83e3389403f41b5905a203424b83f700fe0fd40ba81b519de389465c41b5807e0fd4416880d092e00240da81cd824a37da0dac497001204940bc91fd1bf905e603f86db0012193496684430e523c820bac00919d204946f840d98d66507a051c4ab1c66115438b404f89325702004c04f001214a429380a307aa31442968c6708be27b40f881fb0e761cc422e842c809f14a42938c770013013c05180090a4e03640ba81b502f210dc54d41b5801208640518527086e278a0bcc0d90012013c10c81750a4e02ac0e6417581b2086402780090a5a149c22e8aa113ca02ac5bc40d9809e01fc0bc80d91786103c22f844511fe15fc4af823509ce082c337891108b60e9c073c57f0e4617f42cc856081b305e40ba804f001214b42938aa118d602ac4f2806d149e06d421e841501ce17ac1608c6f2bde036403f813d0e4a357c6c28cf9144906d62968527009e2a840bc807f088a1ca40fc41798a5a149c0da8c430a4e05d40da82771892149c004804f1b7a01b45258a9b0a56313c06c807f0a2a04f462c81791b0a4c34394811309a212ac36d8bd1126509de2938175036a00240278dbd00da292c54d80d900fe113c51580e719321c04624813d1b0a1574268417582ea149c0da8b6e842b01dc584417582ea14b4293845f16f107e663785152bdd07366e68b6e82eb013c004873b0a5a149c5bc8b8b16c637344e68b6f081e11142f3958081cf036400481d71b1d013e03f80e7009e11740ba81cd279a11d20e6c07f02ea013c39485e701ce117433f873b0e6a14a43988527191e324c38d889710ea22645c4417581ce013c22f845d0e7614a40f881fb0e62149c222840f0881013e07380d90a5207c40fd87310a4e383c0da8c51038a44ac5518a4b13c6013c5fa87fb0f360c020a4c3f51dfd039e293852d0a52319c06c8c212256293c0fc873101ce32745e540e78a4e14b4630852918ce03648958a4f02822f2a06cc1b501ce01fc0ba80d903c21112073c07f02ea19bc94b80e701b205249869571039a056403687de839b082c2968527188601fc22d84b50e4a26720a4c5271892316486d807f02ea19bcad0852712ca14b46218129252e039c06c813703e207e40fd9317038a07343a58a4b0292535413b89e2829301fc0ba866f252e04a429685271886259407381c5039a03640048d97096e0f941f38aa309da24b495c857b02922f720e6c94502a624d20bac0e701b2149c0ba8c4902f3149c6c384e91b3d05d606c80e700fe361c27384450cda3682073c5290a4e039c52d8c770a5a319c09b80a303e207e40fd83d518a2117c13b89ec81cf14a42938c770a5a319c2958c8900fe5044051867f0e761ce4398887719220f54628845d1e72323a06cc1b5026e01fc29685290a4e085406c8c6701ce2fec0e68179149e05d4357945902b20fbc70181c51c5a47b43b98129110905e606c806d08da073429485270a5a319c63081b5042a01fc1478c6f0d3638b428a84c502f2536c55084e112890a3e23e87750e0216644ac94db0a06003c00d91b7009607141d741cd853a149c06c852d01ce2fec2948c67036a310c2098415042a01fc1479273039a134403681a1009611b20e6c07f24e614b429381cc853b149c06c852d01ce2fec2948c67036a310c2098415042a01fc1479273053a073636d88e5149e0b7472c81cd1cdd0b7629685272c110a7603f81b5042a0364293852d0a52319c62184150826039c5fd828f24e631b4268806d032206840ce846d13ca0a74a9184df09c22e8c49b80ed05ba1dd434d429d8c5e14a4293852d18ce06d4621841312e6085400480a3007601fc3a484ad0eaa385c9f4857b0b0609d4550823b218202ac94483510c7a21ca147c52d0a4e25cc051807f051e293c9d287550af63ab40e68eee851f14b42938973026e05d43578ead29560fdc0228ce882eb149c2968c6d00fe19fc0f887312981039e0da821501ce01fc1ee817524e638a20bac1b5042a03640738d6081cb44a45ca40d9836a0854073807f0a52149c2278451089a03640729411172a300a072c215026e01fc33f873903e207e43988527081e2fdc5ca8e2907ba137c270855d17460d2462b888b149503662268451089e06d410a813700fe149c06c941109be) (ReplayFast.packedGroup 6 0x46e10c88ff1209031e0a7871f0ee6032c06386af02364ff412f800f11623e0a08dc175029e1c7c4a4869501961dcc0bc83870de606047f984450236384c04b418182ea053c38f89490d2a032c3b98179073e1bcca0286af25123f0c1f9892114f60604209957b0f321f520c0c14f02ea1c7c4a480cb0d2a05e41c38fc31026025a0bcc7730de6078c0ee817900da05440a9846711fe248469c808b043505e60bc86af10e2040c64f807a82f3003c00c801b08ce51620bac14f0e3e1a4c34a82e30262252402482ed020e01ea0a7c71f0d261a542ae814985c604c616580231215046e1aa8b92821300446f940d585aa5332045c18f031a064403d40018002022a068c00110b5032e3928aca818f0f4c37c405d80ba4ae2062c9fd0e1e031400b8f81157a0d2c55c40c5956e2cec4fe870f06a6005c59b40a386922174abf8e3e812f2cf450d8b6f16b20d8494e40898d4e36ea03fcb051335015626788268093086447f86930d2a241418f8048809f063c0cd874e80931c7c32987770d2a086447f8693120a15741c486f30d5a248402780550bca026496893bb0091015610c8bce809f1ddc10c88ff120a0e2435686f30ca6013c57c843f0432031c03d404f8d5a086402780c12576021c52e807a809f086404c8971243e0126141804a8013282c24f8bd5209e0a54793400585c612141bb400383be299a000c0010112000a000c07f0002002400292411b61001600080031d5a01fc36d857b000a4fbc754400580023ab400181791d6e39ec21a807f0db615ec2ce88011056032c2e18e34800700040018e7b0002000c04b8eb2800701540278005000601bc0df852d014603147378edf090612440248ec9089a2c42024c009000639bc0a78d890092124401a806f00fe09941208e4704ea519c40f93d5032e170a062c097009d028e0278003037e028a02ac04f000606fc02a80a387f6371202ac1bf000601bc0028055083a22743964055809e0014001805507f639ba02ac04f000601fc02a821d014501560278003025204cc02a93f10f760fec3f38eef1b12391c44e80c503020dcc6fb405586320c346b2404f800a000c0df807f0a563a347498dab1caa0a540278e870956087444e848b1bc64ec4717832315d5013e7498003037e36ac14a856b000a39540278d6f00aa049c717830d019620cc2d340559ade48dc004404f8632060408d84951bb1001600181bf001201fc0278e8d0dbe3a4c6d592731ade03147438405106a20bc3df881b0b4e1dfc00283131c5e043c02a82a31d3208fc15f8e0c818b01fc33784ab043a0ec4243801b02624c346a783f0809f000c02780a387f63bba027c07f0a5a14ac36f9273012e362424f804f1dbe12ac10e8c5d099a04c422a8822809f127c0df8dc5000600d4004804f106220142ce91fd084e10a477f86171d91025e1fd8003837e01fc294852701a2000c04b8ce9196606ac9398cad093e25e440288430a321c446824097829200240008ead02124ca2001c0d10002002403f8529012e39a46668e59021201840a688d1012a518c72e80c5034e35ac22180a3093e39cc73180032b81025e06881750ad206fc000807f012e33a466c8cb3090603543de8807035625e42ce849f19c609b465641ab8002336400484270a5e10a430b8cdc81ab00249f88c3f061a32b491c8cc4812f03440ba8569037e002406a8dbf02120a4c04b88210f7e30fc0cf8d84812f00240008ead029a3b14af082fd012d03560008009029203542a98d7481ab05d40df800101a205246d880090212234445e87bd100e127c00480d102ea0354213921e82eb00040048eb311a633ba068c1bf000200247468cd31cf636ac0848061012a0344a3181ab104235bc72a87bf117a3a4a0abc8d1018b042447f8095008603120a6c09b09ad0526469800881a3002408488ff012a010c0a68005018b1f94a8582250f590256030948a8003025400080c507ea3bba04bcef50542386a04ac0c51d1900060628e8d0012000421f8095018a025c407881b1dea0bf47624097818a0fdc24b8174812b110c004400180fe0004327857b081a3aac4af83d324e900060628ef5018a000476d807f0cde034408988ff0bce15ec06283d9001202543c5892b0b52338494982b527490256089807f012a0204a3b4095822600240a48095012e251492f4149a43e002208bc033050e46e2068c0c51d1a03141fb8ce8818b055c08b814907ee031406881f919ba0bf40f888190a3e32e2068caa9001103160a4807f022e507c38881790a52149c21380d103f238940628dfd1b1e125c24f825d102103460a483f700fe045ca0f871102ae07c40d78497101e206c17e8cdd018a03446bd41af997203140688d588293055c740811702f23a6403f857b085e572440c880d0cb2125c3d441178012045c5838148822f0024106810902ae06d47498e810aca073424b81af1bc606ac72a95b9022e36aa0e6c80f1036091208bc2930012042446888ff0086017ca3e948b005635bc0bf8117117a0c648fa87b503a6477c002878a836b0024106815707ea1ecc76495c91032203424b81cc82af055c0da81fb041b19dc1fa83f719dd07ee17c807e83f307e474c8cd302f20fe474941f987ea0fdc677817919e905260a48e98836b0e3400441578002002403f8e8707ea0fdc76f8ce302f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1964171864b018614043298777043223fc12c858501b605ac0ab8ad10b460e8a0abc21911fe14942b08157055e14d20b5c6530eee086447f82590b0a036c1718501074606cc15789210b45055e10c88ff0e9207bc48340c3887e196432587770ca6086412c858505c60b5c1688ad10712030c00b83330199030e3bb86590ca609642c2843f00ca192c17182d115a21ba41c482d7018503364738cbd046e086c3a983951b1a0742061c77704320ddc47281a9122a0832031c1250cb2192c32d8065043223fc03d80c3018202ec0f38cc100c5030e061804904324b440ab80cd1c5a493a066c4c904320b5c11b8a11172a03320abc017019b38b414040c3843223fc37586ef160a01fc64a86b108e6003c00c81911982030a031c0bb018211742648683043223fc30788e70432018c16b8c7c812b0b5c4734065812a0864151865900ca05ac06681570eee07343748df5009238b41f78455009238b40ce92b111cd067650382e282d7025410c80c882af025410c80c90eee54a40e68389120e1ba46fa87030e1a05ac716838506ee47e41f840cd80ca1ddca9481cd0712055c0668777039a54a41c48095043207c2066c6530eee086447f82590b4257b4655931d019a06ca0abc0950432055c0258e050b422274259819d11ce03220f8c8af064e068e171806981d61eb2032c095043201a403288e726a102563bb845d225202541a488d3044a006c0f886e70dbe07e4262826b034629c44ef83031bf2223c765822113fd07e604a845d044a019403481f907d2239c3fe41f9899207c60f881f8844b1ddc0e6928d07de089437480491c5908963bb895907da12cc89484c504320ddc3bc800b869234841d1800b074108361a485f3166a223c5ed89fe812b117489482190096442404a8e33098a08320fcc45d03f107c622e804903e20eaa10ec64b071108366fa8ef9009507ee884804a83f319641cd41f1818202ec5ab8e2d000507363a486af1161072674e872a837f016c22d41b5871224a44da40338066547a0d9c21911fe0e8c0f78e948357497c021948b2576041426d419d898611543114191832206743a988ff04fa1e5c031890e827315cc985413381aa1dc401081790255040604c93ba80171bf41cf8e490dfe1cfc3a5877100420ae4698832704062f24213870105c6281c4cf80131122478c18282ed0c5e1c8438f82cb00461c4416682f525ee1614447856114f627fc1c9858711f2092caa0952f1ac608f44c9909b058a002c01f80351e5903b636e8380813f1c7c076809f0e4a1bcc3388695048e242c171409f81da031c38f8729013e19c4a2b8725238a3c1ca028307242a12fc1c58013003622c412f8101026606ac5b88fc313de3cba099c13313de044c7974133923e3f0a080c0ed0e3e1ca433883070026501412f809f07162a3c8e280c700da06ac01088131f860404451844507fd04060368949036503b604f87250e5219c412380ed280a0c1c547839f0026008412f869d173e040403681ab102606fc1ff844525da228c0a5859282030deca7340ed813e19c4a2b872901da04cc065833106760ce42e1857b0b06040403d80970356429409c848b036a03ea0dfd4331f8506d65f88ffb29320c640eb8a830f0a0efa0d9c08103650406080807a8267072407682e300da19c4265813081db027c33886bb23f238a4065813323c6123431f8457040a1fc435d80cb013e38a48fc91e30ce204cc246863f08ae1c7c39291290b32536c4c08326813f06d404f867128ae03b408a810328ba086c524833b019605ec036821911563fe426741b5837e06d404f81c901960ce434182ec8393192c17641bfa3ee06d604f80170e52025c33894570e4a0e840da81bf09c6032a0dfc7510c962b1499941b5946a208c3258ad4813f19c4183809f01db0454081812a813f19c41838013280a00841cf8a8f242a515c39481ab013e03b468f83ff0ce21ca40d583070026501412f809f01da0e2c38f8271037e15740da41bf8c9611aa0dac729270e269c392871f01961c1c25886bc81db19c41838021151e091c392871f01da06d430f8a6a836b1c9438f80cb0aba164c2588111a3c20b8a076c4232312151c47d409f835619c422280ed0a8e027c1838a8f004224f4212409f81da1a540d584450ce2515c04f8be5089a54144ab409f81da151c0d584450ce2515c392811107160bfc0da8a350196185419d833923da25bc212809f043616341db41118e4a19c41849171022106d6325846c81db06ac22287250e3e19c412381b501da170c379890508d906d60d584450ce21c9438f8247060e2a3c01088a311f506be4fd89f306c627c20d5c2ed032f065c32580ca832f025c9688cbd0ce20c1c19883391052012a0c0c477249d044601084251c12151c0e440ed9222104468d40978ce20e7c184809701da10fc15140ed873e519c3388ebd040645c41848021012e228c944830501960ce419340978ce20e7c184830500360084392871f012e34c41988535144a0c9c16d80ed15a9025e338839f060a0c240b98097019604441a24097873e19c41848021060a025ca2b833905da2584025417985a60aca04bc445073e519c33883090026006c123862b04be1c940638671061200841238b9f05723fcc5268e1d012d03b630f80ec82eb114c1f540c78e521a4c34a8149018d) (ReplayFast.packedGroup 6 0x4767a08380822f131494940f1a6ee34fa01ac57105862a4200dd04500360474822801b0cb23d5c2ca904707ee4c1c793401b830205cc823811f006a006c79380f12c2a11141d6401b806a006c80a4035a08a413c01a83fb1e4d00d60b9904703023e9c8228437022e067401a904c833b03c4089811f03022e8201ad015006a11f40fe91a4823f05cc82381811f4e411421b8117202a194c32c9051209e0fec793904d033a047c8d29049006b11f401a419da09a1964827821903fa16c40428e05098a0a2a0b9c1811f4e411421b8117202a067479380f120a20fd4827904d05761b6c57481730fb506761fb9044822f4054161811720a101f6918807d1cbd06065838181021e413482280d9209e06740da8f26833b413c021951507ea411a0c0d045030240540209051086a062c57487190272202440288030f7e218c43380d7028e40d4818838b033a37bc9f8868b05a21afc15d81fc83034114921811da09e0fec1fa8f271562411a078c0f1022617ba078c11d1cfe03c42bc9045084e405407681b9206104760e881a9023a109c0c0411d9cfe40542cb9031160e3e9c15e891703a2413c02f8653023a3aac30585d50bae0a0467b91c30b5906a648b865303a2165c818805f1cfe40540f781a912be15fc827826104860af40f888df1296346c2eb904903f210c42d641f9859e516a0f8c72328b507be4af805f1336044c7ae41d182264bcc3279331244e0ca416c8f5d0de504763298609023a4bda0dcc0410aee21ec22182e320923e9c165808f0b9e0af415487c9174e1f2c27e8807191503c673f81fd01e106062cb9031030206a65838fa6830339fc80a904f0ad639fc80a805f048641140d486030bfa1c9c390891305b206020d4c2bd011a1a9c15b81d3075504762bc904f0b024054822857f0a8a0fd4826904701da194c5839429284e40c47d38ae910ee0af432440f1884e110c21e8fa7209239fc80a80f1022f0af4076903081e33e9c04790450aee23748d28a910f6a1edc2488ae909fa477c3be904d209615fc39494250816507ca1090310a7a413c35f85b3023900d67388061089a140c1f686a90922412a00dc659208a0fdc82385950036549c828401b8372411482683f7208e006c2bb8249006a10d444188090f7e03c408b81a9204a57b481840f1857e03c4818401b8b2a335c2558175003506461c5895a81e3196482283f7209a411c2ca938301e21f4c478883711fa4b646e1821a81e3411407690510cb20fdc823904d0b2e409414381b9006a0454174819108de0b54223844d084e412407889790036335a078d0450aee0924400880923be1efc5d4825501e23e9a0dcc65900de0a7c03d41b587f641120d9c2cb05c506a6574818b202a06a482240f183164054822819d20620afc2ba895b01e206a64bc880310ce1c640a340f18d0a335c0788950833b021c4ad4173a08a062c80a857512b60b0c21c817320620e2c4c0928919ae412444d808f0b92200c15b886703a617dc38887dc82e7411421c90150586062c2ba895b0b9602340b985f710ca21ac8ee88070556226c1c191e319ad05ce3888685037a49e40e983830751021e1c58781013237042ab81790612515c4e8801302e6247c043401b9aae12ac00d89df0dc2131a0c8c46d225207ea001d383000505ae1b48c2482af284c0aa821911fe06440dc86b1097105560b58a1306920bb4119839f0322044c171807b07a23b7410784b9018a057c06f86cf02aa27440ab876107ba224c70288508323284c06387730692394a0b5c16b1f5605ac30185fd0c02284c0638349049e06447888641125e212a0c8c01d14260d2412182470682238a0b5ca13018e0d243b9910d0dda05ac22f839f0972085c264416b8ee61cac3d188ff059a0bb20abc96b02e626220aac00f00322d4448d410d95164c8454d40ff83fe5432076c24f28d903a6036838106ee1ac4199897f11b5036e21c803b0ade1ef43dc8791100e219c2dd88830a2a584a066c155021a03fc0914065935240a2031c0652ade018a032c0650771018e10c85dd2566018c08181150e9601b407688ef041e1d5c19786c11d29030e5c5932116c90196ab7810f1c721eb403292b3043217742c88f570c22549c08985a50432030ca8c932116ca23dc57f40c380da08645868e1d2a9e0dc433e83b316c5019603680630f5638e410c88ab021e040c08a85911eae1d2c3a187510226117c2ee86c100ca077449280c31c3a3d8462940c39ea60312032ce0f11b5018e2c882192a4d012625784c88017550415f88f8801322dc41e40058cb20014005821912e201944148f82800b0964329800904320194005931d0f5a1f7c5b581110da61b9c3bb821911fe26bc1af8451036a208c00240098432002c38489710096277432c8063009238b432c86530eee018c36580490432002c384804b12e2096414080171ea20e8c91189f52446030c72b8ae51e9e0022061c88909e62c32031c219001625c43bb86ef00fe1c24025404f88b64784074400b8016036c031400b818601243bb864b0e8a1a7c03286590186036c32589490dbe002c06682e305ae01242a292b10756013cb0340cd85c60b5c10c800525620332005c9490d9a012410c83ab018202ec45388ff06ee332c0bb800a81b7086452940c38432294c061806380c6012a061c065087e)) (q (ReplayFast.packedGroup 6 0x1b40cd818f0bf5065e0cb882482f3348474a4175945e0dfc00f4153874205e41d54151885e564a045c08b02a2054c11882e301c605d20bcd10d0a6100d62198034829700440a54155813a05e204bc729012d010610c81548067010401941f9841607e211ec5450b6908de39f8a5082fb05f41c44235838a289a112c28910bd088e2ed88c4844305bc19f42138c5222fa106ca111229037610880dc83ff19cc10941fd820e294a0fcc1ff061507ce44783c0833b0c0c19c819c83c30c4418e90128317006c0c58293051a403a0c5d01f050a40aa029c18b00a60c3c4ad41cd839a4174248906e839b127cabe41cba84e3814025418d831a2c920c9c2d505721bfc1c4418da6422c020aec10d02b205720bac1dd043505a651d89eb253a292a0aec7eb0035056e0e686e88297008404c896e8273510c7a58a2d06c62982093c517156628a2082c9fb06c22a52016c853022623fc059802d126a056c32b81dd02b901760c6805c81f7099c5b140ef8a8a1544356826281af01b40ac8233153102ce4db8ed91f7a00dc80b40198032003c08281072576136a012c1fd03f2194c0128e3d01de0af4059912512be15fc23a81e110f617142ad85d30ff2471c88e911b291e484c6e440b383fa07e40598e3d004a03bc15e80911002477c07d82ef01ae17142ab85d72236372488e814b003d035e00f8091100a218c400882b093a0af4329813902d215442a4855f1d8e1bf443d87110e4e446c06b9113024e19ec555911d07ea135488c8479094a05d20b4d1df086e0af40a5911d07ea4464215911b011e135413284072226111c10286a08297365c1fa91188273197432f911d1b2e44641f083f91eb503ee329857901f6064c3488721135a20da07dc57910f6446c0478091100a218c40091df093a10dc32980fb223a372413285c5222640ec6d382470e421c9c1cb40fb8af221ec88d91df029617142ab840b081204e426984470cc23c0c07d9112829715e481d87110e421c9c06b85cd295e444a09cc57910f6446c8ef857704720f1c329840b0812215c26984470b0e57cc2bb81f30d0e0c5438891131d8e3b3407dc6a1029651ec035928c81df00940fe9095011a07e407d843d216a173c32980b31c7a10dc07790b703c24494048880123be1024223880510c612742b9823d078e05a42a8865d1d8e19cc388872710ae1a1c35f827f259a420c2c582ee81df10dc01d8491121a477c40083d7027215a4077912482d310dc09481e1224a123404884d32a6103ee0fe802503f2194c0598e3d086e4254046860b12ea1ca489280911002477c07d8169216a509426992a9151105a60fc857903fa2d345fe40fb8ca621ec30490b50b8a102422384648167006c0fe81f9004a38f40598577057a075c21b849f191620243d280fb224a0cacae982231eb503ee00d82bd03ae194c2bf80fb222604641898168816707e4329820d016505a621b81cb0ad203be0b482ee816707f471e8025086e42540468995059207e4892813910121e4c05980ef28d9083623a85571b3507f699281f8804b07e47f081fd0ca6083443d843d249215147f583fb1e2e140c012420d9fde3f843298fd31fca3bb4106801b0442392c7dd42218b9e024c24e8979100220148ef8863081624342698fe7025254142468fdd1d8e1c4406b420d9fa63f942e780931dda3fbc7f0865323fe20048ef8409088e11247f08fef1dda47fc40487bf041a3eec4ec8a23189a2302106c15f167107f60fe938d1f7507f62bf887b1fca194c4af8fe10e5252ec00f855d0ba250847ee82651fcd07e60fc8fe103f238740fe820d1e2e2ac4012420d87f607f60fc8e1d1fd61964983857d2aee2dea0fcc95503fa38740af81f905822b620fec1f91c3a0ac432c857d2aee36020fcd1fb1c3906268b283f522f1061e3b18187018a06220c3c0c503f208a4a49884d0f4e48f40bf87e11bb6061a0fcc50703f106260c493e283f3272410c8b80837f1dcc70281cd14ee43420a6c061037d03ee338809f0d3d02be2ad854d0c1102b605680af077d036e268801e805f2f2c46a8bde805305645f4801a803f07e47bb802900be20a406d80fb03f23ddc0149319022600bc17382d1003e447c1659175125e45cc8ab90b90aee01047f494b51cbe47743da886518f616bc38940db83f2303c7bb402f8ca603ec0fc8f7700524c6402f802f0cb2196c8b985bf01b6010c70994b5029a11748948758829b16c45b940db805207e43998f76805f42e401781f91eee0494014402fa2ea18bc0148fe9296a3a5c2e585c9223e25b48b4402983f23ddc07d81fd2172044c10691750442233c017915700522374317865b0f72219c2f091690eb21134030814d12b23fa47b491c701b6137ca38911e805f07f485c80fb03f23ddc0898221119e0834709802f22ad00a60fc80291eed088647f865925ee0aec4d68edd0102481c1738f5d12422894244420d81da194c57682e683fb07e47bb80fb263107ee04081ba810f46dc638402fa2ea043c85c801f1b66006c017808712f907e6037807a83e3127c5e941efa5ee01ea0eac1dd04dd074611580d3127e4fca01fc04112ed00c601f803d006106e60ea89bb140906d6707929882ef2694ada40b9817205dc47341a9949227420cec389071e1dc20c0c333109505ce58e8b270a222c6208fc2bf0c79) (q (ReplayFast.packedGroup 6 0x30c114806d1442189c5b3401d815e00bc1d580fb025e01b400e845f13d500760c3801d04322bfc2f586fa830f0074581412f805e01b49908b0c81f701b401780fb2642039a07dc06d16762d8c50c818716d1039e5a18361143d01260368219124d00be1d5810f16be00bc0578206805f043c5af8137005e040c46d816101f500be087802f00ae11145af812f01ce015c087844508be044c0368025014a51c41d2804900f5039e975820908be04540878057022601b4171838106ee039c358817b001a3d4c0528fa9144a0b5436889490dca093207dc06d01f500be10c802f192e3e2c2f58855177100be302806d0896086422f81a9005e2eca0d4c45f00da112c10c929d0d862ed2057c0570226086421380af035217a412781a900da06dc5dc8a3106d62b82127c10f04aa3fb20d4c1a900da06dc523824f06c22852127c06d148e2c0a0dbc06d0a162c320d4c0af00ae043c3d840af91de1fc405780e70432109c0538c9900ae044c35882e3013604bc19995410dc60e8c0d48705109506a61568a24825f040c46d40e7820601b41bb832f11b502be08a810300da0ddc12d85490352096c2a28219084e029c64c805702be1fc403683770d62045408980af068e1de41048967169d02be0368377020609ba053c5050781015e0538057015e0a3c3228b05049e040c08a82191d8e039c22f806d0dde1324141812f1d29039e61680af851e029c02b82190ee6039c3d680af036e1ca437741b7814e01b410c81b71929039e07380238366008a073c5fd0c06117c02b8773051e045408180a7022601b43a68b4909921c7434980e7050609d411d428f8206093c10c80630af224bc4e94057814e015a0f1c10f03c64a24012428d99ae0f020c7cf7b1ede063c78b4207826e040c0ea8161040d0a260318930850f01b410c82f11846189c6124283840a05ec4c3821a84ff01dc1b8427d80c6152a13bc34900af044c036805684eb01b425c426f8666236a135c7b3234d099e45683fb04e1099601283912511098640990010e8e491a103c06d043205a44d881850f4e1fdc3f78c17078a306207dc21901860dc41e280fa82430484103425f820e36ca12ecb7d1371000618b800082d705ac2ff4255884e46f42348d8084933bb43d884270ca6492477687b1114209147a1809a848b044c122842708dd091632987b0845f238485e422b86320c348204227aa9213ba0d7c361069e2a1a082c697035e0da408241f18e024e8209ed4d3027a050454241e3821e522206cc0d904e601ea0f0c1e10cb2083c4a641e18af612a436489ad019503d607a822b045e273207ac3bd0ff61e6c07a89cf139a3f044e541bd83e2006a018c031202d063e0de8f5a82ef086447f82cd07a503b6076802482170f0417640fd81164a62074c2292a31039631f9317074102f60f3818f0215029e053946c8173018445840a78432029c127884b020603a2053c0b905c60b6416580a707420e0c10c87430ea226643208611264a01b497b824f0692179c05e80c326762af46ed85af11f2230c7c28fa3054e1f1c04840bd843202e417182d92ade1d0c3a889990c224c941a485e7017a089c99d86fa817b190403692f7049e23e446182bd2a5e264c24e83c0814f0864119874b049e040c0538ec711de06a474a40a7843202e4036823305c60b2c16c81032ade1d0c3a889990c82093c1cf87ad06ee0e0421e86030a96029c09880bd001e380ca5984c8817b008c0368e6b15ae332c0f091e303e502e610c80e5017e02f405780fd017223ba072c7510742039417182d91cda23ba072c3a10e96093c036839d15a60dda010c02105d9009e1dd82c30bb1008601080c711fe19643298a630ee60e7c002864b05c60394013808b0fae0ddc0bb8109042505de063858514fd009e0728653018e0b8c0108659246a3b4c531932906921bf438086ff0ee60e7c002864b1d7a2c4c0f48027041613144c88543117656dc3ea40e58ca6031c17180210cb248d47698a6326520d2437e87010dfe0e7c002864b25d6096c4488b1303d21514007801308361234140888f002e091476b84c91266039423e845d0491008606386590ca648d47698a6326520d2437e8701221a1dcc1cf80050c960804101823103c60ddc01083470b2e009c4488013091a132444780e50986091422e844d0491009e0138c9702ee22b2013c0270f0e36d2010c7711a6200849da8326849354dc2db8e56848f022c7484245848a01dc03a89aa848b26f40398a08813b0274052845a8487082c9b44101820e0402120c58326d906ee04581ba847f022c1c3422795fe4c84591408989a20222110c365277507ee045806d03f507fe11093f683b30114a158a7d03b107860ea81d882eb0fac1f685512b9905ce19e8ace80a7256c029831b03c1049e54e812706ad037e4a08abe81370e4c11f81730a0a13e457e8b210e020714752809b043201b41198b23141e2b2417185ed044e037c10d81ff02ea1dcc1c481d18c2218ea0baca0f15fa06343628b1f095e05ec0ba409b938255c41fe8ea5038a1c0457e842707aa0904045823122560e7c56d80a904b2026c58391e305c6074490f88a50ebe2b249448971162a0bec06381ed08b22ca2120c9c115fa283c1b7818d018e51b4acc423f847e09042898b18848329bc11fc42714d9066e22e8ac0831f) (ReplayFast.packedGroup 6 0x162c2c481cb23c24cbc026910b08723f3a058c005015f194c40940a78ca604d2044cae928ee06f2042c319023d015647f8da30c1e1f9402a407796b22dcc8178b6e80db271c03a8abe80c7022c0da4057811644aa026c5890b164402024c389096202e2020c56b0d0100a600682ea803b0a147ac4015810a020408b400d80da0034026804900821fc40ae800d009a012400a8219005201b44d8804105ca1fcc3f48ed10fe200741cf810f180e009414d9289266e578a020c04d00524a7400e877300da0034026804902d20104014805704322efc62a8b6f0e7a1fcc3f486c12b322ab41cf86f50e0208cc60381eb18a2043c0818b9b27564cdc5fb829b01aa009416f81f306660752026c041003a015c036815704ee1dcc556404980ae043c03b806d0782029c031813d009a015c00e800d022a040c0878773073e078c47786b10092086c0e081c5136a3fca024c06d014e01241e08063027a043c707406380da015c00e800d00920454081810f00363ebc62f88ef0fe226bc3b986b100c655b410d406384460f0a026c06d014e0f04014821901862d0c50f8ac90ede050413f8c5a8093015c020801d00da056408181d503ce086436087b11fe60e7c944818111dd010605780a7009202bc036801d009a031c0ac800d00ae0104031809f0d9a0e840658b8701124622024c0af00da007402680c70f5600a4058813f01ce012435885ed03a2032a058c0af003a0134063802900da02c41b0850d0a0a27da058c0af00da007402680c7005214344f8836b14c902be00e804d018e00340368e57021a02bc2848918815f003400e804d018e043472b806d02ba142404f86cd09fa314438f83a101960394044d5751ad9013613b804c80ef1fc43d8404d8fe201b406d400d801a00569908028801b117c00e806d001a00543b983b9099233e4026828907121c0c10b813f00c608cc08183c1041a0d72031c1590082006a026c06d001a0ee42648015003a031c0ac8041003604fc04f83dc808304f4231401594be036a006c7f108be0074089806d001a1b348fb809f04e600547c191291e7d005613991f70d9a1dcc10482011f061c7c492400d803a1dcc22f805700da086447792110d6201340208209040205ec00684c904fa1ba4107884b07820054557404191de1ac400e87730081013647786b1003a1dcc199804180ae0074908845f155a1cac11980bf020611140ea8236805f133c00f402980da00a45b1801d00ae00bc1198041021e013422f839f0212111494480af004a24ec451899f0239013600e802f0206043c11980291852086461c8b6300ae305c2f6806301ae01341cf8ff3251213e4138849d05c210dc130900d01ba0752031c2191872305c2f6806d176629040a0805707aa417a017c029176601b45208c290282086461c8b6300ae05640178c17016217b40878fb2805f0074036815900522ecc5208c2902820e84089845f08c24fa40318c47005e05d4255907280c7015c036821900c619e43858088805f00a410c8c390b5e2bf2014c01d00da00a450c802f02d201dc51f80cd0a1227ca066c06d08be015c1198041127602fc08484451a4a228c4cf811d04c902be066845f003a015c0898233073e4a249758f531f1207743c1407780da00a40178169019a0864521845f147a184c3b68a19003a015c0898159073e2f340818445251221e406b8953009a099a017c02900da141451f4029805200bc5408509175d00be00e810300da0104119821900522ed43b68229175e4b7442687a709e214145d88bab038a24ec10d8137005d00a602b8029003a01dc063810300da010411980af0452566438080d5292621343d381f3026e0754017c161030900a603b801d0ee6015c55686930d2a00a435880cb0262184404f83a1015e00bc114930501d213dc2848c271cae35b40f88a2481d32a34086846103e210646b640af843202bc61b84f10215035606386c10ee62642057c01d00ee1dcc02b8701015e031c39540af843203a203bc029003a086403b8c3d25ca213441c80af186e0354074ca930a12042a06ac21904663a940e2810308e2086c9ef817b186102be10c8077187a4b94426888700da04e4014802f015e30c4196810a815f007410c80af020608cc036813900ae05ec06a852308be30641c081e281ab01b41cf8381042d02be10c84f7152501de0148229003a01b4a49884d0f4e01dc057834902ae0da4074810508be04ec0c1816509a21d6c61940af80ee08a43b6806d0c4e2914760407784520074036807701aa117c05780e982ae2934286810481ab08a4014811300da03541a4816b040a184ca8c85a51661035603b8229015f189c0c64029805e08a4036821900520dec51c80d501d202bc22f82870c263b0ca8c40e9a926213c43a8057022617b47bd915b07f618e206acc3d058e2fca057c7e3183500a60368377003a01b401480af003d00a6017801d00da00a4057c157069e06bc2848bee805300743b9805700da00a411980c7073e043c081802501aa083414680c70ee60e7c06a812303aa251ca2c910d02fa064c9b3402f8432030c3b6802f16960d3c0b187e127d900be0628219018600bc30880e90b5e2af2017c219018608a4a4988490fd221343e2802f0eda00740368cf7157a376c38087030b5e0a647608b6116aa0c4c91d402f8432)))) (q (q (ReplayFast.packedGroup 6 0x2b72067c00d0371033600692068193008c07c40bf801a1e1a05ec00d08d900ae011802a817300344d940b1801a26e2054c00d1385029e00689c4814700344f1409d801a270204bc00d13b5007679a81e1012e3df400e8f48812f552c1134095981208ac1174081825201140dd8cb680ab00341764053a36e1554927400b80aa0864064821900aa014c0408259069202a43ba8653073e001417181e703ca077c151862106f20e043b8898d02de033c075816d05ae0d1c3bc87490d6a44340f09477083e528433f80952186026c3298219001603d4566409587b623ac72b800b252902061b28f0080a7015410c8053005a0322029c0550eea08643298a0d01920964151839f000a0b8c0f281df0c42012c3b882d711ce196404a923500a6020430d877b1de2028c44440958e3e05cc065408180aa194c91a85850dfe1c04465924b23c101563888653084e015491a88af0cb2117412c81fd0102012c89486530c5e08ec78990c1169e21cc5948251023e0a44149946881031dd4329821911fe015432c923504b2161452a81fd087e001422e88af0e061b048869211084e18bc1a482e3017a02047cb83270a86080c1c0883b142e223c53d8ecb001655044c9952f213600fc3ae40818ca618bc89482790be23e0c8608b4f10e6311c594944719ce00cc596811e80ab0b8c0028055017a020404a838103fa1fb204ac08103c20154310800508ba08641108cbd25a21dd41c0837902de3e0c89489590ffa1bfc11e408180aa1884002845d043202049688cbd012a44a42cf80a7013902560408055043247dc04a832717a2208a04ac20b02da194c10c8196810301540028219012e02041bc84e303e9020600280c100aa086447f80bb1b46025202ac621000a117410c8081009644a416b80b10176030402a88e68163020403d804b04324b4465e809d0e92029e3808d832a4502763ba838909c6252a040c219005a0272030c6f125c901760b7802d01f90126006846e808f041c0cf404184320352016ca690462194c01684270082011c0e184db0f5a20a4a44846908a225745194047808e00b421387ad0c3e013410c8081240e0104534865b0cb21dc4961804910520912024c04114d2022c30f802d084e08c410c88ff001e01840a684db13d2090c111823509ca151c2ef84ad11f63c8a023c02d008204941224041802a0312016c015018a009c016801f0432020490391fb03fa1174534808b0462086447f86531206015c22281c3137e228c21285570612014c2ae938e805b005464b4027802a2afc0268076802b47ec32c80d70eee29a405c804103fa012402386530432269c01680b1019a0c64325805d032a069c47883890aba1aac778834d002a009c4c7405d808207f432c86531c6100b632c804103fa194c4d380d7005a117453482190116011402e8199014e037415783a08163010432c901f03fa035c0598653134e1ddc35f80b914d205fc10c9207276a18dc51286ab016202fc00a855d21ba43a46f38567093502c632c80d7005a02c45f840d781ae02e68fd80b8808347ec02080da814f19ac06e92d9185e0ae2020c04123f6029a020ca690082196437781a1034e065464186ab005a117405880170092011c10c80dd05a625744668dc30a8e4c6402980e51de1037633586b712f501069fe80dd014e086490393b527fa02e4040804101ba53c432c802d08ba02c453488e50092011c072885911662fc431b855c81cb0f241fa84d881bb4ff406dc0b901af217402340d58042229a053c1fd0cb200b405880a6819b3ec41619078817f06540d381f90716055410d40b9809229a49998741258602e4329804914d207f47c78fc281730e2c40b838b0265027690393ba8093017c41482190092017c16892071a95012632c865305ee269c1388049281a1c1a024c65305ee196432d864b04e2269c53482d707ea3f0c0ed8195034e01241a191c8808f07f40128653008e0b8c169809d04ca111204ec659013a29a44ae8758813b02743298219152e3872058ca691df211746fa84c51c6502767798a69003e06540d388f101a9011e5348047034e007a023c0470f5a187c534801f032a038422d821b004a06b4696404794d2011c0d0801e808f1eb404e8a690ca602c400880471c3a11549da80b902e221840d88dc3072212c423f83a68173018432d88b081630864a8a409d816202745348653017e38743d680cd00224ed422a80b90c3e022c07f80d58cb60122066c0b1013a01843d68a69043223fc4918455017102fe058809d04322a5a058c025016229a496c8dc30173257400f40b18ca600942f18444813b29a4118808b0f5a013400f8195004a187c04e8653016203ac22894a3056652242a3839f0ef61a6c98c81908163086c132845a814f194c05389a6809b1964016c02d008329a410c8081037500b60028a69005a08fc6fa86ab250a129c10c80ff01024a4c2758698805b00b45348e57098a06843bb800504321f7c3d6808113be02240e6888f0d9601040a68a01252a0a4c026820b08b6509c2998e2c809b2c240409207034e23fc4818a6c80831144111895c805b29a43bb82190fbe1eb405881a1098a00b4228895d04461d2436586ad0d56072409380170eee086403c928908e60c9a016c0050d7e194c317814d04d65224500802d1e1a3c7c14980410b0e) (ReplayFast.packedGroup 6 0x3f8402180192162456402380670036454401e812521e601640d98224800f001c000803b01ba456c00c90b1165646f40148597222e00741714029800e000401d80dd237a456c8a985c9003242c459590f30792123c01a80b91d2e1ed410f87c123be0b8c5d482cb1b9e1ffa003c0010076001c88b82e301ba456c1c68fe1216200645958249003b172c04682cb0552477443280972461001e6ce8001007603748ad801921622cac8ac9135006e0e347f080390052011400d8313241a1ef43c8801d222e25b44a190f307920b2c2c58d45000e0924904401da1620e347f080dd22b644d4014804500360c4c90687bd0f220072014c38d1fc244d406e915b003242c4595915900521ed43de91dd00a600ac1e4896d1e4a445c26e81fe805700ac3c887c1071a3f84038801b00a2007488b4051871a3f8401c896d128643cc1658d451b9e01448a8844d28fe02f2038c7d9071a3f8403882cb1286445c03983cd1a1d01ce040915480e300e443f911712da4a2405290f307063514090805101924552029c38d1fc200a43da9159005644d406e915b21622cac11c8313003602048aa83cd0cd2215c66f85c5222e4b646e1865703b100a606e915b216200a475c4037a26a000401d801921622cac8a980371fc2014c88b807100fa00f403940718126000401d80dd22b600648588b2b0f6a1ee48ef807110ce0efc758815080fb095c1898073808e006a038d159000200ec06e915b003200b406186310c663f84021802b0b920f2c8588b2b047239448ee885724fa199c33182f301a21e5407980a880a744d400c90b11656097c080801b03a60464189814502fe03aa01bc001007603748ad91530b920f2c89a801921622cac8ac82391ca200e48de808f00a6445c03887b50f7a1ee48ef879110ce2ea401b80b71a2e1e842fb80d30dee087c07b86330c621ffc3ca80d10b12198c42b4071a1623ae42cb83c880a700ec8589135000203748ad8019165645640298eb9241a0f24189805f00362e5c022808103fe00ac8aa82cb0cd21f32029c7b50f724774433807c80571624033915080531ccc1e4401980322c1c0764019a1622cac3d789f90086097c04c81010036074c01681e50032165c014802b07920b4c096812b22aa44d4189837c807747ec000c0011edd007621d801c806f10cc31a401d83ae00dc1294001800203747bd400180024bac03880531e2e15bc2f38f3b0fea00ec00e8619093a02442b188031ece219c8f3838b25123dca038c00103ce14dc03d401d9e2e3cec0258f7d003a036475c87b50476477c03880bc800301cc000938d1ef90006039801b1ede33240508f1700a60a6c0008f671d42096a050c25900e7179c050891d0b2e01ca050cf6f1212006c2b78073086a127c8fe880310ce165c7ad8d3f012f18bc02a407380960152038c447089a2ea47b940539ede014c24f80531e2e179c0eb818e80a7014c7be80d91eb63c5c1608f6f0bce1a9400d807125ce3cec01d872d234901c600d80531efa3dbc06c823b003e09b42488f7480a73c5c7ad8ccf1edd00ee7b785e70d4a3c5c01d805303c23df42cb8f5b0366397c43f87cb23ba201c43289790d0a051a029cf790b5e19d411d847d2252349c7b9403b8bce1a9478b80710fea3dbc0388f3b0076165c7ad403b807615bc046923100e6100408f886503a6050c8ee801b1cbe0aac0ac91b705960e0c029827a80e33dbc2b787371eb648c443291dd1cbe0b2ca06862d0475018626881ee80930f7c14b8248807f01240448c1d182e00fc287810c807f012401f80608093305c04b8c1b00c22bcc03a835b001201245f58071021a008c02e4071812e02ac5ac406182d2025c60b822d00e2028460d8a4d00c102860b48097182e022460e89eb00ad018e06b8062811705640fd807b009605648db869b03da022c140924f0c421cba045c69b0742002c016806281131dcc06e808700422ab2043c05501121a4c34a811b02ee021c79e894900f502263498695023614ca043c14f010e1a4c34a811b0262583a043c1e1063e022c3498695018e098c65880ef0d62027c94f808727fa214ca3b80890f3255a4778408b8e3e1dcc04586f3069a1c7c04589490aba007a045c6930d2a052203fc5a1037d01e63bb807e800315b40004073858203c2038c071012d01b632988c680af01cc328404187460b8c16b8d20807f01e401083a28067196c10e40238046022c06e823100660104005877503d2015c0e0803f0f5a187c6ea82e306f2084c036824712d253dc5719427048501b6019800b00821dd401f87ad0c3e0de41718057011608c40f480dd098e25a435d88b50196189201fc08b046200cc00581e9038201043ba845d00ae037401f844480d3037464b89d71f1a16c4718403f81ba02847ea4023811608c403c81c303d201a405d80c101ae008c1bc82e302da0b5c0e380e28067022c11883a3038607a403480d711ce01041bc83a30cb6192c171816d146a0b5c0bc4031807e00cc0184069a3a2183415281df03ce001403481a310461fb2034d1d1000a196c17182a506fe01a48e882e30c42239c199833701ce052c512400d801a01b207ac00d04b90086006802080fb003403e40eb801a06aa011c023158d03a600687de81cf003419340e5801a0c9206ec00d28d9036e0068a7881af008c64d40d5801a)) (q (ReplayFast.packedGroup 5 0x4002802a804b02241e7400d801a29d2005c00b2a9d005e03c804a801b003494e8765162a283c46c809c801b2bf450180570161002622e80018006009c0008009001a008c008c08907550036006800100460022006c001069200c2004c16900020d2401f8037007e03940b48001069200d2000c65900220024016804b0f5a166c074800d022238141ee80010006194caf680171f120d9c035807f048201e200bcabf00ee005c5fc400d801a0044004802d00961eb42cd80cf002e0d9a006c009005a012c00887ad01d200ec00195ed004a003201dc04f047500b600180278022194c7f940118cb200b4004803b004e00441ed403b8f5a002400880030ca6113406f402d805a004401c837700460d2401d83bf007e14345b1403b816a4a740448b8e80730d241ba80bf01aa02241b88c5300ae2d8ca5481f711e900d61de87fb0f364a7447a9271014500c601f810d253a2c240518075006900b63d68659089a00240018f8319ca1344008834900463a3c05680d48033031400c40299e520e02013c0030ca601246ef4019800209fcaa740118032002400880030ca619647c440118032000c32991fb02be096c4488547002210842268932803317e49448d2d0e1a073c228942d0cb225b40198019004e00247c1402790461b4c26840198012012a005c0030ca637a2004c0030ca601bc066800b004e0024003948900323bdc041843903110026013800b009a0054002802916c601bc5b380a701b60022014c005001600540138869001601340138015171a0db404d4027804e002e97b80cd000a002c02286c70f5a00b40188029034a1ddc0708aa51dee088c47286ab0d9a019472b40318f5a187c97b86c7000a002c007803100721ddc070865902b63be41c48aa5010e223201cc02d000a00a6086806f005200d601f8c571612028c3b5826900ed00a6016800500520432018c7ad0c3e038422d402d8d8e000c057400b8cb200c400a921d0f5a002c033805b25ee00d4016895d018a1d6201ad21d00b6017c07340318f5a487402d800b00be4bdc55280e7005b000c01a92888017187c0a6400383fa000a002d2f7004600b2001c00500160e04001400b80160eac0118003800a012c32c803104b2194c17182d1007200ec0018b288077288402e89e6800701ec0258003006100e603d804b0cb200c411d80038b42000a018c2a50062196422e88b9009500c6152842700f614dc12c86530c5e0b8c32c845d009600c489482d110e62d3c6238085218100de94e8214806b073c0368d2c8057008c031802301f900a62848e56803b44a4a6d82de8033258c00040078002258c01d8001000e) (q (ReplayFast.packedGroup 4 0x54062801e8017002c32c800f00de47ec00a801111da00240098000802300240058659001e005400283bf23f601bc00093910022004e0c680b915921da40b3819a8023000c27d81d70315003e005804a801b0024030400b8cb2002c4488013001e096c2a4938d23f600241bc80010ca6003401183ab07421dd4908870308ba25642468b951191002e00483490002005c1d583a10e06117401986a30016199414580d50022171c5b1400b802e00641d5800906f20e8438180330d76002c263800107561dd422e800906f20e8438182e30d7200cc35d83eb0692000c32980691f86092c5e882d3154a52c2005c001002e00641d5877508ba00241bc83a10e060b8c35c80330d760fac1a480030ca600747e18bd105a62a94005401d8012131a00cc0090701005e0048023070100361c0947b0019004694e80d511d22d6a006ca13005d002600b8011000a008400686590c961ddc00488a9004a0064454802505c644a42a1801d1e6a039c35787cf06ee084402040198022001432c80030ca622ec00c40258b2e3ea40148f3480330044002801900720dda00bc011000a008432c864b0eee00240018653271a096c44888a90a8a003c00b83ef00520ddc7d48933007100360448009004a00347108b0d26421d8c57a80f502ce02c2012c025004f) (ReplayFast.packedGroup 2 0x5500060004006400380320006000802300120de4005833505c618844cb400185c60004013800b0012194c310859707420eac0a987030116027c6b340018cb6002c429800323f6003c00293910166005471d806f033a000421386530c5e0efc06283ab000e006c64b871102861f0c04a400f80f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34652 : (runProg 6 (evenMask 217) (s34652,get4 s34652 0) p34652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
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
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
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
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h84 h86 h88 h90 h94 h96 h98 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7011 u44 44),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R Z4924 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1879,(R Z5636 u106 106),Z1879,Z1879⟩,⟨Z2793,Z6291,Z2793,Z2793⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3848,Z7175,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z967 u84 84),(R (R Z5104 u90 90) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2109,(R (R Z5848 u106 106) u112 112),Z2109,Z2109⟩,⟨Z2972,(R Z6539 u98 98),Z2972,Z2972⟩⟩,⟨⟨(R u104 Z386 104),(R Z4282 u86 86),(R Z7353 u98 98),(R u104 Z386 104)⟩,⟨Z1274,(R (R Z5266 u84 84) u96 96),Z1274,Z1274⟩,⟨(R u46 Z2357 46),Z6031,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u127 Z3153 127),Z6704,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,(R Z4664 u106 106),(R Z7739 u98 98),Z579⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5400 u86 86) u106 106),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2574 113),Z6148,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3323,(R Z6842 u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7051,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z4950 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1920,(R (R Z5728 u96 96) u112 112),Z1920,Z1920⟩,⟨(R u127 Z2841 127),Z6340,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3884,Z7201,(R u65 Z237 65)⟩,⟨Z1032,(R Z5168 u112 112),Z1032,Z1032⟩,⟨(R u46 Z2155 46),(R Z5935 u44 44),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6568 u98 98),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4356 u112 112),Z7431,(R u1 Z426 1)⟩,⟨Z1341,(R (R Z5303 u84 84) u112 112),Z1341,Z1341⟩,⟨(R u46 Z2373 46),(R Z6062 u98 98),(R u46 Z2373 46),(R u46 Z2373 46)⟩,⟨(R u94 Z3212 94),Z6729,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z606,(R Z4734 u84 84),Z7794,Z606⟩,⟨(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),(R (R Z5510 u90 90) u96 96),(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1547 u86 86) u90 90) 94) u96 96)⟩,⟨(R u113 Z2636 113),Z6182,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,Z6881,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,Z7105,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5008 u96 96) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1960,Z5791,Z1960,Z1960⟩,⟨Z2886,(R Z6431 u44 44),Z2886,Z2886⟩⟩,⟨⟨Z291,(R Z4068 u90 90),(R Z7248 u98 98),Z291⟩,⟨Z1086,(R (R Z5200 u84 84) u86 86),Z1086,Z1086⟩,⟨Z2240,Z5972,Z2240,Z2240⟩,⟨Z3086,Z6608,Z3086,Z3086⟩⟩,⟨⟨Z475,Z4480,(R Z7600 u44 44),Z475⟩,⟨Z1389,(R (R Z5335 u86 86) u90 90),Z1389,Z1389⟩,⟨(R u49 Z2518 49),Z6091,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z6756,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4780 u84 84) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1629 u30 30),(R Z5556 u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6216 u44 44),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3498,Z6909,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R Z7136 u98 98),(R u65 Z118 65)⟩,⟨Z917,Z5054,Z917,Z917⟩,⟨(R u104 Z2066 104),(R (R Z5819 u106 106) u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2921 49),Z6470,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4196 u84 84),(R Z7284 u44 44),(R u79 Z335 79)⟩,⟨(R u88 Z1218 88),(R (R Z5234 u84 84) u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2339,Z6006,Z2339,Z2339⟩,⟨Z3114,Z6664,Z3114,Z3114⟩⟩,⟨⟨Z512,Z4604,(R Z7655 u44 44),Z512⟩,⟨Z1406,(R (R Z5368 u86 86) u96 96),Z1406,Z1406⟩,⟨(R u113 Z2540 113),Z6112,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),(R Z6788 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,Z4870,Z708,Z708⟩,⟨Z1783,(R (R Z5582 u90 90) u112 112),Z1783,Z1783⟩,⟨(R u113 Z2744 113),(R Z6254 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R Z6972 u98 98),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R Z7029 u44 44),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R (R Z4930 u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,(R Z5680 u106 106),Z1894,Z1894⟩,⟨(R Z2802 u86 86),Z6304,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z194,Z3861,Z7180,Z194⟩,⟨Z974,Z5118,Z974,Z974⟩,⟨(R Z2131 u106 106),(R Z5853 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2987,(R Z6548 u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u104 Z392 104),(R Z4294 u86 86),Z7367,(R u104 Z392 104)⟩,⟨(R Z1286 u90 90),(R (R Z5281 u84 84) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u46 Z2361 46),Z6036,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3164 127),Z6710,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4680 u112 112),(R Z7746 u98 98),(R Z590 u44 44)⟩,⟨(R Z1471 u30 30),(R (R Z5408 u86 86) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2597 49),Z6159,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z6847 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,Z7062,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R Z4971 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u46 Z1929 46),(R (R (R Z5734 u96 96) u106 106) u112 112),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u127 Z2850 127),Z6348,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,(R Z3982 u84 84),(R Z7222 u44 44),Z247⟩,⟨Z1046,(R Z5175 u106 106),Z1046,Z1046⟩,⟨(R Z2214 u44 44),Z5956,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3037 63),Z6579,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4390 u90 90),(R Z7450 u98 98),(R u65 Z441 65)⟩,⟨Z1364,(R Z5311 u84 84),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6067,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3221 94),(R Z6738 u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z610,Z4742,(R Z7835 u44 44),Z610⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z5525 u90 90) u106 106),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u36 Z2657 36),(R Z6194 u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3437,(R Z6891 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,Z7110,(R u65 Z66 65)⟩,⟨Z864,(R Z5022 u106 106),Z864,Z864⟩,⟨(R Z2001 u40 40),(R (R Z5798 u106 106) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2892 88),Z6440,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z297 u86 86),Z4098,(R Z7254 u98 98),(R Z297 u86 86)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R (R Z5204 u84 84) u86 86) u112 112),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z5981,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3099,Z6619,Z3099,Z3099⟩⟩,⟨⟨Z482,(R Z4500 u112 112),(R Z7624 u44 44),Z482⟩,⟨Z1394,(R Z5340 u86 86),Z1394,Z1394⟩,⟨(R u113 Z2527 113),Z6096,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z6763,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4792 u86 86) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5561 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),Z6226,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3519,Z6916,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,Z7150,(R u65 Z129 65)⟩,⟨Z934,(R (R Z5062 u84 84) u96 96),Z934,Z934⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5831,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u49 Z2932 49),(R Z6475 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4204 u84 84),Z7291,(R u79 Z344 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5240 u84 84) u106 106),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2343 u110 110),(R Z6011 u44 44),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3118,Z6671,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z531 15),(R Z4608 u112 112),(R Z7662 u44 44),(R u15 Z531 15)⟩,⟨Z1410,(R (R Z5372 u86 86) u96 96),Z1410,Z1410⟩,⟨(R u49 Z2544 49),Z6122,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R Z6813 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4885 u106 106) u112 112),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1811,(R Z5591 u106 106),Z1811,Z1811⟩,⟨Z2767,Z6264,Z2767,Z2767⟩,⟨Z3589,(R Z6977 u44 44),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7038,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4934 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,(R Z5690 u106 106),Z1900,Z1900⟩,⟨Z2806,Z6316,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z206 1),Z3868,Z7187,(R u1 Z206 1)⟩,⟨Z984,(R (R Z5144 u96 96) u112 112),Z984,Z984⟩,⟨(R u46 Z2141 46),(R Z5864 u112 112),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2991,(R Z6558 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u104 Z397 104),(R Z4310 u86 86),Z7395,(R u104 Z397 104)⟩,⟨Z1292,(R (R Z5285 u84 84) u106 106),Z1292,Z1292⟩,⟨(R u46 Z2365 46),Z6042,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3177,Z6714,Z3177,Z3177⟩⟩,⟨⟨Z595,Z4704,(R (R Z7760 u44 44) u98 98),Z595⟩,⟨(R u94 Z1481 94),(R Z5415 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2621 113),Z6164,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,Z6855,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,Z7070,(R u1 Z37 1)⟩,⟨(R u79 Z785 79),(R Z4978 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u46 Z1933 46),(R Z5740 u96 96),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2860,(R Z6412 u98 98),Z2860,Z2860⟩⟩,⟨⟨Z267,(R Z4024 u106 106),(R Z7228 u98 98),Z267⟩,⟨Z1065,Z5186,Z1065,Z1065⟩,⟨Z2223,Z5962,Z2223,Z2223⟩,⟨(R u127 Z3051 127),Z6590,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4426 u96 96),(R Z7481 u44 44),(R u65 Z450 65)⟩,⟨Z1371,(R (R Z5316 u86 86) u96 96),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6072,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),Z6745,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z614,(R Z4751 u84 84),(R Z7847 u44 44),Z614⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5537 u90 90) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2667 36),Z6199,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3463,Z6898,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z7116,Z88⟩,⟨Z886,Z5034,Z886,Z886⟩,⟨(R u104 Z2007 104),(R Z5807 u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2900 88),(R Z6453 u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z308 15),Z4112,Z7262,(R u15 Z308 15)⟩,⟨(R u88 Z1156 88),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R Z5990 u98 98),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨Z3106,Z6624,Z3106,Z3106⟩⟩,⟨⟨Z486,(R Z4530 u96 96),(R Z7643 u98 98),Z486⟩,⟨Z1398,(R (R Z5348 u86 86) u112 112),Z1398,Z1398⟩,⟨(R u113 Z2531 113),Z6102,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),Z6770,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,(R (R Z4819 u90 90) u106 106),Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5567 u90 90) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2724,Z6231,Z2724,Z2724⟩,⟨Z3536,Z6929,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3826,Z7162,Z158⟩,⟨Z939,(R Z5071 u84 84),Z939,Z939⟩,⟨Z2083,(R Z5838 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6484,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4228 u84 84) u106 106),Z7331,(R Z375 u40 40)⟩,⟨Z1236,(R (R Z5254 u84 84) u112 112),Z1236,Z1236⟩,⟨(R u46 Z2349 46),Z6020,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3122,(R Z6680 u44 44),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z545 79),Z4630,Z7677,(R u79 Z545 79)⟩,⟨Z1414,(R Z5387 u86 86),Z1414,Z1414⟩,⟨(R u49 Z2548 49),(R Z6132 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3274 63),Z6820,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4907 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1815 u100 100),(R (R Z5604 u96 96) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2774,(R Z6275 u44 44),Z2774,Z2774⟩,⟨Z3613,(R Z6992 u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,Z7044,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),(R (R Z4941 u86 86) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,(R Z5722 u96 96),Z1912,Z1912⟩,⟨(R u63 Z2826 63),(R Z6330 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,Z7193,(R u65 Z226 65)⟩,⟨(R Z996 u24 24),Z5160,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2145,(R Z5870 u112 112),Z2145,Z2145⟩,⟨(R Z3013 u90 90),(R Z6563 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4344 u106 106),Z7425,(R u1 Z414 1)⟩,⟨Z1302,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1302,Z1302⟩,⟨(R u46 Z2369 46),Z6051,(R u46 Z2369 46),(R u46 Z2369 46)⟩,⟨(R u46 Z3194 46),(R Z6721 u98 98),(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨Z602,(R Z4716 u112 112),(R Z7767 u98 98),Z602⟩,⟨Z1492,(R Z5447 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2632 113),Z6171,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,Z6873,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z7098,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4989,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1943,(R (R Z5747 u96 96) u112 112),Z1943,Z1943⟩,⟨(R (R Z2882 u24 24) u40 40),Z6418,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z275,(R Z4054 u84 84),(R Z7233 u44 44),Z275⟩,⟨(R Z1074 u86 86),(R (R Z5195 u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2231,Z5967,Z2231,Z2231⟩,⟨(R u127 Z3062 127),Z6596,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z462,Z4448,Z7576,Z462⟩,⟨Z1382,(R (R Z5328 u86 86) u90 90),Z1382,Z1382⟩,⟨(R u49 Z2510 49),(R Z6082 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),Z6751,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4773 u84 84) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5541 u90 90) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u100 100),Z6210,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3491,Z6904,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R Z7131 u98 98),(R u1 Z104 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5039 u106 106),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2016,(R Z5813 u112 112),Z2016,Z2016⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6459,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),Z4172,Z7270,(R u15 Z320 15)⟩,⟨(R u88 Z1162 88),(R (R Z5229 u84 84) u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u46 Z2303 46),Z5995,(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨Z3110,(R Z6654 u44 44),Z3110,Z3110⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4542 u96 96),(R Z7649 u98 98),(R (R Z508 u90 90) u106 106)⟩,⟨Z1402,(R (R Z5364 u86 86) u96 96),Z1402,Z1402⟩,⟨(R u113 Z2535 113),Z6107,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),Z6778,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4842 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1765,(R (R Z5571 u90 90) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6242,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,(R Z6941 u44 44),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z162,Z3831,Z7170,Z162⟩,⟨Z961,(R Z5079 u86 86),Z961,Z961⟩,⟨Z2104,(R Z5844 u106 106),Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R Z6534 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4244 u84 84),(R Z7338 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1256,(R (R Z5262 u84 84) u96 96),Z1256,Z1256⟩,⟨(R u46 Z2353 46),Z6026,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u63 Z3128 63),(R Z6686 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4653 u106 106),Z7685,(R u79 Z556 79)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5393 u86 86) u112 112),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2568 113),Z6138,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3317,Z6826,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z737 15),(R Z4917 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1828 36),Z5623,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2779,Z6284,Z2779,Z2779⟩,⟨Z3617,(R Z6999 u98 98),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,Z7014,(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R (R Z4926 u84 84) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,(R Z5643 u112 112),Z1885,Z1885⟩,⟨Z2796,Z6292,Z2796,Z2796⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3854,Z7176,(R (R Z191 u84 84) u100 100)⟩,⟨Z969,(R (R Z5108 u90 90) u106 106),Z969,Z969⟩,⟨Z2121,(R (R Z5849 u106 106) u112 112),Z2121,Z2121⟩,⟨Z2981,(R Z6540 u98 98),Z2981,Z2981⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4284 u86 86),(R Z7356 u98 98),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1282 u90 90),(R (R Z5267 u84 84) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2358 46),Z6032,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3154 127),Z6706,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4668 u106 106),(R Z7740 u98 98),(R Z587 u44 44)⟩,⟨Z1447,(R (R Z5401 u86 86) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2576 113),(R Z6150 u44 44),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,(R (R Z6843 u44 44) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,Z7052,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R Z4966 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1922,(R Z5729 u96 96),Z1922,Z1922⟩,⟨(R u127 Z2846 127),Z6343,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,Z7215,(R u65 Z238 65)⟩,⟨Z1037,(R Z5172 u106 106),Z1037,Z1037⟩,⟨Z2156,Z5946,Z2156,Z2156⟩,⟨Z3018,Z6571,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R Z4372 u90 90),Z7432,(R u65 Z434 65)⟩,⟨Z1343,(R (R Z5307 u84 84) u112 112),Z1343,Z1343⟩,⟨(R u46 Z2374 46),(R Z6063 u98 98),(R u46 Z2374 46),(R u46 Z2374 46)⟩,⟨Z3214,Z6731,Z3214,Z3214⟩⟩,⟨⟨Z607,(R Z4735 u86 86),Z7795,Z607⟩,⟨(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R (R Z5514 u90 90) u106 106),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1548 u86 86) u90 90) 94) u96 96)⟩,⟨Z2645,Z6184,Z2645,Z2645⟩,⟨Z3418,Z6882,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,Z7106,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5009 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1966 104),(R Z5792 u112 112),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2888 104),(R Z6432 u44 44),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z294 u86 86),Z4072,(R Z7249 u98 98),(R Z294 u86 86)⟩,⟨Z1095,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1095,Z1095⟩,⟨Z2241,Z5978,Z2241,Z2241⟩,⟨(R Z3092 u44 44),(R Z6610 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z478,Z4482,Z7604,Z478⟩,⟨Z1390,(R (R (R Z5336 u86 86) u90 90) u112 112),Z1390,Z1390⟩,⟨(R u49 Z2524 49),Z6092,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),(R Z6759 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4785 u86 86) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5557 u90 90),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6222,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3500,(R Z6912 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3808,(R Z7140 u44 44),(R u65 Z126 65)⟩,⟨Z922,(R (R Z5057 u84 84) u86 86),Z922,Z922⟩,⟨(R u104 Z2072 104),(R Z5822 u106 106),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u49 Z2927 49),Z6471,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4198 u84 84) u90 90),(R Z7285 u44 44),(R u79 Z340 79)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5236 u84 84) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2340,Z6007,Z2340,Z2340⟩,⟨Z3115,Z6667,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z518 15),(R Z4605 u112 112),Z7657,(R u15 Z518 15)⟩,⟨Z1407,(R (R (R Z5369 u86 86) u96 96) u112 112),Z1407,Z1407⟩,⟨Z2541,Z6118,Z2541,Z2541⟩,⟨(R u63 Z3267 63),Z6790,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4872 u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1791,(R (R Z5583 u90 90) u112 112),Z1791,Z1791⟩,⟨(R u113 Z2745 113),(R Z6255 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,Z6973,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7034,(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R Z4931 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,(R Z5683 u112 112),Z1896,Z1896⟩,⟨(R Z2803 u86 86),(R Z6310 u98 98),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R Z7183 u44 44),(R u1 Z195 1)⟩,⟨Z978,(R Z5139 u96 96),Z978,Z978⟩,⟨(R Z2133 u106 106),Z5856,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2988,(R (R Z6550 u44 44) u98 98),Z2988,Z2988⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4298 u86 86) u112 112),Z7368,(R u88 Z393 88)⟩,⟨Z1287,(R Z5282 u84 84),Z1287,Z1287⟩,⟨(R u46 Z2362 46),Z6038,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u127 Z3165 127),Z6711,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4694 u112 112),(R (R Z7754 u44 44) u98 98),(R Z591 u44 44)⟩,⟨(R u94 Z1478 94),(R (R Z5412 u86 86) u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2598 49),Z6160,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R Z6851 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,Z7065,(R u65 Z34 65)⟩,⟨(R u15 Z766 15),(R (R Z4975 u90 90) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1930,(R (R Z5735 u96 96) u106 106),Z1930,Z1930⟩,⟨(R u127 Z2852 127),Z6402,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z261,(R Z3984 u84 84),Z7224,Z261⟩,⟨Z1048,(R Z5176 u106 106),Z1048,Z1048⟩,⟨Z2217,Z5958,Z2217,Z2217⟩,⟨(R u127 Z3045 127),Z6580,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4400 u90 90),(R Z7451 u98 98),(R u65 Z446 65)⟩,⟨Z1366,(R (R Z5313 u86 86) u90 90),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6068,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3224 u110 110),Z6739,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z611,(R Z4744 u106 106),(R Z7836 u44 44),Z611⟩,⟨(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),(R (R Z5533 u90 90) u96 96),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96),(R (R u94 (R (R Z1552 u86 86) u90 90) 94) u96 96)⟩,⟨(R u36 Z2664 36),(R Z6195 u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,Z7112,(R u65 Z67 65)⟩,⟨Z875,(R Z5025 u112 112),Z875,Z875⟩,⟨(R Z2002 u40 40),(R Z5801 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6442,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z298 u86 86),Z4100,(R Z7255 u98 98),(R Z298 u86 86)⟩,⟨Z1129,(R (R Z5205 u84 84) u86 86),Z1129,Z1129⟩,⟨(R (R Z2291 u106 106) u112 112),Z5982,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3100,Z6620,Z3100,Z3100⟩⟩,⟨⟨Z483,Z4512,(R Z7626 u44 44),Z483⟩,⟨Z1395,(R (R Z5341 u86 86) u96 96),Z1395,Z1395⟩,⟨(R u113 Z2528 113),Z6098,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),Z6764,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4793 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5562 u90 90) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z6227,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,Z6917,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,Z7151,(R u65 Z130 65)⟩,⟨Z935,(R Z5064 u84 84),Z935,Z935⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z5832 u112 112),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u113 Z2940 113),(R Z6476 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4210 u84 84) u96 96),Z7292,(R u79 Z346 79)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5241 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2344 u110 110),(R Z6012 u44 44),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3119,Z6672,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z539 79),Z4617,Z7664,(R u79 Z539 79)⟩,⟨Z1411,(R (R Z5383 u86 86) u106 106),Z1411,Z1411⟩,⟨(R u49 Z2545 49),Z6123,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),Z6815,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4888 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),(R Z5599 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2768,Z6271,Z2768,Z2768⟩,⟨Z3591,Z6979,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7040,(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R Z4935 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1905,(R (R Z5718 u96 96) u106 106),Z1905,Z1905⟩,⟨(R u63 Z2814 63),Z6320,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3874,Z7189,(R u1 Z213 1)⟩,⟨Z985,(R Z5145 u96 96),Z985,Z985⟩,⟨(R u46 Z2142 46),(R Z5865 u112 112),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z2992,(R Z6559 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4320,Z7411,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1296,(R Z5287 u84 84),Z1296,Z1296⟩,⟨(R u46 Z2366 46),Z6043,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3182,Z6715,Z3182,Z3182⟩⟩,⟨⟨Z599,Z4708,(R (R Z7761 u44 44) u98 98),Z599⟩,⟨(R u94 Z1482 94),(R Z5418 u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2622 113),Z6166,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,Z6860,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3704,Z7081,(R u1 Z38 1)⟩,⟨(R u79 Z786 79),(R Z4980 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1934,(R Z5741 u96 96),Z1934,Z1934⟩,⟨Z2870,Z6414,Z2870,Z2870⟩⟩,⟨⟨Z269,Z4032,Z7229,Z269⟩,⟨(R Z1070 u86 86),(R Z5189 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2224,Z5963,Z2224,Z2224⟩,⟨(R u127 Z3056 127),Z6591,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4438,Z7486,(R u65 Z452 65)⟩,⟨Z1375,(R (R Z5320 u86 86) u106 106),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6078,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),Z6747,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z615,(R (R Z4768 u84 84) u86 86),(R Z7848 u44 44),Z615⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5538 u90 90) u96 96) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2669,Z6200,Z2669,Z2669⟩,⟨Z3465,Z6899,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,Z7117,(R u1 Z91 1)⟩,⟨Z887,(R Z5036 u106 106),Z887,Z887⟩,⟨(R u104 Z2009 104),Z5810,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6454 u98 98),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4126 u86 86),Z7263,(R u15 Z309 15)⟩,⟨(R u88 Z1158 88),(R (R Z5226 u84 84) u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2295,(R Z5991 u98 98),Z2295,Z2295⟩,⟨Z3107,Z6626,Z3107,Z3107⟩⟩,⟨⟨Z496,(R Z4536 u96 96),(R Z7644 u98 98),Z496⟩,⟨Z1399,(R Z5350 u86 86),Z1399,Z1399⟩,⟨(R u113 Z2532 113),Z6103,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3258 127),(R Z6774 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z671,(R Z4821 u90 90),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6232,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3538,Z6934,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3828,(R Z7164 u44 44),(R u36 Z159 36)⟩,⟨Z940,(R Z5072 u84 84),Z940,Z940⟩,⟨Z2084,(R (R Z5839 u106 106) u112 112),Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6487,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4232 u84 84),(R Z7333 u98 98),(R (R Z376 u24 24) u40 40)⟩,⟨Z1242,(R (R Z5259 u84 84) u96 96),Z1242,Z1242⟩,⟨(R u46 Z2350 46),Z6022,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3123,(R Z6682 u44 44),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z550 79),(R Z4634 u112 112),(R Z7679 u44 44),(R u79 Z550 79)⟩,⟨Z1418,(R Z5388 u86 86),Z1418,Z1418⟩,⟨(R u49 Z2549 49),Z6134,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),Z6821,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4910 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R Z5605 u96 96),Z1817,Z1817⟩,⟨Z2776,(R Z6276 u44 44),Z2776,Z2776⟩,⟨Z3614,(R Z6993 u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,Z7047,(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R Z4943 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1913,(R Z5723 u96 96),Z1913,Z1913⟩,⟨(R u127 Z2834 127),(R Z6331 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,Z7194,(R u65 Z227 65)⟩,⟨Z1023,(R Z5161 u112 112),Z1023,Z1023⟩,⟨Z2146,(R Z5871 u112 112),Z2146,Z2146⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6564 u98 98),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4348,Z7426,(R u1 Z415 1)⟩,⟨Z1303,(R (R Z5295 u84 84) u106 106),Z1303,Z1303⟩,⟨(R u46 Z2370 46),Z6052,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R Z3199 u30 30),Z6722,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z603,(R Z4720 u112 112),Z7773,Z603⟩,⟨Z1493,(R Z5477 u112 112),Z1493,Z1493⟩,⟨(R u113 Z2633 113),Z6172,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R Z6875 u44 44),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,Z7101,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5003 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u46 Z1944 46),(R (R Z5748 u96 96) u112 112),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6420,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z282,(R Z4056 u84 84),Z7235,Z282⟩,⟨Z1075,(R (R Z5196 u84 84) u86 86),Z1075,Z1075⟩,⟨Z2236,Z5968,Z2236,Z2236⟩,⟨(R u127 Z3063 127),Z6599,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z471,(R Z4454 u112 112),Z7577,Z471⟩,⟨Z1383,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1383,Z1383⟩,⟨(R u49 Z2511 49),(R Z6083 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),Z6752,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4775 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5552 u90 90) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2695 u84 84),Z6212,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3493,Z6905,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R (R Z7132 u44 44) u98 98),(R u65 Z115 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5047 u112 112),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2029,Z5814,Z2029,Z2029⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6460,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4176 u112 112),(R Z7278 u44 44),(R u79 Z328 79)⟩,⟨(R u88 Z1165 88),(R (R (R Z5231 u84 84) u90 90) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u46 Z2304 46),Z5996,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3111,(R Z6655 u44 44),Z3111,Z3111⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4546 u96 96),(R Z7650 u98 98),(R (R Z509 u90 90) u106 106)⟩,⟨Z1403,(R (R Z5365 u86 86) u96 96),Z1403,Z1403⟩,⟨(R u113 Z2536 113),Z6108,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3262 127),Z6781,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z702,(R Z4850 u96 96),Z702,Z702⟩,⟨(R u36 Z1770 36),(R (R Z5573 u90 90) u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2738 113),Z6244,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,Z6943,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z172,Z3832,Z7171,Z172⟩,⟨(R Z964 u84 84),(R (R Z5081 u86 86) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2105,(R Z5845 u106 106),Z2105,Z2105⟩,⟨(R u113 Z2958 113),(R Z6535 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z380,(R Z4246 u84 84),Z7340,Z380⟩,⟨Z1259,(R (R Z5263 u84 84) u96 96),Z1259,Z1259⟩,⟨(R u46 Z2354 46),Z6027,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u63 Z3140 63),(R Z6687 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4656 u106 106),Z7686,(R u79 Z557 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5397 u86 86) u106 106),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2569 113),Z6139,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,Z6827,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z739 15),Z4919,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1834 36),(R Z5628 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2781,Z6286,Z2781,Z2781⟩,⟨Z3618,(R Z7004 u44 44),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,Z7026,(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R Z4928 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1892,(R (R Z5656 u96 96) u106 106),Z1892,Z1892⟩,⟨Z2800,Z6298,Z2800,Z2800⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3858,(R Z7178 u98 98),(R (R Z192 u84 84) u100 100)⟩,⟨Z972,(R (R Z5111 u90 90) u112 112),Z972,Z972⟩,⟨Z2128,(R Z5851 u106 106),Z2128,Z2128⟩,⟨Z2984,(R Z6546 u98 98),Z2984,Z2984⟩⟩,⟨⟨Z390,(R (R Z4286 u86 86) u106 106),(R Z7359 u98 98),Z390⟩,⟨(R Z1283 u90 90),(R (R Z5278 u84 84) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u46 Z2359 46),Z6034,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u127 Z3162 127),Z6707,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4672 u106 106),(R (R Z7743 u44 44) u98 98),(R Z588 u44 44)⟩,⟨Z1465,(R (R Z5402 u86 86) u106 106),Z1465,Z1465⟩,⟨(R Z2593 u98 98),(R Z6151 u44 44),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3325,(R Z6845 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,Z7056,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R (R Z4968 u90 90) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,(R Z5730 u96 96),Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6344,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,(R Z7217 u98 98),(R u65 Z239 65)⟩,⟨Z1038,(R Z5173 u106 106),Z1038,Z1038⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6572,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4376 u90 90),Z7433,(R u65 Z437 65)⟩,⟨Z1344,(R (R Z5308 u84 84) u112 112),Z1344,Z1344⟩,⟨Z2401,(R Z6064 u98 98),Z2401,Z2401⟩,⟨(R u94 Z3216 94),Z6735,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z608,(R Z4737 u90 90),(R Z7810 u44 44),Z608⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R Z5517 u90 90) u112 112),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨Z2647,Z6186,Z2647,Z2647⟩,⟨Z3420,Z6884,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R Z7108 u98 98),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5010 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5796 u106 106),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u88 Z2889 88),Z6438,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z295,(R Z4078 u96 96),(R Z7251 u98 98),Z295⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5202 u84 84) u86 86),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2278,Z5979,Z2278,Z2278⟩,⟨(R Z3094 u44 44),(R Z6611 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z480,(R Z4488 u106 106),Z7611,Z480⟩,⟨Z1392,(R (R Z5337 u86 86) u90 90),Z1392,Z1392⟩,⟨(R u113 Z2525 113),Z6094,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),Z6761,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4788 u86 86) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1659,(R Z5558 u90 90),Z1659,Z1659⟩,⟨Z2700,Z6223,Z2700,Z2700⟩,⟨Z3510,Z6914,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,Z7142,(R u65 Z127 65)⟩,⟨Z925,(R (R Z5059 u84 84) u90 90),Z925,Z925⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z5824 u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨(R u49 Z2929 49),Z6472,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4200 u84 84) u90 90),(R Z7286 u44 44),(R u79 Z341 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5238 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2341,Z6008,Z2341,Z2341⟩,⟨Z3116,Z6668,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z519 15),(R Z4606 u112 112),Z7658,(R u15 Z519 15)⟩,⟨Z1408,(R (R Z5370 u86 86) u96 96),Z1408,Z1408⟩,⟨(R u49 Z2542 49),Z6119,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),Z6791,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4879 u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1808,(R Z5584 u90 90),Z1808,Z1808⟩,⟨Z2750,(R Z6256 u98 98),Z2750,Z2750⟩,⟨Z3578,Z6974,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7036,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R Z4932 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,(R Z5688 u106 106),Z1897,Z1897⟩,⟨(R Z2804 u86 86),(R Z6311 u98 98),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3864,Z7185,(R u1 Z200 1)⟩,⟨Z979,(R (R Z5141 u96 96) u106 106),Z979,Z979⟩,⟨(R Z2134 u106 106),(R Z5859 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2989,(R (R Z6551 u44 44) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4300 u86 86) u112 112),Z7387,(R u104 Z394 104)⟩,⟨Z1290,(R Z5283 u84 84),Z1290,Z1290⟩,⟨(R u46 Z2363 46),Z6039,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u127 Z3166 127),Z6712,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z593,(R Z4696 u112 112),(R Z7756 u98 98),Z593⟩,⟨(R u94 Z1479 94),(R (R Z5413 u86 86) u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2607 49),Z6162,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3372,Z6853,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3699,Z7067,Z35⟩,⟨(R u15 Z767 15),(R Z4976 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1931,(R (R Z5736 u96 96) u106 106),Z1931,Z1931⟩,⟨Z2855,(R Z6410 u98 98),Z2855,Z2855⟩⟩,⟨⟨Z262,Z4004,Z7225,Z262⟩,⟨Z1063,(R Z5177 u106 106),Z1063,Z1063⟩,⟨Z2218,Z5959,Z2218,Z2218⟩,⟨(R u127 Z3049 127),(R Z6583 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4406 u90 90) u112 112),Z7458,(R u65 Z447 65)⟩,⟨Z1369,(R Z5314 u86 86),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6070,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z6742,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z612,(R Z4747 u112 112),Z7841,Z612⟩,⟨Z1553,(R (R Z5534 u90 90) u96 96),Z1553,Z1553⟩,⟨Z2665,(R Z6196 u98 98),Z2665,Z2665⟩,⟨Z3460,Z6895,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R Z7113 u44 44),(R u65 Z69 65)⟩,⟨Z879,Z5027,Z879,Z879⟩,⟨(R u104 Z2004 104),Z5802,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2897 104),Z6446,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4106 u112 112),(R Z7256 u98 98),(R Z299 u86 86)⟩,⟨(R Z1153 u24 24),(R (R Z5206 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2292 u100 100) u106 106),Z5983,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3101,Z6622,Z3101,Z3101⟩⟩,⟨⟨Z484,(R Z4522 u96 96),Z7631,Z484⟩,⟨Z1396,(R Z5343 u86 86),Z1396,Z1396⟩,⟨(R u113 Z2529 113),Z6099,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3255 127),Z6767,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4795 u86 86) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5564 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2717 49),Z6228,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3525,Z6920,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z139,Z3817,(R Z7158 u44 44),Z139⟩,⟨Z936,(R (R Z5066 u84 84) u106 106),Z936,Z936⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5833 u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u113 Z2943 113),Z6482,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,(R Z4220 u84 84),Z7295,Z349⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5243 u84 84) u112 112),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2345 u110 110),Z6018,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3120,(R Z6678 u44 44),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z543 79),Z4620,Z7665,(R u79 Z543 79)⟩,⟨Z1412,(R Z5385 u86 86),Z1412,Z1412⟩,⟨(R u49 Z2546 49),(R Z6130 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),Z6817,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4894 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1813 u100 100),(R Z5600 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2769,Z6272,Z2769,Z2769⟩,⟨Z3593,Z6980,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7041,(R u65 Z22 65)⟩,⟨(R u79 Z753 79),(R Z4936 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1906,(R Z5720 u96 96),Z1906,Z1906⟩,⟨(R u63 Z2815 63),Z6326,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,Z7190,(R u65 Z221 65)⟩,⟨Z986,(R Z5146 u96 96),Z986,Z986⟩,⟨(R u46 Z2143 46),Z5867,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3002,(R Z6560 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4326 u96 96),Z7422,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1297,(R (R Z5288 u84 84) u112 112),Z1297,Z1297⟩,⟨(R u46 Z2367 46),Z6044,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3188,Z6716,Z3188,Z3188⟩⟩,⟨⟨Z600,(R Z4710 u112 112),(R (R Z7762 u44 44) u98 98),Z600⟩,⟨(R u94 Z1483 94),(R (R Z5424 u90 90) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2623 113),Z6168,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,Z6861,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,Z7095,(R u1 Z39 1)⟩,⟨(R u79 Z789 79),Z4983,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u46 Z1941 46),(R (R Z5743 u96 96) u112 112),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R Z2880 u40 40),Z6415,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z270,(R Z4034 u112 112),Z7230,Z270⟩,⟨(R Z1071 u86 86),(R (R Z5193 u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2229,Z5964,Z2229,Z2229⟩,⟨(R u127 Z3057 127),Z6592,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,Z4440,(R Z7568 u98 98),Z455⟩,⟨Z1376,(R (R Z5323 u86 86) u112 112),Z1376,Z1376⟩,⟨(R (R Z2479 u40 40) u44 44),Z6079,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3239 63),Z6748,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z616,(R (R Z4770 u84 84) u90 90),Z616,Z616⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5539 u90 90) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,Z6202,Z2678,Z2678⟩,⟨Z3488,Z6900,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R Z7128 u98 98),(R u1 Z92 1)⟩,⟨Z888,(R Z5037 u106 106),Z888,Z888⟩,⟨(R u104 Z2010 104),(R Z5811 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2902 104),(R Z6455 u98 98),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4148 u96 96),Z7264,(R u15 Z315 15)⟩,⟨(R u88 Z1159 88),(R (R Z5227 u84 84) u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u46 Z2300 46),(R Z5992 u98 98),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3108,Z6627,Z3108,Z3108⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4538 u96 96) u112 112),(R Z7646 u98 98),(R Z506 u90 90)⟩,⟨Z1400,(R (R Z5352 u86 86) u96 96),Z1400,Z1400⟩,⟨(R u113 Z2533 113),Z6104,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3259 127),Z6776,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z676,(R (R Z4822 u90 90) u112 112),Z676,Z676⟩,⟨(R u36 Z1723 36),(R (R Z5569 u90 90) u106 106),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2731 113),Z6234,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3539,(R Z6936 u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3829,(R Z7165 u44 44),(R u36 Z160 36)⟩,⟨Z941,(R (R Z5074 u86 86) u90 90),Z941,Z941⟩,⟨Z2095,(R Z5842 u106 106),Z2095,Z2095⟩,⟨(R u113 Z2953 113),Z6491,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4238 u84 84) u112 112),Z7334,(R (R Z377 u24 24) u40 40)⟩,⟨Z1247,(R (R Z5260 u84 84) u96 96),Z1247,Z1247⟩,⟨(R u46 Z2351 46),Z6023,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3124,(R Z6683 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),(R Z4636 u112 112),(R Z7680 u44 44),(R u79 Z551 79)⟩,⟨Z1430,(R Z5389 u86 86),Z1430,Z1430⟩,⟨(R u49 Z2550 49),Z6135,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),Z6823,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4912,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1821 36),(R Z5606 u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2777,Z6282,Z2777,Z2777⟩,⟨Z3615,(R (R Z6996 u44 44) u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R Z7048 u44 44),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R (R Z4945 u86 86) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1918,(R Z5724 u96 96),Z1918,Z1918⟩,⟨(R u127 Z2837 127),Z6338,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R Z7197 u44 44),(R u65 Z232 65)⟩,⟨Z1025,Z5164,Z1025,Z1025⟩,⟨(R u46 Z2153 46),Z5886,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6566 u98 98),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4352,Z7428,(R u1 Z421 1)⟩,⟨Z1304,(R (R Z5297 u84 84) u106 106),Z1304,Z1304⟩,⟨(R u46 Z2371 46),Z6054,(R u46 Z2371 46),(R u46 Z2371 46)⟩,⟨Z3208,Z6723,Z3208,Z3208⟩⟩,⟨⟨Z604,Z4724,(R Z7788 u44 44),Z604⟩,⟨Z1499,(R Z5489 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2634 113),Z6174,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,(R Z6876 u44 44),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R Z7102 u44 44),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5004 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1953 104),(R Z5750 u96 96),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6428,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z284,(R Z4060 u86 86),Z7236,Z284⟩,⟨Z1082,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1082,Z1082⟩,⟨Z2237,Z5970,Z2237,Z2237⟩,⟨Z3068,Z6600,Z3068,Z3068⟩⟩,⟨⟨Z472,(R Z4456 u112 112),(R Z7591 u98 98),Z472⟩,⟨Z1387,(R (R Z5331 u86 86) u90 90),Z1387,Z1387⟩,⟨(R u49 Z2514 49),(R Z6084 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R Z6754 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4777 u84 84) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5554 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6214 u44 44),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3495,(R Z6907 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R Z7134 u98 98),(R u65 Z116 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5051 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2059 104),(R Z5817 u106 106),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2912,Z6463,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),Z4188,Z7280,(R u79 Z331 79)⟩,⟨Z1174,(R (R Z5232 u84 84) u90 90),Z1174,Z1174⟩,⟨Z2312,Z5999,Z2312,Z2312⟩,⟨Z3112,(R Z6656 u44 44),Z3112,Z3112⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4552 u96 96),(R Z7651 u98 98),(R (R Z510 u90 90) u106 106)⟩,⟨Z1404,(R (R (R Z5366 u86 86) u96 96) u106 106),Z1404,Z1404⟩,⟨(R u113 Z2537 113),Z6110,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),(R Z6783 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4852 u96 96) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u36 Z1771 36),(R (R Z5577 u90 90) u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2739 113),Z6246,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z6959,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3842,Z7172,(R Z188 u84 84)⟩,⟨(R Z965 u84 84),(R (R Z5084 u86 86) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2107,(R Z5846 u106 106),Z2107,Z2107⟩,⟨Z2961,(R Z6536 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4259 u86 86) u90 90),Z7341,(R u88 Z382 88)⟩,⟨Z1260,(R (R (R Z5264 u84 84) u96 96) u112 112),Z1260,Z1260⟩,⟨(R u46 Z2355 46),Z6028,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u127 Z3151 127),(R Z6688 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z562,(R (R Z4657 u106 106) u112 112),(R Z7735 u98 98),Z562⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5398 u86 86) u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2571 113),Z6140,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3320,Z6828,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4921 u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z5630,Z1871,Z1871⟩,⟨Z2787,Z6287,Z2787,Z2787⟩,⟨Z3619,Z7006,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z7028 u44 44),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R Z4929 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1893,(R Z5676 u112 112),Z1893,Z1893⟩,⟨(R Z2801 u86 86),Z6302,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3860,Z7179,(R (R Z193 u84 84) u100 100)⟩,⟨Z973,(R Z5116 u96 96),Z973,Z973⟩,⟨(R Z2130 u106 106),(R Z5852 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2986,(R Z6547 u98 98),Z2986,Z2986⟩⟩,⟨⟨(R u88 Z391 88),(R Z4292 u86 86),(R Z7361 u98 98),(R u88 Z391 88)⟩,⟨(R Z1285 u90 90),(R Z5280 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u46 Z2360 46),Z6035,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u127 Z3163 127),Z6708,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4676,(R Z7745 u98 98),(R Z589 u44 44)⟩,⟨(R Z1470 u30 30),(R (R Z5404 u86 86) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2594,Z6158,Z2594,Z2594⟩,⟨Z3326,(R Z6846 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R Z7058 u98 98),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R Z4970 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1924,(R (R Z5733 u96 96) u106 106),Z1924,Z1924⟩,⟨(R u127 Z2849 127),Z6346,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z3980,Z7218,Z244⟩,⟨Z1044,(R (R Z5174 u106 106) u112 112),Z1044,Z1044⟩,⟨(R Z2212 u44 44),Z5955,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3025 63),Z6578,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4378 u90 90) u96 96),(R Z7444 u98 98),(R u65 Z440 65)⟩,⟨Z1345,(R (R Z5309 u84 84) u112 112),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6066,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3218 94),Z6736,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z609,(R Z4740 u96 96),Z7815,Z609⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5519 u90 90),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u36 Z2655 36),Z6188,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3434,Z6889,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7109,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5011 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z5797 u106 106),Z1977,Z1977⟩,⟨(R u104 Z2891 104),Z6439,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z296 u86 86),Z4092,(R (R Z7252 u44 44) u98 98),(R Z296 u86 86)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5203 u84 84) u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z5980,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R Z3096 u44 44),(R Z6612 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z481,(R Z4498 u112 112),Z7622,Z481⟩,⟨Z1393,(R (R Z5339 u86 86) u90 90),Z1393,Z1393⟩,⟨(R u113 Z2526 113),Z6095,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z6762,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4790 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5559 u90 90) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),Z6224,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,Z6915,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,Z7144,(R u65 Z128 65)⟩,⟨Z926,(R Z5060 u84 84),Z926,Z926⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R Z5828 u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨(R u49 Z2930 49),(R Z6474 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4202 u84 84),Z7290,(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5239 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2342 u110 110),(R Z6010 u44 44),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3117,Z6670,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z525 15),(R Z4607 u112 112),Z7659,(R u15 Z525 15)⟩,⟨Z1409,(R (R Z5371 u86 86) u96 96),Z1409,Z1409⟩,⟨(R u49 Z2543 49),Z6120,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),Z6806,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4884 u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1809,(R Z5585 u90 90),Z1809,Z1809⟩,⟨Z2753,Z6260,Z2753,Z2753⟩,⟨Z3585,Z6976,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7037,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R Z4933 u84 84) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1899,(R (R Z5689 u106 106) u112 112),Z1899,Z1899⟩,⟨(R Z2805 u86 86),(R Z6312 u98 98),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z201 1),Z3866,Z7186,(R u1 Z201 1)⟩,⟨Z980,(R Z5143 u96 96),Z980,Z980⟩,⟨Z2135,(R Z5863 u112 112),Z2135,Z2135⟩,⟨Z2990,(R (R Z6552 u44 44) u98 98),Z2990,Z2990⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4302 u86 86),(R Z7389 u44 44),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1291,(R Z5284 u84 84),Z1291,Z1291⟩,⟨(R u46 Z2364 46),Z6040,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3175,Z6713,Z3175,Z3175⟩⟩,⟨⟨Z594,Z4700,(R Z7758 u98 98),Z594⟩,⟨(R u94 Z1480 94),(R (R Z5414 u86 86) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2610 49),Z6163,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,Z6854,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3701,Z7069,(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R Z4977 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u46 Z1932 46),(R (R Z5737 u96 96) u106 106),(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨Z2859,(R Z6411 u98 98),Z2859,Z2859⟩⟩,⟨⟨Z263,(R Z4006 u96 96),Z7226,Z263⟩,⟨Z1064,(R Z5183 u112 112),Z1064,Z1064⟩,⟨Z2219,Z5960,Z2219,Z2219⟩,⟨(R u127 Z3050 127),(R Z6584 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4408 u90 90) u112 112),Z7459,(R u65 Z449 65)⟩,⟨Z1370,(R Z5315 u86 86),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6071,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6743 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z613,Z4750,(R Z7846 u44 44),Z613⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5535 u90 90) u96 96) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2666 36),Z6198,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3462,(R Z6896 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3761,Z7115,(R Z87 u98 98)⟩,⟨Z885,(R Z5032 u112 112),Z885,Z885⟩,⟨(R u104 Z2006 104),(R Z5803 u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2898 88),Z6448,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z300,(R Z4108 u112 112),(R Z7260 u44 44),Z300⟩,⟨(R Z1154 u24 24),(R (R Z5222 u84 84) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2293 u100 100) u112 112),Z5984,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3105,Z6623,Z3105,Z3105⟩⟩,⟨⟨Z485,(R (R Z4528 u96 96) u106 106),Z7632,Z485⟩,⟨Z1397,(R (R Z5345 u86 86) u106 106),Z1397,Z1397⟩,⟨(R u113 Z2530 113),Z6100,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),(R Z6769 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4797 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5566 u90 90) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6230,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,Z6923,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z7160,Z141⟩,⟨Z937,(R (R Z5069 u84 84) u112 112),Z937,Z937⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),(R Z5834 u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨(R u113 Z2946 113),Z6483,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,(R Z4224 u84 84),Z7304,Z353⟩,⟨Z1235,(R Z5245 u84 84),Z1235,Z1235⟩,⟨Z2347,Z6019,Z2347,Z2347⟩,⟨Z3121,(R Z6679 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z544 79),(R Z4624 u106 106),(R Z7673 u44 44),(R u79 Z544 79)⟩,⟨Z1413,(R (R Z5386 u86 86) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2547 49),(R Z6131 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R Z6819 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4905 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1814 u100 100),(R (R Z5601 u96 96) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2773,(R Z6274 u44 44),Z2773,Z2773⟩,⟨Z3595,Z6981,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R Z7043 u98 98),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R (R Z4938 u86 86) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R (R Z5721 u96 96) u112 112),Z1911,Z1911⟩,⟨(R u63 Z2820 63),Z6328,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3877,(R Z7192 u98 98),(R u65 Z225 65)⟩,⟨Z990,(R Z5158 u106 106),Z990,Z990⟩,⟨Z2144,(R Z5869 u112 112),Z2144,Z2144⟩,⟨(R Z3012 u106 106),(R Z6562 u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z406,Z4340,(R Z7424 u98 98),Z406⟩,⟨Z1298,(R (R Z5293 u84 84) u106 106),Z1298,Z1298⟩,⟨(R u46 Z2368 46),Z6050,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u46 Z3189 46),Z6719,(R u46 Z3189 46),(R u46 Z3189 46)⟩⟩,⟨⟨Z601,(R Z4712 u112 112),(R Z7766 u98 98),Z601⟩,⟨Z1490,(R Z5436 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2624 113),Z6170,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3394,Z6871,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7097 u98 98),(R u1 Z40 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4987 u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u46 Z1942 46),(R Z5744 u96 96),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2881 u24 24),Z6416,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z272,(R Z4036 u112 112),Z7232,Z272⟩,⟨(R Z1072 u86 86),(R (R (R Z5194 u84 84) u86 86) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2230,Z5966,Z2230,Z2230⟩,⟨(R u127 Z3061 127),Z6595,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,(R Z4444 u106 106),(R Z7573 u44 44),Z459⟩,⟨Z1377,(R (R Z5327 u86 86) u90 90),Z1377,Z1377⟩,⟨(R u49 Z2509 49),Z6080,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),Z6749,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z617,(R Z4771 u84 84),Z617,Z617⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5540 u90 90) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,Z6204,Z2684,Z2684⟩,⟨Z3489,Z6901,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z7129 u98 98),(R u1 Z100 1)⟩,⟨Z889,(R (R Z5038 u106 106) u112 112),Z889,Z889⟩,⟨Z2015,(R Z5812 u112 112),Z2015,Z2015⟩,⟨(R u88 Z2903 88),(R Z6456 u98 98),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4164 u106 106),Z7269,(R u15 Z318 15)⟩,⟨(R u88 Z1161 88),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u46 Z2301 46),Z5994,(R u46 Z2301 46),(R u46 Z2301 46)⟩,⟨Z3109,Z6628,Z3109,Z3109⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4540 u96 96) u112 112),(R (R Z7647 u44 44) u98 98),(R Z507 u106 106)⟩,⟨Z1401,(R (R Z5356 u86 86) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2534 113),Z6106,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),Z6777,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u46 Z689 46),(R Z4824 u90 90),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1737,(R (R Z5570 u90 90) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2732 113),Z6236,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,Z6937,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3830,(R Z7166 u44 44),(R u36 Z161 36)⟩,⟨Z960,(R (R Z5077 u86 86) u96 96),Z960,Z960⟩,⟨Z2096,(R (R Z5843 u106 106) u112 112),Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6492,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4240 u84 84) u112 112),Z7335,(R (R Z378 u24 24) u40 40)⟩,⟨Z1248,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1248,Z1248⟩,⟨(R u46 Z2352 46),Z6024,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u63 Z3127 63),(R Z6684 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4652 u106 106),(R Z7681 u44 44),(R u79 Z555 79)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5390 u86 86) u106 106),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2551 49),Z6136,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),(R Z6824 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4914 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1822 36),(R Z5621 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2778,Z6283,Z2778,Z2778⟩,⟨Z3616,(R Z6998 u98 98),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,Z7050,(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R (R Z4948 u86 86) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1919,(R (R Z5725 u96 96) u106 106),Z1919,Z1919⟩,⟨(R u127 Z2840 127),Z6339,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,Z7199,(R u65 Z233 65)⟩,⟨Z1031,(R Z5165 u106 106),Z1031,Z1031⟩,⟨(R u46 Z2154 46),Z5902,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6567 u98 98),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4354 u112 112),(R Z7429 u44 44),(R u1 Z424 1)⟩,⟨Z1308,(R (R Z5299 u84 84) u112 112),Z1308,Z1308⟩,⟨(R u46 Z2372 46),Z6056,(R u46 Z2372 46),(R u46 Z2372 46)⟩,⟨(R u94 Z3210 94),Z6728,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z605,Z4732,(R Z7790 u44 44),Z605⟩,⟨(R u94 Z1536 94),(R Z5509 u90 90),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2635 113),Z6176,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,(R Z6877 u44 44),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,Z7104,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5005 u96 96) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1954 104),(R Z5789 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6430 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z288,Z4064,Z7237,Z288⟩,⟨Z1083,(R (R Z5199 u84 84) u86 86),Z1083,Z1083⟩,⟨Z2238,Z5971,Z2238,Z2238⟩,⟨Z3071,Z6607,Z3071,Z3071⟩⟩,⟨⟨Z473,(R Z4470 u96 96),(R Z7596 u98 98),Z473⟩,⟨Z1388,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1388,Z1388⟩,⟨(R u49 Z2515 49),Z6090,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),Z6755,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4779 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5555 u90 90) u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6215 u44 44),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3496,Z6908,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R Z7135 u98 98),(R u65 Z117 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5052 u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 Z2060 104),(R Z5818 u106 106),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u49 Z2920 49),Z6464,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4192 u84 84) u86 86),Z7282,(R u79 Z334 79)⟩,⟨Z1181,(R (R Z5233 u84 84) u90 90),Z1181,Z1181⟩,⟨Z2338,Z6000,Z2338,Z2338⟩,⟨Z3113,Z6663,Z3113,Z3113⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4596 u106 106),Z7654,(R (R Z511 u90 90) u106 106)⟩,⟨Z1405,(R (R Z5367 u86 86) u96 96),Z1405,Z1405⟩,⟨(R u113 Z2538 113),Z6111,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),Z6784,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4855 u96 96) u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1782,(R (R Z5581 u90 90) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2743 113),Z6248,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,Z6970,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3847,Z7173,(R Z189 u100 100)⟩,⟨(R Z966 u84 84),Z5093,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2108,(R (R Z5847 u106 106) u112 112),Z2108,Z2108⟩,⟨Z2965,(R Z6538 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4270 u86 86) u96 96),Z7342,(R u104 Z383 104)⟩,⟨Z1273,(R (R Z5265 u84 84) u96 96),Z1273,Z1273⟩,⟨(R u46 Z2356 46),Z6030,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u127 Z3152 127),Z6703,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z565,(R (R Z4660 u106 106) u112 112),(R (R Z7736 u44 44) u98 98),Z565⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5399 u86 86) u106 106) u112 112),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2572 113),Z6146,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3322,(R Z6840 u98 98),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4923 u84 84) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,(R Z5633 u106 106),Z1873,Z1873⟩,⟨Z2790,Z6290,Z2790,Z2790⟩,⟨Z3620,Z7007,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34652 ok34652)
