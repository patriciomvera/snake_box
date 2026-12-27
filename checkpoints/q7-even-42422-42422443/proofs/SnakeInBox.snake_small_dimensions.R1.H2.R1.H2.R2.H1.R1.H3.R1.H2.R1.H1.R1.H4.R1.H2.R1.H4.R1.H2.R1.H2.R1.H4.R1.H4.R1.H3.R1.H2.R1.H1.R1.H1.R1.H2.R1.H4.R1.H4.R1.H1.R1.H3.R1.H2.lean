import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s36253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 8707809040083765051412) (lf 57349)) (node (lf 2751782949) (lf 927837185984806936) (lf 2751782949) (lf 2751782949)) (node (lf 7315628107) (lf 981897975981359182) (lf 7315628107) (lf 7315628107)) (node (lf 138554371817700) (lf 945864779774967878) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 92918464454791) (lf 107214061174830) (lf 828753598686363686) (lf 92918464454791)) (node (lf 7583686697) (lf 1008908577555300380) (lf 7583686697) (lf 7583686697)) (node (lf 8929188018558074372242) (lf 74774576095240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298289549712696230074) (lf 8707529810309797806088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422724115) (lf 1117010366271782998) (lf 7453331383668640809016) (lf 3422724115)) (node (lf 1515577) (lf 7896161319033439420456) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 1062972117538930708) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 819734304535265296) (lf 8707854102468317904964) (lf 778273)) (node (lf 1564859) (lf 1135007169977516086) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 936853737799548978) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 6936714443421567451156) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 927831143100301328) (lf 7231925407792333471780) (lf 1335435)) (node (lf 12416524453) (lf 1135009369000722456) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 1117009263874408532) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852679219) (lf 1062960569982378058) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 954870335600754742) (lf 8117504232420335550502) (lf 11476787339)) (node (lf 133602945163411) (lf 963886874261880860) (lf 133602945163411) (lf 133602945163411)) (node (lf 5704818709) (lf 1004410478438940684) (lf 5704818709) (lf 5704818709)) (node (lf 141304224522429) (lf 7453232278088559411208) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 46731190542357) (lf 756683904919994384) (lf 7674755362948341383224) (lf 46731190542357)) (node (lf 8120639513) (lf 1116985074618597416) (lf 8120639513) (lf 8120639513)) (node (lf 6510321749) (lf 891817740586237988) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 7231871351402665394188) (lf 3457297) (lf 3457297))) (node (node (lf 1564823) (lf 7822347307946563190800) (lf 8707854109065387671632) (lf 1564823)) (node (lf 15369674949) (lf 1116994970222854202) (lf 15369674949) (lf 15369674949)) (node (lf 7315693605) (lf 1004413779926663224) (lf 7315693605) (lf 7315693605)) (node (lf 3457359) (lf 6789167512429386874900) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9463472261) (lf 10939269144) (lf 7674692301558441803812) (lf 9463472261)) (node (lf 129205167055019) (lf 1008922871206674456) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465169) (lf 122607492390962) (lf 5436465169) (lf 5436465169)) (node (lf 8121147479) (lf 115461539659858) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 117660831105088) (lf 6936804531906789441586) (lf 5301723143)) (node (lf 7852154901) (lf 138546787516444) (lf 7852154901) (lf 7852154901)) (node (lf 1761367) (lf 76973599350796) (lf 1761367) (lf 1761367)) (node (lf 115457138689183988937637950) (lf 828737106011947016) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642887) (lf 837748699420655632) (lf 7674728343549600366652) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 954858784151830574) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553297944788) (lf 90167738884132) (lf 138553297944788) (lf 138553297944788)) (node (lf 3195173) (lf 8117396131735627300876) (lf 3195173) (lf 3195173))) (node (node (lf 15100813457) (lf 9298122862643030704144) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 113257214492736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892551) (lf 1004417078730031164) (lf 1892551) (lf 1892551)) (node (lf 3473755) (lf 7674674278363839266836) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10134560903) (lf 13086752796) (lf 8117504231320823922724) (lf 10134560903)) (node (lf 129754989936780) (lf 963862685005709340) (lf 129754989936780) (lf 129754989936780)) (node (lf 102158438020456222141603906) (lf 860290892048072712) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130745) (lf 7305541231908302716936) (lf 16712130745) (lf 16712130745))) (node (node (lf 44531361882121) (lf 1135020368882270286) (lf 8707746006181656166450) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 837761897184313384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256153) (lf 882786897200971796) (lf 6510256153) (lf 6510256153)) (node (lf 2105473) (lf 8707773004689676255240) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 8264898028930557345808) (lf 990895279899902012) (lf 12550627467)) (node (lf 4362575931) (lf 8265105211006091182126) (lf 4362575931) (lf 4362575931)) (node (lf 141302345474209) (lf 860285396771553322) (lf 141302345474209) (lf 141302345474209)) (node (lf 3359031) (lf 891789699818504204) (lf 3359031) (lf 3359031))) (node (node (lf 30239724216359) (lf 136347495137304) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 123152819290176) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1004417079266902084) (lf 7181262891) (lf 7181262891)) (node (lf 3457393) (lf 8117450179329202356244) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 1062930883705405460) (lf 155659)) (node (lf 2751782921) (lf 95665028186136) (lf 2751782921) (lf 2751782921)) (node (lf 7315529797) (lf 9150593980134220103758) (lf 7315529797) (lf 7315529797)) (node (lf 7449731119) (lf 1062958370959122502) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731907717) (lf 981880387217866798) (lf 846767997195878438) (lf 9731907717)) (node (lf 4362412049) (lf 113254932676636) (lf 4362412049) (lf 4362412049)) (node (lf 6241820755) (lf 1004384090159480844) (lf 6241820755) (lf 6241820755)) (node (lf 68727329235005) (lf 6789140484234552836104) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10134659219) (lf 1008926176385433690) (lf 8707709980683172020280) (lf 10134659219)) (node (lf 8120639543) (lf 9298113868637915480104) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029609626) (lf 860278799299035172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 8707529812508821061644) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 7822257235954015617040) (lf 7748569368537659473990) (lf 188431)) (node (lf 96718788228421268288241696) (lf 8265096208204882935862) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 990896933328093234) (lf 1990887) (lf 1990887)) (node (lf 3293509) (lf 7674584206371291693076) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 963877532305375248) (lf 8707664933691781955620) (lf 7158066364012550996100)) (node (lf 1400875) (lf 119852807749656) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 1008923971792142422) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 945870283775557712) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 107214598438966) (lf 1062940779310055462) (lf 13624500363)) (node (lf 1089971177395601554) (lf 1117009263874179100) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045589) (lf 909804096918732812) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153060609606779068) (lf 747672312719130632) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10000416900) (lf 79169132363792) (lf 7748569360841078079544) (lf 10000416900)) (node (lf 66524279021593) (lf 819750793988456494) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321693) (lf 936853736860024868) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 7674611223571009454092) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627507527822) (lf 927820695592353808) (lf 1062964968565866578) (lf 8191210140627507527822)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 1062954527768805432) (lf 1941733) (lf 1941733)) (node (lf 3162451) (lf 6789203541226405904404) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000375941) (lf 117658683621400) (lf 7674728330355460833316) (lf 10000375941)) (node (lf 11476967565) (lf 117655261069336) (lf 11476967565) (lf 11476967565)) (node (lf 7584096337) (lf 860268901815189512) (lf 7584096337) (lf 7584096337)) (node (lf 16712130775) (lf 1062970465587028060) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 10939662400) (lf 8707691962986127622194) (lf 11745239183)) (node (lf 3825508373) (lf 7822203205952626606120) (lf 3825508373) (lf 3825508373)) (node (lf 1108007568553951430) (lf 860278798225293332) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105567) (lf 8117414143935113560072) (lf 2105567) (lf 2105567))) (node (node (lf 31337759285257) (lf 1008885487810871312) (lf 882808888842813500) (lf 31337759285257)) (node (lf 103916399648923) (lf 95665028333614) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 860288695038050342) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 7305757406889440149516) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 9150593946049359642640) (lf 352291) (lf 352291)) (node (lf 1712327) (lf 981901273039798336) (lf 1712327) (lf 1712327)) (node (lf 16577781927) (lf 1062954528037240892) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 828743703081713684) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208417415) (lf 119859854393372) (lf 945846089486581796) (lf 11208417415)) (node (lf 3154436111) (lf 1116985074618007580) (lf 3154436111) (lf 3154436111)) (node (lf 120410953392339) (lf 1004410478170505224) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389615707) (lf 8707493781512778776584) (lf 8389615707) (lf 8389615707))) (node (node (lf 79724190736521) (lf 1008922875703066708) (lf 891810590539431986) (lf 79724190736521)) (node (lf 101717107957911) (lf 963862685005905960) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054145634328) (lf 1004411578487455764) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8658067521) (lf 8707800026287440527368) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537050976269) (lf 6715398548333900709904) (lf 891820486144081988) (lf 33537050976269)) (node (lf 8389107771) (lf 981880383795314734) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564941984) (lf 1004406082405629994) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359035) (lf 8707773006888699510796) (lf 3359035) (lf 3359035))) (node (node (lf 96218610196615) (lf 837761893560287256) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 138546787516480) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726059) (lf 1004423676336767044) (lf 15906726059) (lf 15906726059)) (node (lf 3277173) (lf 8707754996888236507156) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 7674593222366639472676) (lf 1204357)) (node (lf 31338833158153) (lf 927841584031383576) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315529741) (lf 8265105231896812109908) (lf 7315529741) (lf 7315529741)) (node (lf 16040911023) (lf 1004417079669555274) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 95668451278894) (lf 8117450189224807006246) (lf 2885787659)) (node (lf 1369129474180055056) (lf 123151745286172) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 51132995624981) (lf 860285394758287372) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672658288700) (lf 7453223270889304653832) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013723795) (lf 123156241973344) (lf 7674728341350577111096) (lf 12013723795)) (node (lf 31339772715033) (lf 9150548923247225389096) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321755) (lf 1004400584444756004) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 6936714439023520940044) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 927820693310537744) (lf 8117504252211544850506) (lf 1319055)) (node (lf 614467) (lf 8265123229802647207990) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 97864320278578) (lf 1925315) (lf 1925315)) (node (lf 3260743) (lf 738671710534139924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 89619862257680) (lf 7305739405685070168100) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 138546787123224) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297862) (lf 1135024762163953750) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1126035163082014898) (lf 1062963868517261392) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1946296333) (lf 954870335869190202) (lf 6936804527508742930474) (lf 1946296333)) (node (lf 3825623077) (lf 117655261069340) (lf 3825623077) (lf 3825623077)) (node (lf 117112149942421) (lf 945832893937762316) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056891) (lf 7674647250169005228040) (lf 1056891) (lf 1056891))) (node (node (lf 116558232961156) (lf 981863889643962384) (lf 8117513249515194957880) (lf 116558232961156)) (node (lf 136351858475176) (lf 7822257252446690033710) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556701) (lf 945846088077295652) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490077) (lf 8707664920497642422284) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 8265096187314162008080) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 963872582355566650) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 101162855161912) (lf 15906676901) (lf 15906676901)) (node (lf 3342675) (lf 7674647256766074994708) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221666949) (lf 123158389325848) (lf 7674737337554715590692) (lf 13221666949)) (node (lf 15906201741) (lf 1117015860944044056) (lf 15906201741) (lf 15906201741)) (node (lf 12396716473473078771728) (lf 1004392885984198664) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781975) (lf 129750157590623) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 138551552344128) (lf 8117414167024857743410) (lf 11745222791)) (node (lf 7852236837) (lf 9297942731852075089960) (lf 7852236837) (lf 7852236837)) (node (lf 9076798001593970114710) (lf 860285395295158292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056415) (lf 7674728314962298044424) (lf 2056415) (lf 2056415))) (node (node (lf 3825410057) (lf 6420223621556246741008) (lf 8117477222917199183932) (lf 3825410057)) (node (lf 102816351084699) (lf 8043708253324154880046) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 1004410480183771174) (lf 1827035) (lf 1827035)) (node (lf 3326247) (lf 8707709956493916209164) (lf 3326247) (lf 3326247))) (node (node (lf 1400995) (lf 9298275985030361579536) (lf 1400995) (lf 1400995)) (node (lf 14027366537) (lf 1135023662652096576) (lf 14027366537) (lf 14027366537)) (node (lf 1892521) (lf 122608163913788) (lf 1892521) (lf 1892521)) (node (lf 3490145) (lf 7674692292762348781588) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 138551552344092) (lf 8707628905994274553894) (lf 1122313)) (node (lf 131403384938639) (lf 927837185984806940) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410819158163) (lf 1004413776705437704) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980599019) (lf 6567707497755597504520) (lf 16980599019) (lf 16980599019))) (node (node (lf 114909770817677) (lf 1117009266760155220) (lf 8117504239017405317170) (lf 114909770817677)) (node (lf 100617327796375) (lf 1116985074618204200) (lf 100617327796375) (lf 100617327796375)) (node (lf 104575551798932480008470554) (lf 1004417076045676564) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8657969249) (lf 990866692597579784) (lf 8657969249) (lf 8657969249))) (node (node (lf 85835946946058649289785356) (lf 7895990169053459496976) (lf 8707773037675025088580) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 1116988373153480750) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 860288695843356722) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 936825696092291084) (lf 3350935) (lf 3350935))) (node (node (lf 100617059360903) (lf 963862685005709336) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 8265096221399022469198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 107764958265412) (lf 16846250155) (lf 16846250155)) (node (lf 3408249) (lf 8117477200926966628372) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204359) (lf 878297594512916496) (lf 8707628904894762926116) (lf 1204359)) (node (lf 101716168335497) (lf 1116992771199516696) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315628045) (lf 8265123246295321624660) (lf 7315628045) (lf 7315628045)) (node (lf 7584194641) (lf 990902981514461258) (lf 7584194641) (lf 7584194641))) (node (node (lf 9597722763) (lf 1135002774548742190) (lf 8707755006783841157158) (lf 9597722763)) (node (lf 3959873587) (lf 963883575726948380) (lf 3959873587) (lf 3959873587)) (node (lf 6241820741) (lf 860290892316508172) (lf 6241820741) (lf 6241820741)) (node (lf 139105067180221) (lf 738665113464373256) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161436819) (lf 136350381572208) (lf 882806689819557944) (lf 14161436819)) (node (lf 4362543129) (lf 9298140890235679752232) (lf 4362543129) (lf 4362543129)) (node (lf 51133398294557) (lf 1004406082002976804) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326217) (lf 8117306059743079727116) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 1008885487811166224) (lf 8707854105766852788298) (lf 1269903)) (node (lf 1663171) (lf 963872580610555962) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1004406083345154104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391821) (lf 7748380189865518874644) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630618117) (lf 13086457880) (lf 8707691955289546227748) (lf 4630618117)) (node (lf 12550758539) (lf 1008919572671741976) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 1117015860944175200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566549) (lf 990907379560972370) (lf 8389566549) (lf 8389566549))) (node (node (lf 79174300680324) (lf 1135014320964337722) (lf 7674728333653995716650) (lf 79174300680324)) (node (lf 4094058517) (lf 123152819290140) (lf 4094058517) (lf 4094058517)) (node (lf 120960574963860) (lf 1062954524816015372) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007735) (lf 7231952413996934955016) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 1134986279256260624) (lf 990893080876646456) (lf 5838675991)) (node (lf 16644513960) (lf 837765195719196718) (lf 16644513960) (lf 16644513960)) (node (lf 139103053766869) (lf 1062954526426628132) (lf 139103053766869) (lf 139103053766869)) (node (lf 3440927) (lf 7305739392490930634764) (lf 3440927) (lf 3440927))) (node (node (lf 6509830169) (lf 8043744265628499492880) (lf 6509830169) (lf 6509830169)) (node (lf 13893165191) (lf 1116994970223247418) (lf 13893165191) (lf 13893165191)) (node (lf 7986798663) (lf 1004410481660166204) (lf 7986798663) (lf 7986798663)) (node (lf 3293529) (lf 6936804515414115024916) (lf 3293529) (lf 3293529)))) (node (node (node (lf 2617319431) (lf 138551552344088) (lf 8117477209723059650596) (lf 2617319431)) (node (lf 15906349197) (lf 783718697226534940) (lf 15906349197) (lf 15906349197)) (node (lf 15101206673) (lf 1004400582565707784) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 6567671468958578475016) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1008919579315667022) (lf 7453367409167124955186) (lf 1187857)) (node (lf 1499191) (lf 9297978760649094119464) (lf 1499191) (lf 1499191)) (node (lf 8120967255) (lf 1004403881905946644) (lf 8120967255) (lf 8120967255)) (node (lf 2023615) (lf 8707754990291166740488) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 7600815242275805528080) (lf 8707800054874742849596) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 8265096203806836424750) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321745) (lf 1062972118746890278) (lf 6510321745) (lf 6510321745)) (node (lf 3309867) (lf 8117450174931155845132) (lf 3309867) (lf 3309867))) (node (node (lf 11342749829) (lf 116553869918232) (lf 11342749829) (lf 11342749829)) (node (lf 1663051) (lf 1117010363385823296) (lf 1663051) (lf 1663051)) (node (lf 2039977) (lf 909834889686761540) (lf 2039977) (lf 2039977)) (node (lf 3178861) (lf 846758101591228436) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9740061023700435124228) (lf 92369916395560) (lf 801732000922091558) (lf 9740061023700435124228)) (node (lf 1071961176664227982) (lf 1116988373152940060) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092909203) (lf 990866691188293640) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315707) (lf 7305577260705321746440) (lf 16846315707) (lf 16846315707))) (node (node (lf 936836693155233932) (lf 1008923975214694486) (lf 990889782341763122) (lf 936836693155233932)) (node (lf 9076653869361651925158) (lf 8265069178910537269288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 990873288258060308) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050849) (lf 6789068428839538032652) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663780156267462668) (lf 9150368766067990708240) (lf 936856482417868868) (lf 85837127663780156267462668)) (node (lf 532543) (lf 954863182198341686) (lf 532543) (lf 532543)) (node (lf 942115) (lf 882810542271004722) (lf 942115) (lf 942115)) (node (lf 3473729) (lf 6125057704176870785044) (lf 3473729) (lf 3473729))) (node (node (lf 8486285992611741450374) (lf 1134999473395925016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436432397) (lf 963883577471844430) (lf 5436432397) (lf 5436432397)) (node (lf 8389533805) (lf 909835982755938374) (lf 8389533805) (lf 8389533805)) (node (lf 3187075) (lf 8117504222524730900500) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 945837293393559572) (lf 90117)) (node (lf 31338833174565) (lf 954858784151683096) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241738765) (lf 9150566958536455831630) (lf 6241738765) (lf 6241738765)) (node (lf 1957999) (lf 990900782491205702) (lf 1957999) (lf 1957999))) (node (node (lf 9731907719) (lf 927848737299611694) (lf 7231970444888118886438) (lf 9731907719)) (node (lf 4362461201) (lf 102262098051100) (lf 4362461201) (lf 4362461201)) (node (lf 8929206032956583854226) (lf 122604674252808) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2072701) (lf 666607519426314248) (lf 2072701) (lf 2072701))) (node (node (lf 5570207763) (lf 1117010368419266646) (lf 7674692312553558081592) (lf 5570207763)) (node (lf 4362543159) (lf 8265096200508301541416) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029675210) (lf 105013293514772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 7674512144379207122956) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 9150404794865009737744) (lf 990899677946413124) (lf 221207)) (node (lf 1564855) (lf 8043708257722201391158) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 936846585403932722) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 7231862348601457147924) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 927848735286345744) (lf 7305712384087305895972) (lf 1597579)) (node (lf 11342749833) (lf 113254932676632) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929465358) (lf 1135023662652325972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332435) (lf 1062972121162809418) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624270987) (lf 1008906383028650038) (lf 8707800042780114944038) (lf 13624270987)) (node (lf 133603213598867) (lf 981901273039798300) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852433429) (lf 891789698409218060) (lf 7852433429) (lf 7852433429)) (node (lf 139104127525053) (lf 7674593206973476683784) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5704458261) (lf 783705503086870544) (lf 8117477220718175928376) (lf 5704458261)) (node (lf 35737953443865) (lf 1134999473396514856) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057749) (lf 1004411579561197604) (lf 68725987057749) (lf 68725987057749)) (node (lf 3277077) (lf 7674593209172499939340) (lf 3277077) (lf 3277077))) (node (node (lf 1826967) (lf 7896134284241535614992) (lf 990906275016179792) (lf 1826967)) (node (lf 14295801989) (lf 1135009369000771642) (lf 14295801989) (lf 14295801989)) (node (lf 7852564549) (lf 936853738202202168) (lf 7852564549) (lf 7852564549)) (node (lf 3490127) (lf 6936741465019331723284) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000343173) (lf 13086752792) (lf 8117414159328276348964) (lf 10000343173)) (node (lf 129204361715851) (lf 116555749425176) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192783) (lf 12818743391) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 115456506323026) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 119859854393408) (lf 7231952437086679138354) (lf 5301985295)) (node (lf 4094107685) (lf 6715398561528040243240) (lf 4094107685) (lf 4094107685)) (node (lf 5839151175) (lf 122604942688268) (lf 5839151175) (lf 5839151175)) (node (lf 2105595) (lf 7231970428395444469768) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 79169132396560) (lf 7748515319844572790844) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 963865983540789294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553499295956) (lf 122606553301028) (lf 138553499295956) (lf 138553499295956)) (node (lf 3260709) (lf 8707691942095406694412) (lf 3260709) (lf 3260709))) (node (node (lf 15033704592) (lf 8265123208911926280208) (lf 15033704592) (lf 15033704592)) (node (lf 14027382981) (lf 1117005965339246656) (lf 14027382981) (lf 14027382981)) (node (lf 1892519) (lf 945859282216828988) (lf 1892519) (lf 1892519)) (node (lf 3490139) (lf 7748461254658811691028) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208302727) (lf 113262784528412) (lf 8707800041680603316260) (lf 11208302727)) (node (lf 129754989887628) (lf 981877083783626780) (lf 129754989887628) (lf 129754989887628)) (node (lf 102157552558725185994768402) (lf 1004406080123928584) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17249018041) (lf 7453115184498247565320) (lf 17249018041) (lf 17249018041))) (node (node (lf 5435957261) (lf 963886879429279828) (lf 882803391284674610) (lf 5435957261)) (node (lf 93696104730989123407757334) (lf 9150422822457658785832) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120868889) (lf 1004410478975811604) (lf 8120868889) (lf 8120868889)) (node (lf 8658067577) (lf 909801899304763400) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 756683909751963664) (lf 1062952873937961020) (lf 14698111115)) (node (lf 35738222026781) (lf 963865985285799982) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345375905) (lf 1004400584847409194) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424567) (lf 7674755338759085572108) (lf 3424567) (lf 3424567))) (node (node (lf 88858040197222780681601030) (lf 138546786828312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416439435) (lf 1117015860944044096) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 945863680263340100) (lf 16040960235) (lf 16040960235)) (node (lf 3482023) (lf 8707745989688981749780) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 6789149506826970382372) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1116988373152940056) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436383245) (lf 9298167932724164952142) (lf 5436383245) (lf 5436383245)) (node (lf 16040943823) (lf 108859436556358) (lf 16040943823) (lf 16040943823))) (node (node (lf 11342520453) (lf 981891932828155950) (lf 7453367402570055188518) (lf 11342520453)) (node (lf 7583834153) (lf 116553870213148) (lf 7583834153) (lf 7583834153)) (node (lf 5704933445) (lf 860277698176778252) (lf 5704933445) (lf 5704933445)) (node (lf 68726792364093) (lf 6936714436824497684488) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10403094675) (lf 119859854573658) (lf 846777892800528440) (lf 10403094675)) (node (lf 35737953558569) (lf 8043744278822639026216) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 1004393987374891044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 666609718449569804) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 837748703044780048) (lf 8117504250012521594950) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 954863184077553718) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 1062954527366152242) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 7748371182666264117268) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 981891930814890000) (lf 801730901410463780) (lf 1089541)) (node (lf 10994520702000933650442) (lf 123151745286168) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405666967751) (lf 9150593984532266614870) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 945870277333106768) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 1116999922186387510) (lf 6936777505910978658346) (lf 7453250302387237781643)) (node (lf 1089973376418857106) (lf 1135023662652096540) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 1004413776973873164) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513899808129212) (lf 8707628889501600137224) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 116558232961156) (lf 927820693310210064) (lf 8117504242315940200504) (lf 116558232961156)) (node (lf 94300641436780481776779288) (lf 819750797209681966) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 68725987057693) (lf 936838888822538276) (lf 68725987057693) (lf 68725987057693)) (node (lf 3391773) (lf 6789203536828359393292) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 9150512881256066826256) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511682) (lf 954865383100809274) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876165) (lf 1062950674377728056) (lf 1876165) (lf 1876165)) (node (lf 3195219) (lf 6936777493816350752788) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11074117765) (lf 117660831105048) (lf 8117450188125295378468) (lf 11074117765)) (node (lf 15906201765) (lf 1117010363385823256) (lf 15906201765) (lf 15906201765)) (node (lf 6510223377) (lf 666607518017028104) (lf 6510223377) (lf 6510223377)) (node (lf 16712130743) (lf 1062972122370768988) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 13087146048) (lf 828760195756130354) (lf 13892722831)) (node (lf 7852204069) (lf 8264925063722461151272) (lf 7852204069) (lf 7852204069)) (node (lf 999917328870719638) (lf 1004393986301149204) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105535) (lf 8707709954294892953608) (lf 2105535) (lf 2105535))) (node (node (lf 1677893641) (lf 79172353622032) (lf 7453376421863937851452) (lf 1677893641)) (node (lf 138001394393267) (lf 1116988373153087534) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 1004403883113906214) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 7453331359479384997900) (lf 3211559) (lf 3211559))) (node (node (lf 417827) (lf 9298167898639304491024) (lf 417827) (lf 417827)) (node (lf 14027382921) (lf 1008922871206674496) (lf 14027382921) (lf 14027382921)) (node (lf 15503777959) (lf 1062972120223285308) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 7231970434992514236436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355901063) (lf 123158389325852) (lf 8707854084876131860516) (lf 13355901063)) (node (lf 96218744414351) (lf 1134999473395925020) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 891787499385962504) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389615675) (lf 630578722407284744) (lf 8389615675) (lf 8389615675))) (node (node (lf 114908697059469) (lf 1008922877850550356) (lf 8707773027779420438578) (lf 114908697059469)) (node (lf 135802102669491) (lf 981877083783823400) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549304248285167640) (lf 909808494965243924) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8658034801) (lf 936823497069035528) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 6862972500923845558288) (lf 7674755369545411149892) (lf 51129237020685)) (node (lf 68723570860061) (lf 1008901981559586862) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005126304) (lf 882810541734133802) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391803) (lf 909804098328018956) (lf 3391803) (lf 3391803))) (node (node (lf 127005338443943) (lf 92363272028184) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 1135043453861691456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 1062957277017636932) (lf 16040943819) (lf 16040943819)) (node (lf 3309941) (lf 891794097865015316) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335429) (lf 107212047581200) (lf 8117315080136474017828) (lf 1335429)) (node (lf 3825541129) (lf 954863182198259736) (lf 3825541129) (lf 3825541129)) (node (lf 7315628101) (lf 963886876006727764) (lf 7315628101) (lf 7315628101)) (node (lf 16040714415) (lf 945866985240674378) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 107214061568046) (lf 8707745999584586399782) (lf 5033271307)) (node (lf 1369155862459121680) (lf 7516717084) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 64327135158341) (lf 1004400582834143244) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672121417788) (lf 7674584199774221926408) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161207443) (lf 123158389456992) (lf 7748515317645549535288) (lf 14161207443)) (node (lf 66524279136297) (lf 9298122875837170237480) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 860288694903832612) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227913) (lf 7231862344203410636812) (lf 3227913) (lf 3227913))) (node (node (lf 1564833) (lf 954842291477413904) (lf 8707800062571324244042) (lf 1564833)) (node (lf 680003) (lf 1116992771199991862) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 122607492825138) (lf 1925283) (lf 1925283)) (node (lf 3293511) (lf 6789149498030877360148) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 107212048302096) (lf 7453313358275015016484) (lf 4630585349)) (node (lf 12550791339) (lf 954876376337989656) (lf 12550791339) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 9298276023513268551766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 1062972121565462608) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887580933094851559428) (lf 1008908582051905594) (lf 7674674290458467172394) (lf 9887580933094851559428)) (node (lf 3825623061) (lf 1008926169741606940) (lf 3825623061) (lf 3825623061)) (node (lf 121510330671253) (lf 990896930777956364) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056887) (lf 8707664918298619166728) (lf 1056887) (lf 1056887))) (node (node (lf 14228299908) (lf 1008885487810838544) (lf 8707809059874974351416) (lf 14228299908)) (node (lf 16644513974) (lf 7896044228741662457902) (lf 16644513974) (lf 16644513974)) (node (lf 8389369885) (lf 1004418176631062564) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 801717707270930444) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 954842293356625936) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 9298122885732774887482) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 122607895478328) (lf 15369543845) (lf 15369543845)) (node (lf 3178841) (lf 7748434233061047418900) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221798021) (lf 13087146008) (lf 8707755005684329529380) (lf 13221798021)) (node (lf 12684927117) (lf 136347495825432) (lf 12684927117) (lf 12684927117)) (node (lf 15101206735) (lf 747672311309844488) (lf 15101206735) (lf 15101206735)) (node (lf 16577781943) (lf 129757338304620) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 954876383787122766) (lf 8707709977384637136946) (lf 13892706439)) (node (lf 7852236821) (lf 819747495453573160) (lf 7852236821) (lf 7852236821)) (node (lf 6510272597) (lf 1004400583371014164) (lf 6510272597) (lf 6510272597)) (node (lf 2056383) (lf 8117450172732132589576) (lf 2056383) (lf 2056383))) (node (node (lf 84626873552489231146975240) (lf 6715371526736136437776) (lf 8707773033276978577468) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 927837188266770478) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 1004411579695415334) (lf 1827031) (lf 1827031)) (node (lf 3162411) (lf 846753703544717324) (lf 3162411) (lf 3162411))) (node (node (lf 1466531) (lf 92361661317144) (lf 1466531) (lf 1466531)) (node (lf 1613961) (lf 981902372551442496) (lf 1613961) (lf 1613961)) (node (lf 2040037) (lf 891820491177246788) (lf 2040037) (lf 2040037)) (node (lf 3514795) (lf 7748479269057321205780) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666230281) (lf 783718705078321192) (lf 6936777503711955402790) (lf 22541666230281)) (node (lf 855780147877691534) (lf 954858784151683100) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133604958691475) (lf 936823495659749384) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980599003) (lf 6789068426640514777096) (lf 16980599003) (lf 16980599003))) (node (node (lf 720655664502898824) (lf 1117009268907638868) (lf 8707800049377184710706) (lf 720655664502898824)) (node (lf 135801968418983) (lf 1134999473396121640) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 945860935041040404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969217) (lf 1062924286635638792) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127537679366701088780) (lf 8043564121643404345360) (lf 909834884653596740) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 1135002771931398190) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 1004403883919212594) (lf 942181) (lf 942181)) (node (lf 3375425) (lf 945832895347048460) (lf 3375425) (lf 3375425))) (node (node (lf 127005875364007) (lf 1008898681950502936) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432453) (lf 954876378217087054) (lf 5436432453) (lf 5436432453)) (node (lf 15772246187) (lf 107759924928580) (lf 15772246187) (lf 15772246187)) (node (lf 3424633) (lf 8707773011286746021908) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335431) (lf 878301992559493136) (lf 765702104391434276) (lf 1335431)) (node (lf 12416524455) (lf 102258876825624) (lf 12416524455) (lf 12416524455)) (node (lf 12249124504285802479628) (lf 1008922872280514644) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13577380161132323242064) (lf 990902975072010314) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10403029131) (lf 1135014320159031342) (lf 7674755353052736733222) (lf 10403029131)) (node (lf 3691405331) (lf 981897974504865820) (lf 3691405331) (lf 3691405331)) (node (lf 7852499029) (lf 1004406080392364044) (lf 7852499029) (lf 7852499029)) (node (lf 139105067049149) (lf 6789149491433807593480) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7748434236364146507923) (lf 136352529055856) (lf 7674737348549831868472) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 1008898683024703528) (lf 8120705081) (lf 8120705081)) (node (lf 8389369947) (lf 882810541331480612) (lf 8389369947) (lf 8389369947)) (node (lf 3178765) (lf 8707601870102859120652) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 79172353916944) (lf 1062960570519355466) (lf 1564827)) (node (lf 1728707) (lf 981886979388473402) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 882810542673657912) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 8707610881700160389140) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 95668450738200) (lf 828752499174735908) (lf 2483200005)) (node (lf 15772115115) (lf 113257214492696) (lf 15772115115) (lf 15772115115)) (node (lf 1712209) (lf 1135030259722092640) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 990907373118521426) (lf 7852564565) (lf 7852564565))) (node (node (lf 3154255887) (lf 113262784528448) (lf 8707746001783609655338) (lf 3154255887)) (node (lf 7852236851) (lf 1117015860944044060) (lf 7852236851) (lf 7852236851)) (node (lf 117112082825364) (lf 1062926485121916940) (lf 117112082825364) (lf 117112082825364)) (node (lf 1007727) (lf 7453313342881852227592) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 756683904920027152) (lf 1062950674914705464) (lf 12282159251)) (node (lf 1531963) (lf 9150422825756193669166) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 1062939679261450276) (lf 139103322218709) (lf 139103322218709)) (node (lf 3490079) (lf 7453313345080875483148) (lf 3490079) (lf 3490079))) (node (node (lf 4362346513) (lf 8265105194513416765456) (lf 4362346513) (lf 4362346513)) (node (lf 15503909063) (lf 954876376337989696) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 1004411581171810364) (lf 6912794663) (lf 6912794663)) (node (lf 3359067) (lf 7231952420594004721684) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 95668450738204) (lf 8707773020082839044132) (lf 4764803079)) (node (lf 103365502861452) (lf 837761893560287260) (lf 103365502861452) (lf 103365502861452)) (node (lf 123159329751184) (lf 860288693024784392) (lf 123159329751184) (lf 123159329751184)) (node (lf 8658034805) (lf 6789032397843495747592) (lf 8658034805) (lf 8658034805))) (node (node (lf 1140973581) (lf 113260637323342) (lf 7674728338052042227762) (lf 1140973581)) (node (lf 31339772796967) (lf 837761893963087912) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272537) (lf 860290892853379092) (lf 6510272537) (lf 6510272537)) (node (lf 1958111) (lf 891787500795248648) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 7822176171160722800656) (lf 936852084371357756) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 954858786031042606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095471648) (lf 105014501474342) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178801) (lf 8707745985290935238668) (lf 3178801) (lf 3178801))) (node (node (lf 15369314469) (lf 117653515763736) (lf 15369314469) (lf 15369314469)) (node (lf 6107553867) (lf 1008926169741606976) (lf 6107553867) (lf 6107553867)) (node (lf 136354878750888) (lf 909834883244310596) (lf 136354878750888) (lf 136354878750888)) (node (lf 3244397) (lf 7453367392674450538516) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740061028098481635332) (lf 878301994572759086) (lf 6936804525309719674918) (lf 9740061028098481635332)) (node (lf 8781505959233624260750) (lf 1135002771930857500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361344659) (lf 1004423672310235144) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846250203) (lf 7453151213295266594824) (lf 16846250203) (lf 16846250203))) (node (node (lf 936836693155233928) (lf 1008923977362178134) (lf 1062947376379822130) (lf 936836693155233928)) (node (lf 9076653869361651925142) (lf 927833889731887144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 1004423673115541524) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018081) (lf 6936642381429482881036) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736230924) (lf 9297942718657935556624) (lf 8117513256112264724548) (lf 85837127663781805736230924)) (node (lf 516155) (lf 1008906378532094006) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 882803389875388466) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506497) (lf 6272631656766815633428) (lf 3506497) (lf 3506497))) (node (node (lf 8486322021408760414342) (lf 819750793317302296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241738821) (lf 9150548944137946316878) (lf 6241738821) (lf 6241738821)) (node (lf 13429788193594314408036) (lf 1004413780866187334) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3219847) (lf 8707800032884510294036) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 8707854076080038838292) (lf 90119)) (node (lf 22542605918217) (lf 963865983540641816) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315480589) (lf 9298140911126400680014) (lf 7315480589) (lf 7315480589)) (node (lf 7584211023) (lf 990900776048754758) (lf 7584211023) (lf 7584211023))) (node (node (lf 11342520455) (lf 954870335063883822) (lf 7674692302657953431590) (lf 11342520455)) (node (lf 7583834159) (lf 1116994970222805020) (lf 7583834159) (lf 7583834159)) (node (lf 8929206034056095482002) (lf 860268902083624972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329366109) (lf 6125057697579801018376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570256915) (lf 1135024766928781398) (lf 7748479288848530505784) (lf 5570256915)) (node (lf 3825655849) (lf 954855487496159272) (lf 3825655849) (lf 3825655849)) (node (lf 8191345281055680184474) (lf 81371645861908) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260675) (lf 7748299120674179547148) (lf 3260675) (lf 3260675))) (node (node (lf 221199) (lf 9297978747454954586128) (lf 1062957271984472132) (lf 221199)) (node (lf 1564847) (lf 8265069186607118663734) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 945860937054306354) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 7305649324896429572116) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 954852740864573456) (lf 7674647265562168016932) (lf 1335443)) (node (lf 12416524425) (lf 116553870213144) (lf 12416524425) (lf 12416524425)) (node (lf 114912858300615) (lf 8265123247394833252438) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 111058459811914) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 1008913531129298998) (lf 936839989743452198) (lf 11476885643)) (node (lf 837769598262853778) (lf 1008922871206674460) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045637) (lf 909804095509356556) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153060609606910172) (lf 8117315064743311228936) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5704491029) (lf 819734300642705424) (lf 8707773031077955321912) (lf 5704491029)) (node (lf 66524816023593) (lf 9298275998224501112872) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767837) (lf 909832139095752740) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326229) (lf 8707610877302113878028) (lf 3326229) (lf 3326229))) (node (node (lf 1564815) (lf 8043708236831480463376) (lf 1062963869054238800) (lf 1564815)) (node (lf 15369543813) (lf 7896134307331279798330) (lf 15369543813) (lf 15369543813)) (node (lf 7852564517) (lf 936849883938816056) (lf 7852564517) (lf 7852564517)) (node (lf 3539279) (lf 8707628896098669903892) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11074084997) (lf 113262784528408) (lf 846766897684250660) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 1117009263874179096) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412305) (lf 860264503768612872) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130803) (lf 122609640308818) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 123156241842240) (lf 7674674294856513683506) (lf 9731956875)) (node (lf 4094107669) (lf 6862972514117985091624) (lf 4094107669) (lf 4094107669)) (node (lf 135804116164807) (lf 860277698713649172) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105591) (lf 7305757404690416893960) (lf 2105591) (lf 2105591))) (node (node (lf 963870385950048390) (lf 954842291477118992) (lf 8117450201319434911804) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 981880382318706734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 860285396503117862) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 828739305035202572) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 981863891120898064) (lf 303139) (lf 303139)) (node (lf 1630405) (lf 1135020364117164096) (lf 1630405) (lf 1630405)) (node (lf 16040911047) (lf 1004418178241675324) (lf 16040911047) (lf 16040911047)) (node (lf 3539291) (lf 8117396136133673811988) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208351879) (lf 116561319460892) (lf 936838890231824420) (lf 11208351879)) (node (lf 1433647) (lf 1008898681950502940) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 882810539452432392) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140754200477880) (lf 7674476113383164837896) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5435957257) (lf 963886881576763476) (lf 7674737345251296985138) (lf 5435957257)) (node (lf 93696104730988573316399126) (lf 927833887450071080) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120967193) (lf 891817739512496148) (lf 8120967193) (lf 8120967193)) (node (lf 8658067569) (lf 7748569334452799012872) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 9150341744470226436112) (lf 7453376426261984362564) (lf 14698373275)) (node (lf 68723839311931) (lf 9150548926545760272430) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942032) (lf 860288695306485802) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506487) (lf 7748542315054057996300) (lf 3506487) (lf 3506487))) (node (node (lf 88859811084653856798556166) (lf 783718697226534936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509461643) (lf 1135030259721961536) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 1004418178778546244) (lf 16846266603) (lf 16846266603)) (node (lf 3506545) (lf 882786898610257940) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 7231871364596804927524) (lf 1106053)) (node (lf 3825541157) (lf 1135002771930857496) (lf 3825541157) (lf 3825541157)) (node (lf 7315628113) (lf 1117005965339525198) (lf 7315628113) (lf 7315628113)) (node (lf 16040943791) (lf 122608835002438) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342585993) (lf 1008901984982138926) (lf 7674728331454972461094) (lf 11342585993)) (node (lf 7583637521) (lf 117653516058652) (lf 7583637521) (lf 7583637521)) (node (lf 7852433491) (lf 1004392886252634124) (lf 7852433491) (lf 7852433491)) (node (lf 114852675792889672658419804) (lf 7231862342004387381256) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013707411) (lf 1117012567442522202) (lf 7305793459875714990136) (lf 12013707411)) (node (lf 35737953558553) (lf 8265105207707556298792) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 860280998322323492) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 6567779557548658819084) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 9150422809263519252496) (lf 936857581929496646) (lf 1319067)) (node (lf 565315) (lf 9150539923744552026166) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1062972119552196658) (lf 1892515) (lf 1892515)) (node (lf 3162439) (lf 8117306064141126238228) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 1008895936393117712) (lf 6936804524210208047140) (lf 872488965)) (node (lf 10994736881380318601250) (lf 7516717080) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532717255) (lf 9298167937122211463254) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 990906273606893648) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 102265520652346) (lf 7231925411090868355114) (lf 1155085)) (node (lf 8929061901273685835922) (lf 981902372551442460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 936825694683004940) (lf 121510330785989) (lf 121510330785989)) (node (lf 1139548160517701820) (lf 6789203534629336137736) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14228299922) (lf 954842291477086224) (lf 8707800052675719594040) (lf 14228299922)) (node (lf 136901614297257) (lf 9150404811357684154414) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369941) (lf 1004417077119418404) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 7231925394598193938444) (lf 3440925) (lf 3440925))) (node (node (lf 2214830105) (lf 9298086833846011674640) (lf 2214830105) (lf 2214830105)) (node (lf 12027664488512300269574) (lf 9298113878533520130106) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876133) (lf 1062972119954849848) (lf 1876133) (lf 1876133)) (node (lf 3277139) (lf 7231925398996240449556) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221601413) (lf 119859854393368) (lf 8707745998485074772004) (lf 13221601413)) (node (lf 12684976269) (lf 119854284357656) (lf 12684976269) (lf 12684976269)) (node (lf 7583965201) (lf 1004384089891045384) (lf 7583965201) (lf 7583965201)) (node (lf 16577880279) (lf 120954064461916) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 136350381572160) (lf 7231970451485188653106) (lf 11745222795)) (node (lf 7852204053) (lf 783718701655769128) (lf 7852204053) (lf 7852204053)) (node (lf 1108007568553951382) (lf 860280997248581652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 846751504521461768) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 1116971880478375952) (lf 7674737350748855124028) (lf 3825410069)) (node (lf 138001394393259) (lf 1135002771931004974) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 1004406082137194534) (lf 778319) (lf 778319)) (node (lf 3227943) (lf 7674692288364302270476) (lf 3227943) (lf 3227943))) (node (node (lf 1351843) (lf 1116971880479064080) (lf 1351843) (lf 1351843)) (node (lf 1630345) (lf 116555749425216) (lf 1630345) (lf 1630345)) (node (lf 2040039) (lf 105015977869372) (lf 2040039) (lf 2040039)) (node (lf 3440993) (lf 7305757411287486660628) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13356032135) (lf 13087146012) (lf 990882085760368676) (lf 13356032135)) (node (lf 131403384971431) (lf 837765192095219740) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211795902611) (lf 1004411577682149384) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255135803) (lf 6051198663690790535176) (lf 8255135803) (lf 8255135803))) (node (node (lf 88520417976457) (lf 116559172206676) (lf 909824989048946738) (lf 88520417976457)) (node (lf 101717107859607) (lf 1008898681950699560) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956256280) (lf 1004413777510744084) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8658034785) (lf 8707809033486695284744) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569877) (lf 783705504295010320) (lf 7748542345840383574084) (lf 51131384569877)) (node (lf 4362575901) (lf 9150593962542034059310) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564843680) (lf 882798991828877354) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440955) (lf 8117504218126684389388) (lf 3440955) (lf 3440955))) (node (node (lf 100616656707719) (lf 927833887449874456) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 7896161339924160348238) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 1062957271447494724) (lf 16040943787) (lf 16040943787)) (node (lf 3252619) (lf 7674755343157132083220) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 107212047613968) (lf 8707610890496253411364) (lf 1597573)) (node (lf 101716168335525) (lf 1008906378532012056) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241689613) (lf 9150548947436481200212) (lf 6241689613) (lf 6241689613)) (node (lf 1076488969238724782) (lf 945866978798223434) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2885804043) (lf 1116988376039227438) (lf 882796794214907942) (lf 2885804043)) (node (lf 1369155863667081232) (lf 136347495432220) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 46734814781461) (lf 860288693293219852) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792886373586534460) (lf 8117306057544056471560) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013756563) (lf 1117015863829921888) (lf 8117450199120411656248) (lf 12013756563)) (node (lf 66524279136281) (lf 8265123222106065813544) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869909) (lf 1004403882979688484) (lf 6241869909) (lf 6241869909)) (node (lf 3260681) (lf 7453223273088327909388) (lf 3260681) (lf 3260681))) (node (node (lf 1826977) (lf 963849490866372624) (lf 936859780952752202) (lf 1826977)) (node (lf 1614019) (lf 927843783054721082) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 860290895269298232) (lf 1990851) (lf 1990851)) (node (lf 3342663) (lf 6936723450620822208532) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 1116999919636250640) (lf 7674674287159932289060) (lf 1409392645)) (node (lf 11745452171) (lf 963883575726948376) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297806) (lf 1008926170815397978) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389599349) (lf 114356994695248) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731940491) (lf 1008913531397734458) (lf 828755797709619242) (lf 9731940491)) (node (lf 7852204083) (lf 119854284357660) (lf 7852204083) (lf 7852204083)) (node (lf 120960574963908) (lf 990868890211549196) (lf 120960574963908) (lf 120960574963908)) (node (lf 1056879) (lf 801715508247674888) (lf 1056879) (lf 1056879))) (node (node (lf 1237015) (lf 79172353589264) (lf 945857084602859576) (lf 1237015)) (node (lf 136351858475176) (lf 8043618181331607306286) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890978005) (lf 990896932388569124) (lf 123709890978005) (lf 123709890978005)) (node (lf 3359007) (lf 6936804511016068513804) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 9150539902853831098384) (lf 2214797329) (lf 2214797329)) (node (lf 14430101703) (lf 1008908578629353530) (lf 14430101703) (lf 14430101703)) (node (lf 1892455) (lf 882810542942093372) (lf 1892455) (lf 1892455)) (node (lf 3211609) (lf 8707664924895688933396) (lf 3211609) (lf 3211609)))) (node (node (node (lf 7231862348606289805445) (lf 136350381572120) (lf 891802893958037540) (lf 7231862348606289805445)) (node (lf 15906349221) (lf 138546787516440) (lf 15906349221) (lf 15906349221)) (node (lf 14027448465) (lf 1004393985495842824) (lf 14027448465) (lf 14027448465)) (node (lf 16577650871) (lf 5460866824533992112136) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 963883583041880142) (lf 846774594265645106) (lf 13892968591)) (node (lf 7852040213) (lf 819747498674798632) (lf 7852040213) (lf 7852040213)) (node (lf 8120885333) (lf 860288693830090772) (lf 8120885333) (lf 8120885333)) (node (lf 2023663) (lf 8707745983091911983112) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 6862945479326081286160) (lf 909830486607085628) (lf 1269787)) (node (lf 7010609527555859234970) (lf 9150512897748741242926) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1004418176765280294) (lf 1827023) (lf 1827023)) (node (lf 3195179) (lf 7453367388276404027404) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 95660598853656) (lf 1351717) (lf 1351717)) (node (lf 1712265) (lf 1008923970718318656) (lf 1712265) (lf 1712265)) (node (lf 16711983273) (lf 891820484734795844) (lf 16711983273) (lf 16711983273)) (node (lf 3539297) (lf 8117414150532183326740) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79790579942186610048679940) (lf 92369916002344) (lf 7231925408891845099558) (lf 79790579942186610048679940)) (node (lf 1071961176664260774) (lf 1008901980485435420) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361377491) (lf 945830694914506760) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980598971) (lf 6936642379230459625480) (lf 16980598971) (lf 16980598971))) (node (node (lf 7674566190327676371080) (lf 1135023667417153620) (lf 936846586813218866) (lf 7674566190327676371080)) (node (lf 135801968320663) (lf 7822347321140702724136) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357895706) (lf 945837291984273428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657838145) (lf 6051198665889813790732) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280084) (lf 8264925050528321617936) (lf 8117504248913009967172) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 9298276001523035996206) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 860290894866645042) (lf 876647) (lf 876647)) (node (lf 3408193) (lf 8707854071681992327180) (lf 3408193) (lf 3408193))) (node (node (lf 6715398561535624495238) (lf 92366493253656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241787979) (lf 8043744299713359953998) (lf 6241787979) (lf 6241787979)) (node (lf 9224444023324234301610) (lf 122608700784708) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3449251) (lf 909808496374530068) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 89619861864464) (lf 6789203550022498926628) (lf 1597575)) (node (lf 11342766217) (lf 102262098051096) (lf 11342766217) (lf 11342766217)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 1004423676739420234) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 100066497396790) (lf 8707773021182350671910) (lf 11476770955)) (node (lf 102816619585683) (lf 1008919572671741980) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820693) (lf 882810539720867852) (lf 6241820693) (lf 6241820693)) (node (lf 141304224653533) (lf 6936723444023752441864) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1220629) (lf 1135043458626453624) (lf 8707755016679445807160) (lf 1220629)) (node (lf 3825541145) (lf 9150593959243499175976) (lf 3825541145) (lf 3825541145)) (node (lf 6241869853) (lf 882795693293994020) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 738667312487628812) (lf 3244301) (lf 3244301))) (node (node (lf 1826971) (lf 1116971880478670864) (lf 8117513262709334491216) (lf 1826971)) (node (lf 1613893) (lf 1008908577555349562) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 882806688410271800) (lf 7852630117) (lf 7852630117)) (node (lf 3359055) (lf 747678909788897300) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630683653) (lf 107214597963800) (lf 7231970443788607258660) (lf 4630683653)) (node (lf 15771984011) (lf 1117005965339246616) (lf 15771984011) (lf 15771984011)) (node (lf 6510223439) (lf 1135043453861691504) (lf 6510223439) (lf 6510223439)) (node (lf 112434676557187077582389332) (lf 1004423677276291154) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301739535) (lf 116561319460928) (lf 882798993238163498) (lf 5301739535)) (node (lf 3422855189) (lf 1135030259721961500) (lf 3422855189) (lf 3422855189)) (node (lf 990909030104334484) (lf 1062972117002059788) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007711) (lf 7674674271766769500168) (lf 1007711) (lf 1007711))) (node (node (lf 14429642899) (lf 783705503086903312) (lf 7305793462074738245692) (lf 14429642899)) (node (lf 33539064487979) (lf 9297996778346138517550) (lf 33539064487979) (lf 33539064487979)) (node (lf 123160135155924) (lf 1062972118612672548) (lf 123160135155924) (lf 123160135155924)) (node (lf 3522847) (lf 7674674273965792755724) (lf 3522847) (lf 3522847))) (node (node (lf 6509830161) (lf 963849492611383312) (lf 6509830161) (lf 6509830161)) (node (lf 14430036103) (lf 981897974504865856) (lf 14430036103) (lf 14430036103)) (node (lf 1958119) (lf 1004413780195098684) (lf 1958119) (lf 1958119)) (node (lf 3391835) (lf 7305739396888977145876) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 102265520603164) (lf 909817292467552292) (lf 4765048839)) (node (lf 129754989936804) (lf 92363272028188) (lf 129754989936804) (lf 129754989936804)) (node (lf 1728595) (lf 828737104602660872) (lf 1728595) (lf 1728595)) (node (lf 8121131065) (lf 6936606350433440595976) (lf 8121131065) (lf 8121131065))) (node (node (lf 1140973577) (lf 113262784806990) (lf 7748515314347014651954) (lf 1140973577)) (node (lf 93694038668630720082395158) (lf 7822257249148155150376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120885273) (lf 1004406080929234964) (lf 8120885273) (lf 8120885273)) (node (lf 1958079) (lf 7674755336560062316552) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 7895963147455695224848) (lf 945859283626115132) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9150539919346505515054) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474257) (lf 91267250511910) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244337) (lf 882782500563746828) (lf 3244337) (lf 3244337))) (node (node (lf 1026913085091496068) (lf 123151744991256) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 50033081278475) (lf 119854284357696) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925227) (lf 1004413780731969604) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 7674728321559367811092) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061028098951421958) (lf 837765199141748782) (lf 7674674288259443916838) (lf 9740061028098951421958)) (node (lf 4362461225) (lf 102258876825628) (lf 4362461225) (lf 4362461225)) (node (lf 8929206034056162730178) (lf 1062924286098661384) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846250171) (lf 7674512142180183867400) (lf 16846250171) (lf 16846250171))) (node (node (lf 936836693155217544) (lf 117658683834454) (lf 7231970454783723536440) (lf 936836693155217544)) (node (lf 9076653869361651826838) (lf 9150512894450206359592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 1062954525352886292) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304157634784) (lf 7231790286609372577804) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 270363) (lf 819734301314039824) (lf 8707809066472044118084) (lf 270363)) (node (lf 516151) (lf 100063074844726) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 1004410480989077554) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 6567779561946705330196) (lf 3522881) (lf 3522881))) (node (node (lf 8486322024707295297670) (lf 837765192095219736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315480645) (lf 9298122896727891165262) (lf 7315480645) (lf 7315480645)) (node (lf 16980484331) (lf 936857586962661446) (lf 16980484331) (lf 16980484331)) (node (lf 3375485) (lf 936830094138802196) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155655) (lf 3359103) (lf 990873289667346452) (lf 155655)) (node (lf 3825541159) (lf 1008901980485435416) (lf 3825541159) (lf 3825541159)) (node (lf 6241787973) (lf 1008919573745631310) (lf 6241787973) (lf 6241787973)) (node (lf 7584210991) (lf 1004423676470984774) (lf 7584210991) (lf 7584210991))) (node (node (lf 92918464454789) (lf 963877534318641198) (lf 8707709970787567370278) (lf 92918464454789)) (node (lf 7583686673) (lf 1135009369000722460) (lf 7583686673) (lf 7583686673)) (node (lf 1744981) (lf 666609717040283660) (lf 1744981) (lf 1744981)) (node (lf 68727329366077) (lf 6567779555349635563528) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570453523) (lf 1008926174237950042) (lf 8117414170323392626744) (lf 5570453523)) (node (lf 3825655833) (lf 9150539916047970631720) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675162) (lf 122605479559188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 8117234002149041668108) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 837748699823554576) (lf 8707773038774536716358) (lf 778267)) (node (lf 4362575929) (lf 9150512902146787754038) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 1004418177570586674) (lf 1925351) (lf 1925351)) (node (lf 3260741) (lf 7453223277486374420500) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 954870333050617872) (lf 8117369123332002562084) (lf 1597587)) (node (lf 828755251310133384) (lf 117653516058648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967755) (lf 981902374027870294) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880275) (lf 122609103437898) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 100066497790006) (lf 945847188998209574) (lf 13624369291)) (node (lf 1089973376620322978) (lf 116555749425180) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995510293) (lf 909832137485139980) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153060609606910140) (lf 8707610875103090622472) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 83418980732527781374738436) (lf 837748699420622864) (lf 909828287583830072) (lf 83418980732527781374738436)) (node (lf 66524816023577) (lf 6863008546213539004462) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389402717) (lf 1004413778584485924) (lf 8389402717) (lf 8389402717)) (node (lf 3424537) (lf 6789167508031340363788) (lf 3424537) (lf 3424537))) (node (node (lf 1826959) (lf 8265069165716397735952) (lf 990907374527807570) (lf 1826959)) (node (lf 1026937276495052932) (lf 8265069188806141919290) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 1004418177973239864) (lf 6778560549) (lf 6778560549)) (node (lf 3211601) (lf 765693308298412052) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221568645) (lf 116561319460888) (lf 7453367401470543560740) (lf 13221568645)) (node (lf 12684976293) (lf 1008923970718318616) (lf 12684976293) (lf 12684976293)) (node (lf 62127843434513) (lf 630578720997998600) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130791) (lf 1062970471157170268) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 123158389325888) (lf 8117396152626348228658) (lf 9731956871)) (node (lf 7852236857) (lf 783718698434543656) (lf 7852236857) (lf 7852236857)) (node (lf 118211661586583) (lf 1004392886789505044) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105583) (lf 7674692286165279014920) (lf 2105583) (lf 2105583))) (node (node (lf 1677910025) (lf 963849490866077712) (lf 8707746011679214305340) (lf 1677910025)) (node (lf 103916399648939) (lf 1008901980485582894) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 1004400584578973734) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 7231970430594467725324) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 1008885488885170192) (lf 319523) (lf 319523)) (node (lf 13356277897) (lf 963886874261880896) (lf 13356277897) (lf 13356277897)) (node (lf 16040911015) (lf 990896933999181884) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 8707691946493453205524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 117660831105052) (lf 8707809048879858073636) (lf 13355835527)) (node (lf 3154468903) (lf 92366493253660) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020455122562727954) (lf 882780300131205128) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056315) (lf 7748263089678137262088) (lf 2056315) (lf 2056315))) (node (node (lf 82209907356971112272592904) (lf 981901280086278228) (lf 8707755013380910923826) (lf 82209907356971112272592904)) (node (lf 101717107957927) (lf 954855485616947240) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956272724) (lf 891794096455729172) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8658067553) (lf 8117504215927661133832) (lf 8658067553) (lf 8658067553))) (node (node (lf 981886983751221386) (lf 9297915697060171284496) (lf 7674737355146901635140) (lf 981886983751221386)) (node (lf 4094124061) (lf 8265123225404600696878) (lf 4094124061) (lf 4094124061)) (node (lf 1013431976714698912) (lf 1004403883382341674) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277113) (lf 8117477196528920117260) (lf 3277113) (lf 3277113))) (node (node (lf 100617059377319) (lf 819747494782369816) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314768011) (lf 136347495825472) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726091) (lf 990899676537126980) (lf 15906726091) (lf 15906726091)) (node (lf 3178869) (lf 7674737328758622568468) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 7305658340891777351716) (lf 1138821)) (node (lf 2751766537) (lf 100059853537304) (lf 2751766537) (lf 2751766537)) (node (lf 6241787917) (lf 1135020364117442638) (lf 6241787917) (lf 6241787917)) (node (lf 16040911055) (lf 936859779543466058) (lf 16040911055) (lf 16040911055))) (node (node (lf 756683911430455428) (lf 1008913530592428078) (lf 7748515307749944885286) (lf 756683911430455428)) (node (lf 7583834129) (lf 119852807749660) (lf 7583834129) (lf 7583834129)) (node (lf 5704933397) (lf 1004393985764278284) (lf 5704933397) (lf 5704933397)) (node (lf 114852675792889672658419772) (lf 7305649318299359805448) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161191059) (lf 1135026965952036954) (lf 7453367412465659838520) (lf 14161191059)) (node (lf 66524816023607) (lf 963862686750916648) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 860285396368900132) (lf 53332555817045) (lf 53332555817045)) (node (lf 3178761) (lf 6789140486433576091660) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 9297996761853464100880) (lf 1062958371496099910) (lf 1319063)) (node (lf 581699) (lf 8265105215404137693238) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 105015306780722) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 8707601874500905631764) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 1008913528579162128) (lf 7231952429390097743908) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 136347495432216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 1117010363386036310) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 1004423677142073424) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559947) (lf 107214866481210) (lf 801734199945347114) (lf 15944059559947)) (node (lf 4094107699) (lf 1008923970718318620) (lf 4094107699) (lf 4094107699)) (node (lf 121510330785941) (lf 1004417075508805644) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153060608667254972) (lf 7231925392399170682888) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 116558232961156) (lf 963849490866044944) (lf 936849885348102200) (lf 116558232961156)) (node (lf 12416630952) (lf 837765192497971246) (lf 12416630952) (lf 12416630952)) (node (lf 6241820701) (lf 945860936114782244) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 7674647252368028483596) (lf 3473693) (lf 3473693))) (node (node (lf 2214830097) (lf 7896161305839299887120) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 8265105217603160948794) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 105015709433912) (lf 15906676933) (lf 15906676933)) (node (lf 3293523) (lf 7305712375291212873748) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11074183301) (lf 123156241842200) (lf 882795694703280164) (lf 11074183301)) (node (lf 15906349227) (lf 123152819290136) (lf 15906349227) (lf 15906349227)) (node (lf 62128917192721) (lf 860277697908342792) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880247) (lf 129755190820972) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 136352529055808) (lf 7674692309255023198258) (lf 13892706443)) (node (lf 4093943829) (lf 9150368779262130241576) (lf 4093943829) (lf 4093943829)) (node (lf 1108007568553853078) (lf 1004396185324437524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056431) (lf 7453367386077380771848) (lf 2056431) (lf 2056431))) (node (node (lf 2214797321) (lf 1134986279256293392) (lf 7748542341442337062972) (lf 2214797321)) (node (lf 138001394393243) (lf 7822347324439237607470) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843423) (lf 882796792805621798) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 7748479264659274694668) (lf 3309863) (lf 3309863))) (node (node (lf 1368227) (lf 1134986279256981520) (lf 1368227) (lf 1368227)) (node (lf 1712325) (lf 1117009263874179136) (lf 1712325) (lf 1712325)) (node (lf 16711999657) (lf 103361878417468) (lf 16711999657) (lf 16711999657)) (node (lf 3473761) (lf 7453331363877431509012) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7305658333200028598407) (lf 136352529055772) (lf 1062939679798427684) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 95661806960668) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361361107) (lf 909801897895477256) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980599027) (lf 6124985639985762959368) (lf 16980599027) (lf 16980599027))) (node (node (lf 114908697043081) (lf 116561319690324) (lf 7748569357542543196210) (lf 114908697043081)) (node (lf 135802102669479) (lf 92366493450280) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 936830092729516052) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 945830696323792904) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569869) (lf 7822203192758487072784) (lf 8117477227315245695044) (lf 51131384569869)) (node (lf 8389140541) (lf 9298167915131978907694) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 93466273767466) (lf 843877) (lf 843877)) (node (lf 3506491) (lf 8707800028486463782924) (lf 3506491) (lf 3506491))) (node (node (lf 127005875314855) (lf 954855485616750616) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 8043735292514105196622) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 1062972120760156228) (lf 16846250187) (lf 16846250187)) (node (lf 3375481) (lf 7748542319452104507412) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 783715955024183312) (lf 6567806592340562624548) (lf 1138823)) (node (lf 11342766245) (lf 100063074762776) (lf 11342766245) (lf 11342766245)) (node (lf 7315431437) (lf 9298122900026426048596) (lf 7315431437) (lf 7315431437)) (node (lf 7584211053) (lf 1004418179181199434) (lf 7584211053) (lf 7584211053))) (node (node (lf 5033517067) (lf 1116999921649516590) (lf 7674737338654227218470) (lf 5033517067)) (node (lf 1466419) (lf 138546787123228) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 1004403881369075724) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067180253) (lf 8707601867903835865096) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161240211) (lf 1117015865977405536) (lf 8707746009480191049784) (lf 14161240211)) (node (lf 4362543145) (lf 981877085260431400) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605909) (lf 860290893927120932) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293449) (lf 7674584201973245181964) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 981863889644290064) (lf 8707809069770579001418) (lf 1269911)) (node (lf 1630403) (lf 954865381221597242) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 846777891391242296) (lf 1990819) (lf 1990819)) (node (lf 3162443) (lf 7231871355800711905300) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 1135014318145765392) (lf 8117396144929766834212) (lf 2483134469)) (node (lf 15772016811) (lf 981897974504865816) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092566125265038) (lf 9298167939321234718810) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121131093) (lf 122609506091088) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731940485) (lf 102265521045562) (lf 7453367404769078444074) (lf 9731940485)) (node (lf 4094058533) (lf 1135026961187029020) (lf 4094058533) (lf 4094058533)) (node (lf 990909030104334484) (lf 1004423672578670604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056863) (lf 6936804508817045258248) (lf 1056863) (lf 1056863))) (node (node (lf 3691192343) (lf 1116971880478343184) (lf 8707854095871248138296) (lf 3691192343)) (node (lf 136351858475176) (lf 8264979110216524578862) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218715) (lf 1004423674189283364) (lf 139103322218715) (lf 139103322218715)) (node (lf 3408159) (lf 7231952416195958210572) (lf 3408159) (lf 3408159))) (node (node (lf 4362346521) (lf 9298113855443775946768) (lf 4362346521) (lf 4362346521)) (node (lf 15503843527) (lf 9298167921729048674362) (lf 15503843527) (lf 15503843527)) (node (lf 7449927751) (lf 882808887433527356) (lf 7449927751) (lf 7449927751)) (node (lf 3277145) (lf 801722105317441556) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 136352529055768) (lf 7674755351953225105444) (lf 1105927)) (node (lf 15906152589) (lf 1135043453861691416) (lf 15906152589) (lf 15906152589)) (node (lf 123709085573265) (lf 860285394489851912) (lf 123709085573265) (lf 123709085573265)) (node (lf 9150697582724241866934) (lf 6051162634893771505672) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 1008919577168183374) (lf 7305793456577180106802) (lf 7600842263877932630150)) (node (lf 11363716799950966112276) (lf 9150404808059149271080) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 5839167513) (lf 828743701672427540) (lf 5839167513) (lf 5839167513)) (node (lf 2023647) (lf 882780301540491272) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 756683906530738192) (lf 8117504244514963456060) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 9298086850338686091310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1004423674323501094) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 7674728317161321299980) (lf 3244331) (lf 3244331))) (node (node (lf 10773348921001831055364) (lf 4295196696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114362498449544) (lf 117655261069376) (lf 114362498449544) (lf 114362498449544)) (node (lf 1876137) (lf 1004411581708681284) (lf 1876137) (lf 1876137)) (node (lf 3309923) (lf 8707709960891962720276) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9739988966106397196292) (lf 1008898686447255592) (lf 7674647266661679644710) (lf 9739988966106397196292)) (node (lf 1071961176664260750) (lf 95665028186140) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953375891) (lf 1004418174752014344) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315739) (lf 7231790284410349322248) (lf 16846315739) (lf 16846315739))) (node (node (lf 936828446616682632) (lf 981902379597906006) (lf 945853786067976242) (lf 936828446616682632)) (node (lf 7010591510958326464662) (lf 8043708250025619996712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 1004418175557320724) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050873) (lf 6567707499954620760076) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280076) (lf 783705507516235792) (lf 8707800059272789360708) (lf 85837127663781805736280076)) (node (lf 16912982202) (lf 927841584031465526) (lf 16912982202) (lf 16912982202)) (node (lf 942183) (lf 1004406082942500914) (lf 942183) (lf 942183)) (node (lf 3440961) (lf 1062926485658894348) (lf 3440961) (lf 3440961))) (node (node (lf 8486322024707362447522) (lf 1116985074618007576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315529803) (lf 8265105228598277226574) (lf 7315529803) (lf 7315529803)) (node (lf 1941613) (lf 909835989198389318) (lf 1941613) (lf 1941613)) (node (lf 3473785) (lf 7748569341049868779540) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204363) (lf 107212047908880) (lf 6936777502612443775012) (lf 1204363)) (node (lf 101716168319113) (lf 1116994970222805016) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523139655) (lf 9298167936022699835476) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 1062960575552520266) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 107214598045750) (lf 7748569350945473429542) (lf 13624254603)) (node (lf 133603213631667) (lf 113257214492700) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433477) (lf 882782499154460684) (lf 7852433477) (lf 7852433477)) (node (lf 141304224653501) (lf 7231871349203642138632) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1946361877) (lf 79166716444688) (lf 891813889074315320) (lf 1946361877)) (node (lf 8120639529) (lf 9298167911833444024360) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605853) (lf 1004410480049553444) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260685) (lf 6789149493632830849036) (lf 3260685) (lf 3260685))) (node (node (lf 1237135) (lf 1134986279256588304) (lf 945870278742392912) (lf 1237135)) (node (lf 11953940565910645915652) (lf 102262098100282) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 891817741928415288) (lf 7315693637) (lf 7315693637)) (node (lf 3408207) (lf 6567806583544469602324) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630814725) (lf 107214866432024) (lf 7453331372673524531236) (lf 4630814725)) (node (lf 102816082649227) (lf 963886874261880856) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965263) (lf 122606687084582) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 1062964968028889170) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 117658683621440) (lf 1062942978333311018) (lf 5301723147)) (node (lf 7852154917) (lf 136347495825436) (lf 7852154917) (lf 7852154917)) (node (lf 120960574849172) (lf 105012756643852) (lf 120960574849172) (lf 120960574849172)) (node (lf 974959) (lf 8707691939896383438856) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 819734300642738192) (lf 7453367414664683094076) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 927837185984954414) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138553499295962) (lf 105014367256612) (lf 138553499295962) (lf 138553499295962)) (node (lf 3178789) (lf 7748461250260765179916) (lf 3178789) (lf 3178789))) (node (node (lf 6510092321) (lf 9150548910053085855760) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 1008919572671742016) (lf 127008023109831) (lf 127008023109831)) (node (lf 2023655) (lf 936852082962071612) (lf 2023655) (lf 2023655)) (node (lf 3440987) (lf 7453313349478921994260) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9597689991) (lf 10939269148) (lf 7748569349845961801764) (lf 9597689991)) (node (lf 129753781928076) (lf 954855485616750620) (lf 129753781928076) (lf 129753781928076)) (node (lf 50033618231379) (lf 1004403881100640264) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259515448) (lf 7231754255613330292744) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140957193) (lf 1117005970372755534) (lf 8117450195821876772914) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 8264979106917989695528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120967253) (lf 882810540257738772) (lf 8120967253) (lf 8120967253)) (node (lf 9445859000902036996286) (lf 8117477194329896861704) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 8043537100045640073232) (lf 8707854098070271393852) (lf 14698111123)) (node (lf 1548349) (lf 9298113871936450363438) (lf 1548349) (lf 1548349)) (node (lf 123709890896033) (lf 122606687518758) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375413) (lf 7453376395475658784780) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 7516422168) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1135026961187029056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 936856481008582724) (lf 7315742763) (lf 7315742763)) (node (lf 3408241) (lf 7748515297854340235284) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740061028098951421956) (lf 95668450885678) (lf 8707691956389057855526) (lf 9740061028098951421956)) (node (lf 3154452497) (lf 954865381221548060) (lf 3154452497) (lf 3154452497)) (node (lf 8043744303020015894674) (lf 105012488208392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846119099) (lf 8117233999950018412552) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 117660831318102) (lf 7305757431078695960632) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9298086847040151207976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 1062930883168428052) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 7305577262904345001996) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 7896026197850478526480) (lf 945863681672626244) (lf 270351)) (node (lf 516143) (lf 1116992771199598646) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1004411580500721714) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 6789140490831622602772) (lf 3547567) (lf 3547567))) (node (node (lf 1384489) (lf 95661806960664) (lf 1384489) (lf 1384489)) (node (lf 5033730061) (lf 8265123242996786741326) (lf 5033730061) (lf 5033730061)) (node (lf 16980484325) (lf 936857580520210502) (lf 16980484325) (lf 16980484325)) (node (lf 3391869) (lf 8117513229723985657876) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p36253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140e2a88502874f0e541d343f187320fc21f5c39907d50fa61cc83e8a397074c8e544338aaa10ca218c555086110de2aa843685f30e0c17c42fd87060bf217fc38305fd11f61cd847c86bb0e041ae435787020d5a1aac38106a907ee0e781fa83ef073c0fb41fd839e07f2152c1d305490aa60e982a8890b0e6c242447f873611fa0fac1cf03e913462a984d0899f154c26744cd8aa6133217bc38305ed0bee1c182fa855b074c15642a783a60a9a155c1d3055509160e8824487830e5c1e043ed87320fb21f7c39907dd120e1cd84828993154c26444cb8aa6132a2b4c54f0ad1142e2a8850a8a0f154428345058aa21412284c5510a11159e2a785668acb153c2b2456b8a9e15aa945c397251507760e681dca3c7154c8f151ef83a647ba8f2c38323c947760e791dca53b010c93281288feb03ec03281f88e4f1fd4393529ba05e12ac81d52998b8607ea94bc10f02611cde39b818aa52b170c0fc50a7807a0e7a3b1c7f50ec51fae3c487ea9f333e64853529380ca4a240fc52918b5e0e9a947c16302654a3636f827103514a2e03685cb07814a2606880cd00510e7e1c6839ea50f14ec2b451bf82c246fa942c48d0946127c7ef448187361202847c4a3093e3e5a7ccd2851f3212ac8475285892e124c7cb528383620d8c0ab8174a503125c8bd527f83661f540ba87338efe1cca93ec67506ad49ee27184df09aa291a3f9c7f50fe549e693c927b13d60c3c4f3527b864e0c54569527986520c4c1928a0ea4ef170c2ed527580c6010c0474f6b87fa105c7b552739fca123c8bf5271a00e460c24a91a695af1b1436686a4890318bc240430b95ae0c2a937c39b072a12ea936c5530ca20eec26750a79f3a429c24a9094a4d7341c72284951be9120608c848096ff0e642f9859886b30e041ac4ad796fe0c8c1868ad696ff2bc41888b7ea4d3014c1d3430b943227dc1858a2ea4cf043c241401d802a007404752658032023a931c6c70bc61aaa930c06303f5497e2e485c70dbd49761198356a4b70a1c5a552598cea0d6292bc39b09011c5e3e387169ec33d847b5841f1ee149560e785c303ed0d6e1c0835aa4a70e0433a835aa4a31b8c31a869084f30e1413c524f84ea4936308860d0b31492e26184eaa493037c490423183920244118524782a2052c77c5245a48a491c7ac83fd1ee9491e922924707f63d6a923c401248b3da47b384131ea9490e207840b07f245ba920c0e301ca396a91fc04f025148f620183ff23011e263e3878883bb16cc02981dca4771e2c392c7710e49473e2e591cea47304940ba52378b52170c90544358a9e115c06584348fbf1ffc40087dea46b1ba41c452338ea61cfa918d20b0dee1b7a917c1c1241148b60a8814b1f7548ae33086630dbd48a604b822e81fb052c77e40f781fa064407b5227839a013c0ee522585020a2c4b65223819603d2910d2210b4a16848c25221a09a1674827500d841e0824806521fa43e45dc2d191a4a43f16742cf9178a43b046424242e186fa0b8290dc7110f054866019802d1ead485e1cb806701aa0f0290ac2e7239d484e01491d105420bea908c09f07d505ce2a3855b02e6483e3e5920d90021caa905c6710cde1662904c0c901f5481e2f5861483f3073c0fc5201813e0fb28e7c1cf239d3dbe7b79177240245aa7b7d20707fe0ff47b75207a326105c7b15205840a418a76eced11dd20ff476e520382b213d2900c40507fa3d5a3cbc55501aa1e5a8ffc09f07dd47f633b846f0a0d47ee8fd9177082a3dba8fdc41308323d5a8fccf6d2342105c8ba51f7819203da8fac77b0fa31f4c3e851f38aa20e0433f86dea3e30774029804f097d47be3178119055147b62dd805d076147ae10291e983ae01e43a087118ff61c428f3c10d0fb7012409447858f0a1fb43ed51e58caa050c17d51e38caa050c26647238fba1c8a8f0c191031e09e436a82fc826719cc283412d82660044096456d8a9e15b28efc09f0bce0fb42aa84370d8e1b3c3548600a3b30e648ec51dd8b86086c176806903f5476e3d68128a3b317cc05483eca3af19f41ab47ad821604240d447978c2610d213bc38504ed1abe2aa861308711ab635686c30d5d1d462aa84348e1b1c343a847938f8e1e4a3c6c7f90f2d1c06380878c8f3707340ee478f8fc61e6a3a9c7f90ea51c1e38387ac8e071c0c3c7474b8ff61d2a139c38504e547563a587fb0ea91d263fc87488eaf1fb43ab47218fc61c828e9c13d028200a28e8c13f027600a28e7c06d03f547363b488090ff9472e08682a8810302040438028a393471c8e483210612283a8e4d1c716fe0c1c51751c786360c0c18c8a18a38b138426f84d31495470e8e1911507fe448a8e1c403082a443a8e0d1c1224a105c88751c1880a0ffc88b51bd882e44fa157d1bd055e431415d912e855f0b1c15790f4a37b433c88182b522b5075e0e281d6a377073c2c4829f03f946e68de91bb2372411415890d4a37f1b2c361823906b546f68de82c7055e0b0c81551b9856a0b2c80f48939126232c40f82871101224e8dc8893050620ca8ddd1bb237b46f415d82d1203946f681d82b7219525ae142828f12d546ee81690c1057e442a8dcc285051e20628dbc06500d206a28dac285051e25e28d9c04d074d46c60248130a35f122c24c8ffea35b165c2ca8085011600a28d5c1bf0711) (ReplayFast.packedGroup 6 0x356c16a8d08a7370dec335873aa7331d843b9539783a2073c13a52f988f21342316c62d25f14e563358692a7273f0489782d520694cd6014928926694e4605881af02ed4e3e13b8279046e07ac2cc538d8d8a133a304c0c30c114e2e0b2867f0a0d4e2637b8664a70f1bec3325385818a031c014538382ae19ac1a1538186ea494a9bfc533258d4df62d3839ea50f4a1c34a52c786d64b1a9a8c36b26a14dee8e984cea6f3190c18a865e85c70c5409b864305c54dde26e84e3182146660a184d0a2df49143ff916f082e4662089c117022606a29bac5270a52144455b537388d213229b8c46909754dbe29385290a422aaa9b6c1b706de1ba49b5c31907114c1e8dd9306a6c74d8c61c53698c26035421b53678fd618f29b2d34923711dae3b58774a6c710f46065361a6c2272422489cca6c3112c2268c38a6bf08cc1ad535d81a207c413c40dd88d2133206dc15706f606bc06e817101b6037c39a872702a5037639687290e4e1c2c06e8152a69f4d3c0af82a4a683184c9a05233a466075a9adc19f05fd4d3e8f7934f054d4d663f0861aa6af047c0d68174a6ab06cc22492eea6a719a4349476f8ede05d29a8c5f9258d4d3e3168506a69b04ec17b534b85320d0a9a4c10d05494d1e0a184cea68b4a2413c534387360e64282534181aa09e299fc7c90ab51e9639c87a4a67b1b0c3638509267706643a853398d8a1b1c998476f8e621dba963c1570cd64b1c0bb533783f20bf2395c52b0e554cd611a8276a6670664284532f83ce09d413986d5265d4cc60f38279265f067c17e532d88d2478a995c2332533035494c47098e121d62994c08300514c9e0269290a64b19f411d835aa5f70e0497d405f8086017c014532380be023a990c19901f54c7e9068176a63b0434097531b811a48ba98cc1c10df215b2985c23926154c5e3de87caa62b05dc989c7310ef54b8e971839ea62306442b6530f8d9e4b2a986c1f126170a74014530984524bae0ab836b25d54c1e17882a8a60b1ef43cf53038d8a0bf2980c6f90cea1aaa97fc64d0dbd4bf61ed86098c12108a97dc67906b24be631486dea5ef1b1c13c52f58be20912979c67d06b54bc60ab836302ed4bbe29586e70ab54bb696586cf06b54bae3358344a5d31a4c973c7e90ee94b9617e91c8a5c71d1c3c552e18cda0f6c27a52df846e17d296ec6f92549021e04380b701ed4b6e8e882fca5b319fc28552d784b203da96ac0b7016a00a2969c04901714b3e33c92cea5a3031c07d52cf82ba0a8c1ae52cd81924b2e1198276a57317e4372853302b219a41ed8693257213d2964d20d0e6d4b1e34988058e662012962c08d01ed4b0e0ad866d06894b061db8598a57f018c0fc52bd8c0a108a95dc66909e94ae63b88802a56f059433f8508a56b0ed421952b3876a10dc958c6d5099d4abe0d9855aa55b032413b4045808a1e6a8fad1f50ab54aae0bb920f0ab54aa63398508a54f07042b452a588b24a8e0e0856ca533184c13b52938e0e1e1a279c66909e54a361ff9048a50f1fa43e54061809e489202fc05f00c206a293cc5a90bb549ce00b808ea4bb16a493b524f878a133a91ec3b5099d48de33487c6a46b09e430885daa4530114912c5ad0f35484e08c862f0555480e0068019026147e63f48694a3bf16a48ef51f1870a4a328f5c383242547860e79298a3570e149274173836605ca408c03123d5203e0e691f0901b073c949480ba50a49ca404d1fb23f120062a792868fff101491e47fb870a4972185d27906151fe614692248fdb073c91b47e386f248d23e9c5e124511f1e2a492028f87064c8f043df8dee1aa2116c1c9045908be0e4822e87230e441ef455b8a8e156a1d5c38f07550ec61c783b085c70df417141e5838e07920f1c1c703c50b961be82e485bf0df416f42dd86fa0b721a0c37b068108ae0e4822a8eff0de48d5438986f20e22232c39308c90eb61c783ac875f0e3c1d743b3871e0eca230c39308c1118e1c9846289e3152427844f58a9213d2211c54d08451ce63bf87388efb1dfc3be418b8fa6062a398c7d30e611e8e3e987a28ee31f4c3e1400b8ee2002a3a3c7710e8d1c663b887188e131f1c38447b98f8e1ee23d7c7c70f5d1f863f187e08f431f8c3d047e990021ffa3dec8010f791e6640087988ed720043b5473b90121cea385c8090e151eee40487ba8f3b20243ce476990121da23b0c8090ec11f763ee87e88f6f1f743db47678fba1d9a3aec7ed0eb91c763f6871c8f6b1fec3da47a78ff61e9a37fc7f90dfd1ea63fc87a88d83203c360480790161b023ebc8110d811cf640686c08e77201c360457b8fae15ea0c5c73b03151ce639e818a8e6b1ce40c5470b8e6a062a005c70b00151c26384800a8e0b1c1400546ff8dfe002a395c1b30a8e156c3e588010e56055c0ba87ff0cd61a443e488090ed20b041a152a180a212cc1d3433f86f60cfa1a1c37b06850d161bd834489e7152427944218a9a1082233c39308cd46be25091aea5230e54948528f8aa24a3a93ec38124f904ce2a88132a4c71b3c9315261839e49828d9c395236549a61ca926896ff07445bf525987024962933c39b24cd48562e59214a4230e64908521d8c5e48728ffc39923fd48061cc9200a3db0e3c8f651fd8aa247f28ebc38123ad09d61c2827484f70e1413d44398aaa10e294fc3992365)) (q (ReplayFast.packedGroup 6 0x500e01680df1c7338e403f540185b20cd29fec26703c94fee0878484a7db154c2a893eca7f3043491f53ed821e11fa90ec39b24394ef62d880449db715442aa8e8f8bce0fa273fc67f02ca0d6a4e4d3bd139139ee02e81e49cf3170c9f94e719ce20afc1608e6c9ce339c416a8e86874b0e8c1d2471f8e461c7a1d2c04700a23a3c7418051008e0e9474083cf082239f21d2c48d0c3e014c02380511cda16941d28011001e4fe49fe8e7f27da13bc73d83ed00a2011c0298e6d0056003494c8e790e7e075c0ff8201252a39ba73cc04700a21ea423083c5098639e273dc051008e3b6c73d53ed87de39ec9f693fa9cff163c2f285e71cf6100c73f845d0a160594a004e7f9cfe1a8c2a0540185560afc73853fd80a6013412d53f980a6011c0288e6d05a24fe29fdc4031cfd4fe61278e749db70fe41e78e7c9d1f4fe476d8053008e0b541d28e8f27f63a441fc83cf1d254fee2f382d31d164fb635186009d1f011c02982d5092e0e94007845d1d2a05ac9f693fd27f60fbc0998197081e3a4c1e18e8f09962a829fdd3fb1d294ffe3398502a7fb3a542f393fb88063a429f6ce9508064e9474853cf8b1207ea771c5e707d93b6e02980471d324fe4081802b001e00341e783c51dd63b6c24784c307f23b8c2f383ed07de10749b484ef27da118c2da856f0b761ec47548747279e07e29fcc04700a60f3c9fc8ef308223baa9fcc2d51d2e10447494e8f808e014c1e184c31d1d4fde2c381f8a7eb17cc1f753f385ce07ea9f6c3ab2782118a9f4c2e70551466632a9198a75300dc0188e5e85270794149875d0e9935162d3803f03ad34fe10081d69a5f13dc9334d2985b63252690c03f26f9343e2bd81c71a1e3482692c3fd1971348666882d51b1d343e15f82bd1a05343616d8da899e7071c662c2b71af115ee0e3857b1a260e0c642d3a1065d3126212809f0f5f13dc1f5457b9a1e0ad469f41c7989233cc64281c71915119e10393e8838f4ea46978d1b07020e0c1c282a526920a9c07f801f198a18742c782451a1a351412c8d390bbe119c1c68cc9038e15ec2dd84091a420f246944467892a1ebc23384ef07fa47fc6924d459a7e33141698d16990b4fac6a28c851a0632fc1298dcd058a08846d74c85a7d64fb41668c8504a60b1c66d53ed9a8a4fac9f6822119a94fb66a293f304a64fb29f9c22119294fb616982211b29367e3a481e499e7312467985a30b3a346c64e82571bd533ce6248df10b3e34fc65f82571c9d312662485a70b4a37c2624cc4919e632fc9f58c4919e60b546424cf387020e0c1528ce58022007c05c4c7f873e4a4c2324c49a7d631241808c7f1b3e340a63fc2c918934fb49f593ef1892321416a8cbe9893312467282d501b24ea46648e4118fe12549f94ce5989203bc67282d51b5d33969d481a10d96064c36c8225099a12ec2b684a116022c0c26d89ee98934ea40d086d919e63354681849327ea312411284cd09762c041e68ce4a7eb4ea46798d030926036466493f380b24f7a9f8c01f05494fbe1008cc8a7db4fac66f82d51be14fae1c0838326914fa6133838705214f962c782a6988b3114019802d193931166328039188937de143828f13fd367e16582d519a933266648df71b3e0e0c1c285c303fa4f4e00c800d0251367e6cf93e505924f4a9f3c15127ad4f4e15893d319a14f961c1838524aa085c66282b327a6343a9f1d21b073d024e04880931ad64f346ec53e184b21aa2971c03f25c6075a9efc033073e486c03c4e1384c6096c2f482449b3f0e0c1c285c303fa005c02b800d24aa07fc10d821d042e384c6898d9b18b6169c01f81d70e8a1c5c03c8d9f01b202e26cfcd9f192a016c9ea47358ec61cd29eec5870c014f6e147828716814f662f39200a7af016c03d53d581be01e29e9c38107060e1415382a50b1200640fe53d1813a09129e7c1ff03ad4f361c08385279717cc05482449bef16ac6fb53c9801a0e9a9e3c215244d339667984c319c94efe00883a69bef33246fb83cf277d4f161d8857708c94f0e23293c18e0e1e429dfc383070a49541c1821b0bb247246d153bd89ba13944dd49c9937e24dc26d89c8a777130c525418b8a9a030c0c54925924a0c3c49453b780f638e6388874103ad38660a5807a9bef0e0c1c28df7074e00340fa85d103f937de1c183851bee495410b821b0bb247246d78cd505aa344a709c383070a380e2e5806d03f937de21d8e1303421b4c365819303361b6495084b10ad6141c266928b276e37dc71c8e031c32130c20f93b997ee11245fc4df7881e0fd49dc8df7194d4ee620683f51c3d4ede1c1838507d20fac2c3801703f9384e36e81a507060e1421b83b7077207f26fbc3f503421b64266819b0da6141c3658193087615ac36e81a5276a384c3a88559251637dc2618c250a3a2aba9dac5e723fd4ece00b80b8a763054403d53af8b564a829d6c42523b14eae27b91fea7530e041c193a7823218bc15653a58bce18029d1c5ab2365352600f812e8463177c1184cc99a9233241c193a18bb20cca9cfc6a306ed1896312810708c935266a48cc907064e762ec91c89ab71b2c36c86649a8b0e041c182a7054a1604008879a9a130e0c1974cc9a73a35149cf8d091ab60b040308cc8a73f4e746a2838305620cbc6a4539d87020e0c15382a5269216040088cc90f36) (q (ReplayFast.packedGroup 6 0x3e1e7c18f8707fa3e3aaa6c2970c61552e1a382a4aa9311ac264554788d6478a7d7c1bf06da3ebaaa2c3db0f49550e1ed8fecaa2b133ca8a84c8aa834b8498292fcaa7f048c52f553d8cd20564348953b900a05d2a9cc6350c722d72a9bc13715a554d63b182e0aa671b8c9b6836f0c6a47e23fad2bf0fe954c690984baaa5f138c4c9520f823e483a16ec76105b954b600f801901ad0b763b482dd04ce0d02a95c1b5023e02c4907552982860bfa907c373241d549e08f8123154d549609c80daa4ff49fc2ad552389ca2a92a90d46d20ca3e24a8fc2c120492c4626d8b10a9b339c4a6c551d9302262c09b94cc8f271e4c73d5463823e518aa8dc4e5163554660c68506aa2f14ec25f5515827a120aa89c19705fd544609b947c9f5f14a47d751f58dea3ebe8fa877e8fe31fa43f84f859f5e3e12a87c5370a11543626d8c1286a30d440d4550b88ae4a8a71cc0311c71542608a81a8a3f347e43ba51c1a3823d0c79b83fd1e75541e1fe8e5b24023aea1d9c5bb076554160b2815d0905540e3a48e7aaa03050c17e4d9f9b3e1cfa73dc5bb1cf553fe0c7856ca9a70454a6947e383620dc43f154fd8f7a1dd2738c1d51ce23a0c15e8eb482fb11648ac417982f205f40bd54fb8c6a1b9439687310fe6200c92894f98d72197aa7bc03b03ad53d615f8f30a41f14ac977920f02f51cae373872aa9e74a2c90b8272a9e330e452994ef89b630ba4c1c09f086524964c183211249260e4c18307126d53ae19094eaa9db18d4a75c11f1f912e4e5c983210612285a5c9cb93060e294aa74cafb087a2c6aa73c3291459415603481fa95ab27d4577830d15a93a1610982071d09408e1608f7a9f0b41547c282c120455396a6a8c20a9c7413478d83ff20b5527ea4f904d08163c6aa70d4d514a630842708c38a9bf2f8421e8bc0a9bb28bc5f184e1179d52be0b2835ca0d752bc82d904d07f641aaa6dc06d03f10bb603482eca9b339c474c42e38dde06dc17154d7935210f44e354bb8d9e1b1ca5d54d5a9aa293c26f8a42a9ab13942718c1aa86b18d4a1a54d386920aaaa68c3db1ed1533e2728b46a99b0a64a3e4335a68e0cd2a65d065056a4092a64c7170eb14756400812c83cb47540f247938e9e1e4c8f642ed85da07ea748c3fd1d214e6602d93de85c70b8c9cc8388a98f1e04a62c7010761530e07293dea983116491754bf805e3a329acc7530fa51fde9ac87f6a97b067c07954bb8a761a92a5cc61308b552de31a913aa96b115407d54b382261212a58c42723b152bea57904b0802411aa57c3fd08264162a56c0c904e552ae9ac87cea95352a418d831914a552a65f383211459529e5778b21064e27d2a52c6350636442aa51c26d0c293d2e7a583fd1e8d5286a509047080a3c4aa50c41707fa3c52a4fc40908223c4aa4ec3ff1ea1526e22a8614a93306340cc80f2a92f46148cd83ff1eed52562139200855b16042be82e727e600641565335a72e4cd29c7d24d271d4c360e9930ca3d716548f554858c9a5212a1bc59d286d500e1079402a60f01a4983472b86d21caaa49c49f291551ce2de9472a38b49ec8e2437f806e075a0c5c37f03154bf606192fca5c3056c9705471827e51c29d4c03f27514be632692f8a7070dac9c152ef83664bba400c6f910011f4e0e487d28eff1bd43bf5491831a066407c548f8122177c117548d89420e7aa45c5a3073d522627b83eea90f013c09554858b2e16548e98029077a133aa41c7ad026152060678432a68f19549a3547f8b7a16fc36f547d8c860b82a3dc5ad044d51e61198e7ea6ab027404c8276a50f1bc42fc928726a951de00f801101e202e2a3ac2c9059a3a62a39c5e30b521662033c067035151c60f682fca8db51b415e946f85aa43d2a36cffd057e3ec27d7cfaf057e0af47f54faf9f5e0b54874546b844648a248ac62d0555212e0e783970b96482a424c849109616620ddc1b1037606dc48f49019202136c48a5469837e06dc5285467a8ce104c1fe9150a8cf4514200913ea8cb151c2a58c2aa8c727840918aa8a8c35184092811f144951864eb8123151547168e28a51238a135c61542d785320b5aa2fcff920c20b548d1545d8c161662a2dc6c70d9e1a92a2cc1b302ed4bc60d892f0a77f4efc23f545785aa0b046885455a87e01da556c54f0aa615445568511155d31fe01f8c7ea8a7130c31254518a9e155457a8b0308862c12a27c24704ed51361199380a8970d1c13b5449887e2be2a23c7930e8950ae2a985552855511610a81dca8871d2438754418392099c3e9543f8e321e52a1ec2530d4d50ee2468c14a87307fc0ee54378d0a18f2a1ac637184550ce1338292902301644085431821a04a2934c5b324d150be351853ea85b107ca1053ed895e4fb2a15cd0b2516348a3d2c7a5084550a62a985551abe4a2c70653fb8aa615449fd529180a24a426abcd572516381aa13c10d0555011610f8044a84b003c00f8128a84715442aa9210a6ef13949bb542180ba16ec1d7541f89ca2fea382c7070e0950762a785510a794efe2c093bea83716bc95054198b1e1212a0bcbd118460a145af54158aa21554a09c0a90be60fc2a08ca39281f112451d4a338a9e15545208a330886290aa06c5530aa24872a05c2ff0665502617d91c8a80f0bf4153523ba476049a3c1c4e90f6a1e0aa02c28f15d1) (ReplayFast.packedGroup 6 0x224c2de84e309ba047c1998b4116c64cb4ab0934719ca2d149038b3f07921f6c2269542ac4f1aac2eb8df72c220c0405684e309ba0cccb12899b129626cc4de86ef023e4cb4ae081591389589644985bd015a1bacb128943103a264c4ca811f265a4d1cab08ce5132e0f2490389910fb60f6c21f8fecac4b0a1449e896f12e2047c99695c102b225cab11c6ab2c435844b0fc9752c3b13946fb561996c6585eb0e897092eb585c4ba4b6396c60a1c1418bd6ac2f585c147961896c72d0c1478b6292eb25d44e3561d932a0a144de561797c20a0c5b55611ac22585c5f3828316e1585e8da925aac2358444e64df7ac2e37dc49482851245586e4cd875f129558661438b46ac2f28b449a82831411584e24284baa99f584c1478287299d584eb0884e512eb25d41428998ac2346d44ce55618daa5584a2e560fa68e0ccaafac10f096957ce00980210171579e1dc806eabbf063c17e53b3801a4ecaaeecce5055555162a69544ab6344bc7e082d3220556a6abe830f1079560614c876eaa13233c18688aaa9df0d9c5d0429380ba0a4a16bc11f0cd60b5aa5bc6dd0db60444a8446ab811a1aaa48cc1c10196115c07c48cd8de60e2210cc2fb04320bfa052c0a52bdd225648c88cd050a22528f5c6ef0711477e5488b9d06d62f92355c6ab0bc616f430a94b70d5603dc12c808723be0e5c1dc91eaa9cb43d415b9064a9ab410486782bf22b547ae07b8257016a55d404386d529aa089c0e795a923d651caa6ac5d70daa086c19995f52be5477e06580f70bc6583c21985d70c020f5c9da83a70a72477aa5bc6ab0bc6115461cc5bd0c291aaea7780f7264255d436392a50d9e1b54502955924da133c26683b5077a18542c985ed25aa046423b846d06ba14f4a6a8c3929ca088412982fb0d564724b0894b72b721394aee54e58a7a1b3c363825d0d4a0dda61cd4d51872577c27095e6a9ab5394a6a8c3909c2577aab6c28516b153be36392a50daa1154ab685bd140a18542c994ef297a53c61e484cea9df1b7436d86d5016e02d407580f123a64dec0d484cd077a045c96a4b65a9e22d94ac08a4e96cb139426e8c28940b28145b295b12b02575a5b2ca05187253bcaef4a0596ca56c4aeb84d9144e0a1450255b189ca1374ad84b659872577c26d8b64abff17141e055f58c1e182c06595ff00de583cae954b7abea52dcb09561587fe3f8ab09cbe516df0a145b75605ac0a142a814cf8f058240a2b08d5c3220557c6adc95f0ac1f0e64ab6960d819610ca541ca83173e0d9c549560b8dda1bbc5f04fb5857e3ed2b04c43f1539581e2d38810ac0b14242388542ac07031c03756018d9e1b542398630abff17141cb860b0772574aafec05b2bf700c48f455f980d256a2af1ca832bc52ad62948511156957de0df81b30372275aafad5f5050a17e45b755f58bf22f92af9c21b281557c65f48373152557be2f6824494eb29d454855ed897614f2a5ec18f297957ae063813f00dd577eaef8a52abd3006c00b800d03da474403755e7979e0a145ae55e58572432aaf1cbe915260dac5cf55e1a2163ee416090c0abbf28bc1428a0aabbb275c1b98a30abb73fb47fd83fd1fb9576636786c70d4d575e5278a2b050a281aaead47123d54deeaac937aaba7074c2cc82a125a92a1e1b0836d06de2a1aabac18f2ae957461b08bb706e62a02ae7ca2b035a2a42ae6c333042a0bfaae5c1d1039a097aae4c25701ed571e2d08e3896cb2d941428bd8ab6356c45b055c58c2a17b412f417b86da1d7c989817aaaff0dd4abf55c38c324422a6fd4df089210fc5df4a7595720a1453a54a586de5292ae0c1b106da1d7c9898170ab7f06c41b69314950b0db41b08a84ab7b1b3c36a85950c6211cc01455bb86da0d845364a8386da0d84541556d8b1655b2adcd5b7050a0db41b78a7aab6f0db41b78ac0ab531b7436786db0d8e56a2adac35d06ed56ce2f583ec987330e45f1828516d956c6614828517a956be04d8099035156b608a8349054956ae08791b0ab53497c0fe55a789b228faad2c4d91091568e09289dca643063499055a1832e0beaacfc5eb240156761cd83950969566e0878128ab33555425d5597918e10f445d558989ca5622acac46909ba2d8aac9c4e316b555ce0c79572a96b032c04694b4ab23484c17d41758cd2147c0ac8174a99f533c5a5558f88862cfaac6c4e31365562e2718bccab13138c5e55587a63627daac2c4dd1619560e32187f6ab03136452441738a5205caabfc53902cd55f64218315113d559640d831510253a8e751820f20211d7e0d8836d07110b760e781cd044d0b5e09b82d705320b743af52518b12163c30a48058a9a4b84336956482eb05d44029250aaf7063c26655798a7247f2abbc2fb05f204fc0fc5575833e03eaab9c19f01f155c61b380da88d711ac26647f78dd618d42fc87f70cbd55be0cb8132aadb164430a523982ae0d9c91c556b876a1322ab4c1cf03a60be2ab3d21323c555963de8806aac716f42ed476fa7060dac0ab876eaac30ed4aa4545d8c1e5172aafc6371f9152768a9949d228d5576800848b1fc54c6e22c931aaab704940588f0aa62b4c541c4555987360e5c264555782860bfc8f1955583a60e6c3178598aaa7063c95847c383ce1f0a9acd3590f01553e1e783d52a9e12eaaa8c1d1039e52b2aa7d1ef29b1)))) (q (q (ReplayFast.packedGroup 6 0x47c4bf96110642590429d835f06ea5294597961905af152ca9241758d5637dc40e81b52c2209a416b893d2c7657c431a8d972c4e047c0ba84dd17ba2d8c996812d2ab62f326cbc1b5050629dc08f84dd09c605d45b18b5b265a2da249ecdf72c2206d414782871302589c31a8373023e13740ba8b63168a4cb4096955b27b520763558df72c2209a49a8893d2c562074b0d894b0ef61cc4ac686ab2c2237dc4cd84dd2c2e047c4188d9713164a0c28684e5294a25d26cbc3752c8225f240ec6ab1bee58446cb952f0d5609a46fb893d1b2e533c40e93092c2214eca5289829b2f1aac134893d2612365c9318df7023e58acb0893512c4a0a14a67877b102e1cc4941850d13064de4a52c1430d56224c16b86c70daa4d1c8f1846b0aca1714909842b2c3e4794ae695c4a61337dcb08837526120dd4b088285299e59049bcc4e312dd4c26a6796412a5d24f63558df72c7a5844134893f127a252caf884e3023e26cc0ba84dd138a4cb4b0b493dac7a1b54931811f06e605d426e9617028624f44cb84e301ba264a931d4ed128548ce3b493089b2f25ac4c349419282250c1b58986930b17e49ca42698d561b3cb088df712d20c544c2826909ca138c26e897516c6365c29d93db26f22f32134c98506661aac6fb81b52c2225a418a826906be1b3c27284dd12ea2d8c6cb850d24c658ec91986e30c6a14d49bc962717ba047ca9e5379850656540588a76a4c706d41478287299a589c4c08535023e05d45a249858d5637dcb0883332c3a138c4ba898509ba585c6cb853b2c6d365e36386d50aca15a40c794f0930b25a418a9351127e18d4b2896532c361ddc3f99378927b17e414295330a6624f2134c2d70d56588cb088df712d20c5419982691b2e498c27184dd16c6261409694a5179926163638984a4c70b5cb1186ab2c2237dc4b4833304d2365c18a95f11e6a037c0718eb707aa440a6cbc6cf0d8e0a3cb1384e327b6365cb1f89809b2f0c541b980b11e6909a63558969026e584418a837d0d9e4d44b1e92632c36266c4a589770eee1dcc1b6876305c6365ca88951d04d21c2c14b815506b1498e355961109c61b1c26e96172caa58d44c2c53b1002498c2b2818f08a62612b2ac6ab2c2225a418a893f2ca2594e31a85f9227558d6b1a8992aca316a4b194985a4da18524b4c98512d1593e1b38369152d593687e910907fa4402b25c041017159261b9817482f7047c0bd564782b256fa4a0c36506e22502b22c441180d590e1678ffcac831b3c363963f8a761aa2b1cd3db2c722f32b1ec1b7035a250ab1dc98105062dcab1cc28316b553361478287299958de4c989b32c6b0a144b756338bc61802b14cfb921820af4816493f927e267aa1ec6cf0d8e095ca1e561f8bc653ee2ff8598930b53ec1478984a96f52dc0144faf8dea3eba919c12d2a4e50d47e442d78d56584416b8fed864237da16bc2d70d563fb46fb923304b2095cb1894a52c4e047c7dc8f7f2ae30b447e454a5851e0a0c53b836d023e3ee2919c6ab1fda584416b961f0bae16f40ff94a51bee5844b1892332c4e047c26e8b63268e0f341e49628a46706d4056828f05061bbc53b836d0ebe047cae08fb90eee3f1c0c18157049a094c3938fa11efe054c2ef822d0b4200c491954a59bee584444980ad0d9e56544bf9627023e13745b19571169258c42718bcd2ac24ecca528614ac6333943ed5571823e13745b1897f0c060a1c5948643026e138c5a09561167e11343fb854d130255c4aec8375165d565614782830dde29dc08f95c109c605540ac8b5b16d214d4aca850685af1aacb1582d6ac4b1d7ca76c285127946b61da934693071374b0c42d7ac460b5c3558df72c22175c7f685bd0d8e260cb0b934723ca478c1e492132aaa04642b685ed0fb606349c084e32c4a273ca76894a93071374b0842d78d5637dcb0888931fda16f4272897505ae095c2f1861508a633949d995f303fa51cc11383cd235a033c4c142d78d563fb4b088df71126175c2de82d712da20744a1811f09ba138cb0b89932ac233949d986150fb652960fe85ed1f26099c7d042d78d563fb4b0884e512ea16f436386d509ba585c16b856d031e133c1e683bd03fa089c12995d9294a24fa16bc6ab2c223fb4272897509ba585c2de80ad0d9e1b1c36a83d50792114c26784c90c2a065c0c795f923de17b41ae8569044e143412995d9129e0b5ab17c119090558b629b86a4ac5758ac4ce8321125158ae18c831b126d53eea7d8b7cac533f040728e72ac4f2a4cac1c28714dd550e98991ea93032fa41438b4c876701741d9497d89ca25d24b4c97d12d22602a7dc2871651253e1b7836d129d53362718b40a6a31bbc375899a931f20c4142881c930b0a0c5954969850a25a24bfc8c9050e21fa49fc97b050a273a16bc43b079224fc4a58977139a273c4c589810c6a0b5a49fc6030daa4d4426e897f099e04d44c2893f2b06253a4c2c11f02f21cb4a7d8763130a53344c7497f9382560c4bf5351929a26344e881ad0dca4d427f6c6ab015a589c2eb95432c5237dc4648a932c22224c2de84e309ba047c1998bcd16c64cb4ab0934719ca2f749038bc107921f6c1ed84411fd958a6b08828314ee37dc14186ef0602138c26e811f06662d6c5b195c1265a05645b455438d56589c2eb8df7050e0a3c43f8a6f2c22) (ReplayFast.packedGroup 6 0x38941d58d410b664a84726840d2d4515ce6218df307ee0fd42b943ab9b2233046218df3078a0eaa6c8cc431be6104420785739ca2506c72643ab9c16310c6f9809f1b2201442a685490a9615cc2b7859b07560e9c3c8848709621c1c2308e429b23310c6f98d9107a632026c8cc431be6014402d91b698875a946a085a7188632046c88e0b00b6102c1f98cc11c4a012404f91b7841e46da6c8d6a51a82310c640969f1aba01b41cb81cf081610241f98cc11ca23894024809f005209640868dcf056e3642621cc4308163302621c0431886151420483f31ca238942f3809f240202e406580ed0f5a1f6ab52c40b19821024b51c2571ca15a7e2d393f581ca204269fc5a71a7d47d60168078a36f00c405c80d923d11cbe378855a837f06fc8fa472d8706192c36f472781524fd20c4d1b703f905e6b4f82d5057e3eb20a9c1b5023e02c40bc872d0e5e1c9c39081530312039ab50c651099d5a7e7c182c120415a7631682a6ad3740147f183fb1fe5034606881faad3318ac31386de89a3193436f862b09a11dfe066827686830c0c14c877f0ed60d02323c6470c8a1662a7dc5fd29f55a5e29d8564ad2b0ed491e9693833e10dab47c5cd2d1d5a461f18438ad1f174c905568d8dee1a92b45c45320470ed49b44ef59dea0b047865017a046405a23dc649099d01fe23d850a80fb01fc000807cad0f1bec2298564959b5a1c566896305062bbab1bd6392c6d5a2610f81dcad0f5a1c147828512a15a1e563828712ad5a169cb80292512018c13c496595e225941478b20ad07073c13d47f18fe21a3ab40c5ef07d159fe26789c8acfb559c8f2567ba7a20972b3cc6fb0ad959de2d485870bca48ac2ed5675841e59b257ed449087e2564b358afc8fcb0f6c30286e50bf2146c334861b0fca1dc43d184f5030b06142114a5994b2299c1428a5c8203040c08090dcace716bc3004b9595122e541b58bc4aba32974579836b15b5477eae891deace309b4b2f566f8de21b9c5f4558f8502563ab1ecb1f0a3e2992ad3d5b92b4d5236017948ca60f044498345c78bda171a508c6f91421556e2fb955aac1706d4b1e446b8c9a11aaa88c6eb2c15543e339950e862b0c54a8855498c9a5522a49c033292559b62d0837eacd71bec95255018caa5402a6dc5cb29b552562f59494a5f304f497c47a58a9a1e92b34c41107ee3cea7b7cf6f22e345c4204841107ee3d52b32d6652ccf599c20484111e6d599e79e841722215996896911708163d0aad2c3f7221d15ae0e0856a982b10542038f3c9203305460e484f909e240442a484fab4a213c26e88f8ab4b1394ad2566381de098ab30c5eb07d145c6b3083f9081645c2b30cf5b07e63da2942cb1d161a13744f9480b90164a14250848b20055436a868c1aacbf018cb09565d832e141a7b1c3fb1ec5596e28e852918315896053850102cd53a678b83f31e293c46b128f10a89353a42249448acb309f41458b5a96a709f45a95657864a2942911c1c108ae488ab2ac45901ed594e06480f2aa1b5434521965189a62922a86c4e12a1956e6adc827d05162daaa97d52f17c55906563860915c9569ead38aecac7727d44f5828513c92c4658889f709b227c2588c4e5162156a626b8b0ca9571bc4a55855aa94756a457745c78b8e528ab1ac5ad2ac5481685192051dd158be21f8c08885717142158614ac4f123c24e91a69fff128c24d848d1ffd589681e83ff207d4a3e9478ee2ac472b2457382851609587ea648078ac3b136c5fc500f80b2016c807561b9f763f242498fc2ac2f3b741f984091dc142761f9909cac27171c0fc5605a0c60ff482b55f7abee12ac24a9134abef446424b9112abe314e4b0955cf809257362579296ab8b0a044ff55b997c20a045a355a995c20d8c53355a796360a14565559595da29941b18adeab27182c8ff960c942314ec2b5430f861e2842478c42d240d238e47888e909b2238aac6d58d230a12348be558d8916127c8d454b783a652daac5c05b00b24262ac4c62f2c5d55f601d8e76aab7167c910509780b6016484b553d8bda1852a67d4cf2a792dde18a8b76aa3b3d0c1fc9124a9bb5374ac4951caa7b57dcae75525822611fa931d52524c554ee45288d910d622d448486430a3a2012a97cbd509ba28aaa8ed51d14555496ad483272af9547626f8a24a6ef052c7dc4c15982a136c522527ba6ee49ecad38a4081eb063c0cf80f4aa1308d405a825ea99f57dc0db81b113b9533608c84baa94b08cc1ba825c8d2754ec34953db825212da9bcc10f0c614d4606e853ea613057cb0242938b760a4a955c44926c5498ea848856a48b11bc2a1481d86de20743af51f987fe44828b7cec101be3d126cbc5270ab52d8e2f5842707d126064bf95b906e6589a052c6dd0db617b412280a5014206a20c1d47d03060d0a4bfd63b051e26024bec5390d4924f60de893c8fff49148b787ff083210548b8493d816214a4955481d8a6647e2355cf3d01be3af216bc1d1039a096a134c373133d05d635596111bee24f45b1958b103a09a435581751bee2d8cb13893d2c2225f43558df7023e25fcb0883212c82365c1af83752c320b5c5cf4b63927a1aac6fb9611103a09a40ba8283112213745b184e512ea564c6cbd6410a760dd4a52493d8d5637dcb08881d04d205d414782872c4e533ca6686ab1bee)) (q (ReplayFast.packedGroup 6 0x2bde5de8a38953711dc23a84f70b320f9c014805109360e421e3c3c70a8e15340f08451075610ec1eb85c115362fc457b8b0b893e126c2468de709ee378a57bc3ab0a9a151c22881e1078e10ec1eb85c10a962fdc54d8bf115ee11dc5c14af78a9a151c1d5845103c20f1c21d83d70b82152c5fb8a9b17e2235c46c96c90a16065c266864915ed2a6e2a3854d0a962fdc0c0932d08d212d425d8b850a1a14e408e8a9d18162a6c96c8b0a953715342a385391816235c46c96c90a962fdc54e811d0a1a4cb45c284690302476427f942507da163c54d801105520d74585d581174d2a6e2a6854711b2235c2a58bf723a61334324863518110f1e2a6854711b2235c2a58bf703c211441e38a9b08d212ec02183cd146d2a6e1d5845103c20f1c2a6854711b2235c2a58bf70a8a2fc41e68a9b1616132c26496d3032e063c0d0813d2d7e142c1f3805e9617152c2a3854d17ee078423b8bf1075611441e38b0b0086126c1c884f717052c2e1d5845103c215342a38bf11536152c5fb847511b2235c585819723a628e45c8850907ce16642e68bbd89c6302254dc54d0a8e236446b86732d92302c2e68a9a9723152c2a3854d17ee11440f083c708ee13dc2a6854717e22e0eb6883aa96170eac2a585470a9a2fdc23d8af78c6e30221e3c54d0a8e236446b854b17ee0f1c0238a37074d2a6e3198c08946f11a4aa4937309961b34328819723a616641f3850a8ac35174218843707c2067cb508598885f0664217850a83c315342a4854b0a8e10ec0f08561184a2ffcb558907899613240cf86d5086d1586483854b0a9215824d2d6790c9255ea483c9070876078435e854d0a92060435b89a5099a063c2b396790a1a2bdc5de8a9b146e300c6028c01064e0dc42fc92e907112bde4d281e12ad526960f0843b0d8a15b40c784cb0aca14349518649120e0ed42a68549030e060435b8bbd1536269451b8c03180a0c9c1b8939113734c4c1c44907887607841d58b510df24a8c2b6818f1372241c2668649076a15342a48b90937315242a589b9089a309a0f0c54b15ee15240f0856188762e0c6138bd30ac2159c0e0828f137115862a58549184e15345fa8561089a26e414594b516152e0e2a5854917a64a8c4dc828f184d2d4637c969695ef10ec1d5845103c22e0c5f7854d076a15245de8c01051e2694142828b16a24c6c57b4bef8a9a15244838bef0ace59e42b684ad0d8a1b1c1eb84cf0bb6067c0468437177a26941478c0097df15342a481870302063c0c881c1099e11ec36286d50aca5a5c21b850d180a2ef46018a37153626941b883272a864e42483c54d0a92241c0c78191099e11ec36a843717232fbc60184e3146d241eb3c856d0d8a1b1c37c84cf2d26241a5c1c589172215b43628b8308fa0eeca8a4b83972215b436396790b0e15342a488010c02306493683bb033e050c21b8b830ba22ef46028a3718020c3419b85f91b5530662c485870a9a15242a58bf5090a0edc00f83ef08612e462a685490a96063c0c8926d17ea0edc3078436920f15342a496bd17dd07862a38549120e15345ff854b184a0e6c228843b2d56078460c9561086e032c4e1844d186907862a385490a9a2ffc21d96ab26d22d9c2a58c25268e2e4422883ab090e30d422689c32c1a032c21b86d50bd6564c26783ef01ea57e4007808d074e2c540f0849f1a9d5b4eb698de3095633d2b69c4932da55b660cc850aadaf152c2a38c290a96151c21d960d089a26eab6ac6730a155b4e24b8ce0a66710c421986cf26654cee28185050d9e4cea96cc16525b15b462a3854d153a121c51c8ca90242376c67083f90256012464f56cf8a16066421956cd935e113460956bd8a9a1524b5e56cb87ee37b2654c4070926102c1f984ab1c3632a46758e15ab9e3852b64c6770cf61662b63c44d18515b160658436ad63168cb5856c3938218cc4df56c18f021ea425596af1c7e32c412b82d51a6135260078d48ad7f16fc3268598ad7b300c3198c04ad7718cc60556b9809a027c05c56b7894612349508cf4ad6b012c3cd56b38936379ab56c0d30051178637d85648723128c67c40978a9a152404b85e107215aae2a685490a96151c61283b517fd002600480b2ad4f1be42b244518b5611423d3ce3f2b9e33fa228c57f075615342a396ad2d6616a46f6841107ee327c6ed93ab1bc65a9c3d587a70b5a3474b55861908a15aae06c809f2d5602e2b59d6ad0b5237b42068de6ad3f1e1c3db969ead5b5ab41d54d2f895e34bab58c4932d654a4e949839ead5b127c2cd840b080e10241f996ad2d625ace1cf92932d5d5ac62bf85a91c9232ec71093ab1c7d5abe2a4854b0c3e1182b56c03f0b5216b469d56ab80920b5467056a78c3e15242a58d04ad4b027c0144d05891a11821d5c3ab1a0a15242a596a51be600f4205840708120fcc6608e4d1ca238942f393ab1c86040c24a84630e0e1e1c1cf85a704ae3502b52c3ab1a0a16ac1e98c812d563304b5296a6ad570f4c64085ab0a9a152c2a3804d074e0f14243814b1c165aa6274805b0f661c041d656a79c8646de2a585470296123c27491b70f521ecab52c41107f2103c7288e251c9a179c2569489001e0e9ab51c099013e1d42b4fc14b09d146de2a4854b0206118a6c8c5ab074d310e08780288ae7016c1d643ab988637cc6c88cc10ae6) (q (ReplayFast.packedGroup 6 0x124c7d947ef8956125487b476f8b5e4e9235ec04d01711ade04885718d6e15c42b781e583ca08ba35bc1d70cd61cfc348c5750ea608ba335cd9f03ad060e18482990c8619ac371863503061fbc32f41838ec21da40c146338c921322308c3850c221b7a307ce591cd60afc72b45618df214dc2b244518a6e04ca21ac16315ed10b602096a4878f07042b343b78d224b9c8f543abad9216641f0850883c3150c9c5418782ca19fc1ac417b863205ea0c0c961089a2c6a02fc43b075611440f0805f03020f1c2b68191076e061c21692b4830f0edc02f843b078e15b40c98191031e07842b28535254606042288545086a209c41281870ac21b54a2e847509991586b6486df0ea219341f08598886b0edc02f843b078e07842b2853503025a2cb1c43b780be078421d83c70aca14d4951854d076e26842268bf2876f017c21d83c70ada064c0c781e10aca14dc951818108a20eac2a68545086a192423d89a509f21b7cb1983c5075611440f0805f08760f1c2b28561076d10d621a844d0d6d158627b96b7161510be22689a0878f10ec0f0805f03021b1421783c70a9a15845dd8bf30516113457a89a126360a145a745618a9a0eac02f86fb0df20f1c35b8561178a0a2c3078afe8ac315341d5805f0df61be41e386b7089a10d4319856117864c6c1458afc8d6f303c3198c0c8c1f0f1c02f86f90df60eac2a6844d086a4c6c2b08bc5050a2d5a2b0c54d0c6611c65e1828516a910d64d68633135510be29a80dd031e159a1e3c18108760e4636386c52d29061e2c4858d077e15820c0c05f03c211441d5854d0a9610ec0c081870d8e1bec37c8bfb186630bc22685f9137e070421a856709ee4e9429a943b1c7d061e21d805f0a9a152c951818700be078421d85650a6a4a8c2a596cd00be10ec2b6819103c2159429b845107560e4458587510c1618041dbcca92d96376a1c8c391078a10ca0c0c05f03c211441d5854d0a9610ec1e381810c660edc2b2856d0a6e06445fe842d0ea10ede1d581810c660f1c02f81e108a215342a586f917fa0edc21a842d87222c2a0c0c43b00be07842a6854b03022fb429a85670382061e5fc844d134506061e3805f03c2114421d81810a6a2d44ace85650ace4cf40c6819103820f849d291fd086e152c0c3844d11fa4b020c3c54b138226f44a385f90a6639220c0c1e100be0f1c21d845107561af40c381810d6e152c5e3842d0df2304c60b844d0bf226bc06581c1086a10dc2b384f7274a143455083c5079a0dc46f68c7d0d26524c20596c0885b152c5e3818703021adc2b292a30a1a14dc4d78aa1182e02c451f8371064e4c521e3c05f03c20eac2a5843b0d8e159495185370a6a5b341dbc6590c665b0c2268c3080bf07841d5854b0a8e10ec1e3860f00be0edc1da842d0c6e30aa216c3b50a96151c6148b0b0f2e2d842ec828116190f8e243812c876f10ec1e383ab03c2183c02f8b0b086210cc36a819f247a5b5a02fc60f078e078422883ab0a96151c21d805f08e20e5c1da83b9076e23e460896c9096a12ec217850d0a7204746168aaf11d20f841f1842d0b321dbc31886470c6a30aa3b7c5470a9623e4523811d0d7a15140c381810d6e0a5c086876f00522ebc0248381053e2e3c31a8373060e5194349922b2ccd23a62a5854711f2060496c8751175e1b54a2e954d0edd11c602f83c703c2152c2a3843b120e304423883e3290111c60f0843b08a20f1c30783d70a8e152c48388fb11f212ec238867700864da45b088e9086e1b546148631089a043499489ba91d3152c2a380cb153626ea238c04328ba10c421b83e10196034c2cc85d1011d017e30783c703c211442a2854b0a8e10ec1cd8b8307ae23a447c8c1108e211bca2e8431086e0f8c28084f70322069402f84be97070e6c1e381e108a2152c2a3843b076a0edc47c8c1108de51742cc83e10f2e1d445b080cb17062a6e1438c288c1f0f1c0f084510a96151c21d83951536183c5c883b5077223e4608847108de0e8c014945d07c6033c3a84b91872a152c2a388e911f23044238846f074612b4a2e9333086e0f8cb5648e988ea11a447485608c1f152c2a3843b078e2a6c1d583d3078a241c608854d0c1e1eacb578c751c02016c1d687910f6e13a40a58cf5096638ec206840f1c7e32c412b82591a620b446e1460f8a96151c21d83c708a2078454d83ab078a241c60887b509ce13a432c8b910c1e16fc21b8c29033e032c226967e9723152c2a388f9078a0e54b6496cf0cb20e8c2a5854711f20f149b4839507c20f8c2cc8b9101a610dc0ba85da9723152c2a388f9072a00a40af95790c6a30b254dca9b075611440f083c707220e5421d83c50862583421986d51706067c91e854b0a8e5b1a5c1c54b0a8e20b44dd83b508ea158254dc3ab08a207841e3839108762a6c950933a8723121c1d3805109360e4427b8a9b8946123467a43c78a9a151c22881e10a962fdc46b88d9078e2e0c5f883ab0946126c54d8391170b01441d34a9b8a9a151c46c88d708a2152c5fb81e1078e2a6c5c191b32542321c1fc8cea95370f1c2a6854711b2235c2a58bf703c2114454d8bf117070e8c1e28a3695ef057c0144a9b88a20f1c243854d0a8e236446b854b17ee07841d58b8315ee4f2454d4af78a8e15342e68af697070f1c1e2854d0a8e152c5fb84c90c92) (ReplayFast.packedGroup 6 0x2a40fc90ad04ca523a615c5ef09fa0fba613c72725320faa605c01707d5028e051842907d5301627e96808af352c412f457783f649540328276815f02bc2088419079e43c49d78fb0815f104405783cf188502be61984870822309c2568c0b180a00d60a58103072600d402d84c3185615e42bb83b10f2a1c9438c800b024e02bc03b4c2b8296040c01a805b0986119461587b098870f148724c33a4d210441e7946f204930ae3928719024e02c403b4c27882210641e790f098170f3c8774c0587a60f3c7584c0189ee120a5fdc2bf05a20b547d54bef97de0af416790d497df3f6415b8fb6950b458425591448e6b04dc39a83148d2b0dcc31a8694943f14cc9638a190bee1ca4919825c9433055c1b58176933f267c4b3828f15e5267e145828d133d2156133948e8ed72a1cb278a7c868316a430042df8492343a0f5cc010ed60d046008a2f259a287c1b08c010682294c5f78a2f259a287c42a8857150a17fc06482770bd209e414589f703d616640f38a1904520e1419991c905be0a646cc90c10df218b2542ca5318162fec5298341019209e43b58a2f051627dc0f392cd1432287c19991c9054e2a1414c90c08ed70d04064827914a6309c4fb81e714320d7c13b8229145e1bcc9668a1f2392278414c875f02ae0cfe3b5833e97f7294c5f7834117f61be4517828f051624dc4fb80c9259a09e4602827697f7294c605834117de19bc52980c904f209dc1148bfb0d4e309c4fb8a2f259a093450f80f903820b7a5fdcbef0cde10ec22c8a510682032413c8a5317de1a9c352835f184e14344fb81e717f628ba613c28b145d30662a992fe980b08a416f8a1e97df2fbc600c937180a294a5f7ca570682032413b822914a628bc9668a1f06ca295c4f08bef25d647341b44341945e294c1a0828f126d0d061a08a511802561a60bc52f2471300e2c086008cdb1b3c36386a882ff0f6c336815b25c213d43e0817f0f42108a1a0c557068229444f08613147a294c22186f10366156c3e487d50ed21df46014c0b926e30161478a2e9807294c36a8a2f05160db446691c913ee0c040f3932f05f208a41198297143e055c19f43418a52278216fca5103be079c50c829906c251a437a91c706820e2435c87770ec60b7a600c28b14a52fee8e481be97eb12fca4484ba97df295c29989e097a7010c6214a3997a6293c21f8a3897a710f4a074bbd999208246274baf8a220f6c27a498586720bf227ac55b262e13d21a1c6b9068524f6225893c86d31b944c2418386d2060a5c8d5f72c352e3e2c3858f055655da5aacb551eee3d742048f709707103c2068f5a96c32d84946905696c30fe4205904696ab2d54205841723492d568c2841122f12c9e36a965f05f92c365868f371e7a0fcc79d4b0d961a44441fc910e961b102c8fc49a18812268257fc7592b952bf60ea817921c60af47f24af78816105c8314ac58916127c7b94a9b8b5226ec3004325864a539a51fca5306462f9a4ddc5870afe176a4d6c58b0b06176a4d2c58d0b0a176a3acc5930b0a18023aac5910b0618023a5c1d12d0515c68f191ce867b4d1ca6d9500845b192c17d409399920e041c183850ae235ac4d2874b193a071c6bc875518ca082404982531b6a0cf45938ac505b608846cd409399921d54632820900b21d2c0e38d79012637ac2b88d6b0bbe269468d85a10062075c39f87530e9208b414c81e28eab1d542b889a507020e143ac89bb044a26b456249bb9a361d2c0e38d790562366a4d6c5710e96071c6bc89a507060e1414c8ac28eb31d543a581c71af232742b889a51ad60e041c28253044636d419e8ac48eab332410089ba8e9715c40498cc9015a097c3a5820928d631923a5c5711ad6024c6f589a5291e1d6438b80ad19921d2c6328c4500b24f523a5c5711ad6024c6f589a5291e1d543a58cc91cf626b24ddd46b1a3515c61c28381279637640498deb0ae2101464e4571815a093412481c71b6a331468d4093812615c412582571ad626944dd8d7927d637c41698cde93773274664838107060e1419e8b2705b6366c110806119be05a453645719a36024c1c083850ae235ac2f48245003e33141c08383054915c668d835f0452096c0568cf2812733246da824f1ad626940498c6500b2082412c8255193a311435b8d1a812736d41278cc904b2095464e8d1b012600dc2b8805d135b0f346e945719ad633244d282010ae1269666482671ad526861ce88090816101c7ba4947808604ba47cd55d0942123c8be48e991f223a4a118edb196e104472548e99c3a23a472583f711f123a64748d3704ae23e41fc8cb691f323e471749078392024437f48f9879e37a44748d3711f238744838e4b04ae0ffc65b490791f238741e783fd1bd123e61e78de928463b6c65b84171c9523a64838de911d223e44838de9284638741e78e2f128e0fdc7254947920e37a447c83cf1c5e508c70e854f0aaa4c9c1e28e07083e251c2618e3d096233ec0a59410928f153c2a985552771241e4a38c7b120e169c01f88f90a9e15544d08e2f08b6036410791e8934315442aa83f31341251e1ea855511f215444a389a1a42238724a3c3f31c5d23e665b88f91c3a0ffc6f483f9079e38ba483c5530aaa016402d8d5691f33b6c7258411082e38bc1e78de891d30f4c63d482588921cba3f7c7ef1f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x519445781b31196181437888250f9648340bf88c3118214e491c88bca8cb03242ca80270b0600541198375294a09cc93e879b03ce0aa25fdcbfb17dd510617781faa877153442254238daa09d2a08c35f26ad503ea0789170de2246aa07c6eb0dda244aa01c3fd23214fde26d8838a60b41b481382b5206d23061cc839b27fd227e95e93050f8d190e0588a188c830e5c1cd86430c82227c8cc88c09ed308cc12d484391964f7445d8843118e116c40f81bd0c0a111c0118395002a0e6443080b90a523dbc2fb94aa9087207c45d88cb004600541cc839b28063da443080b91086230c33985370a05210e40f80b10c0a111c05e839707320e6c1ed8159194a1e94421813502724b1e26588c09ed322ec46588d10eaa1b942fc881f004600541cc839b10c202e429980b1258e3da445783db27ed4e561b59394a80706d442153dd8c264f729fbd2d911854f761cb839901aa10e29eac6492ab14f260c68568910b0e5c1cc86030c0a10e446940bb872e0e6405d80bd11094f1e27284db278e23cc32488e4a7730e5c1cd813702724ee29e3c4db2ab22392357c0d50d5d4ee6450919911c9221646986af11094ec68e79340a6e75284a715351a25e4194161915aa67b413c88c82c91fc94cee1478aeca6674ccc1688beea6674ccc7c882bb1ef94cce15c82d320554ca634e86970dbd4c5e9a88542a62b5a64241527f8366144c93f52ff9ffa12548cf4aa38a2214a42908aa29c3f105c1ff8e1ea5d74bac78a8039208d4bae01b803f1ea90d362f8834d04894ba627c868098f705e463d4875838259e2439c87910e60a1443a4ad386320c1c56952e78bc6179436f52e393ca0a1c49052c18afa4f7295ac5a725c52566226843f12b10eee1dd928d8caa555a71dce3b051a0a2c4945285939e0a245f4523d8516264a919c28917c1481e92685990bd209da1a8c2f106a145f626f917ca3f3549c09289de9c7b38f44fa51e98c964e228e6c5e30bd24ab28e3c9f3163a138c581517d93de139458351138f2e15c2877c26d04bd4376224844d087e269a86bc4f707e141d682b904d07e6416a82bc40907ee411a72cd3412b663962121c2430c1a4ab27d9c94b050629da7d6cc9d0232478a7bac3fd224139668ec82749be313746094a17942e0c1c6f84e4b89b6306a71fc4e1185138f649a8289145938ee49089eb051e27d2717cf6f0152097a70ec1c101f1381eb0889831bed3806b088df709c658da6f8c30314592cb61838b2c9bd725946f5828d051626726f5c9cd05122f9a6e9c9b31ba62c126f4cde91f96127c7ec4de98942128c8a44dd9a68247626e9c2891799370e146828f15cd2e8e1b98ba29b6b299453484e513a5367e23684ba96232c449424b7da226123488c4a17942e0c645be4d9b9fca126c7f04d798942127c8044d6ba88242e26abc4111e4134de32582fe9a6313dc29f4d1bacb22d041408bcc9a0b150c29f8cfb89ee12ea679d3090a7d04062c781008ff3067c13c427f8ff233cc13f827d133533ce4bb82891691337e06580c507d911e61cb83bb027a133423c8598998b098c04e825c996f032413c4ca98366144c2ad47e5887e1f9264ec6552a5131ee57e904e98cb13dcac44c45876a1154b6247af84761bfe33e835c820308dc8d540af988a02bc20b87af204204042d080af082e1bfc75780df280620440a890750436430a3d7c101015e105c3d7822121851ebe20b80af02021bfc757815118ca1c3c3a987950202105c20880af21b6106486f840521b20f2410b87af21ad31960ff80df00f9311605784170dfe3abc016810103fe104486d87190e8e59b481083c90442435c9f390c29867016462246ff882e104405783d521b515c62b8928a8203105c20880af21b6106486f840521b20f541e48eaf21ae016c08085f3015247643939489083a13bc86e84c3075a1e4438386ff015e105c8714035891e00d2080c0af082e040485646ff8c3e3412118c427240d040605784170822436c1e490d707aa3abc02d802d01be040403c8077041e052c81080611f59040605784170822436c1ea8eaf0792435c02d857920ea170c04881c9071e00b408080931afa106486f840521b21c3c3a986ff1866523c11880ff04ca0cec0fc806900ca06a427f81668af3037c01685788203105c20880af21b6106486f840521b20f541e48eaf21ae00b406f805b18ca31ec856810120ea15e6104961f10a9040620b80af080a436420c90df0822436c1ea8eaf01be319463d81910bee02b42e18101001e005c0fc8277244a15e2080c417015e101486c841921be104486d83d51d5e037c6328c7b0792435c02d802d0bee02b40808c9d2186084c03c87110e8259d40309020993b157c6548c9d07d932a622a81c2993b15fc9e3825e820302bc20b840521b2106486f841121b60f5475780df18ca31ec856809103920f2486b838f00b600b42af8fad029601dc38787530dfe523c07f810104ca13dca4492550a7e14f42c793472be131ee1e490d7031e17cc05491d92912115486e84cb098626f44ae828b1329319605784170822436c1e490d707aa3abc02d80df005a106486f840521b207fc03c870f0e221d4c38087412cea408410b87afa0ea21543d780a921591ebe8f69421098610743d790dc988b082c9d84c4387de309c9fb4c33880a105c05790d9002e) (ReplayFast.packedGroup 6 0x4f542868027072a005442b884d108a214c3758605100a20fc1ac835f2572216429d88af108d03061ca839907b64bac0ac8549071602fc3e087c50f421df439c8609017a206441a95650f2502fe0ac81cb0f8e13c435d81070c4a1e943d880bf0182002a382c1cb07160e541cc885110ae2134422943b0dda06cc0ac843d07b632a497587c90f761c2c27880bf0182041c3828624907b121c460885109be215a414c839105213944354829a7aa21ba3b2c76511f649bc47285950b0616442c5884909c6240c35bd66b0d6e20a23b2d26f11ca16542c185910b161d923e6c3ff22a90b961b8935726264db2098d2d90a7d030e061813105ca219a3b0d15d09164522172c13105ca4fdc43542e585ca1cd441c418b872e0e641cd818a8e6b135c43242e5872e0e641cd853b0a6a21a4438883909ba21bcb35801d08a621b43aa88630bf20f6c0c5d1970986461a098c2e5031604c406185950b0616442c5873511f6139442447358b2a160c2c8858b0e6a241429d88e509c6212239ac39507321a0c35b88290eaa11647b746b791fe0a1c147817d110d04c606186b70f9a1cd448186fb0262239429d8535120a23dc1b9876111aa4ae447f4761a7ba542c4438829050e23fa098c2e5090e009c1ca80150ec220f40988fca8e6b062c172c36d06d1062e35b818b0e6a0b9241ec027002a0e6c243883c8f9b030c937881b0f9920f63b0848b02623f4a40dc81b11d620be9e388469037134c26b88508f9b16542c185910b16239447d876589c221223b0c3950736123c25091428e7b45b426191648e6b0ffc1ca83970736450c261913c85cb0e5c1cd8f4909863d3a00ec395072e0f5c2ec801c83170e5c1cc839b2296130c8a740c38a1a0e5c1cc839b2332556426593d50c7e1b3436a8135032e067c285843924c60c4c17087650ec21dcc0618857121a237c43781ad02b2062c44b817d0fc624743e6891707b610f417240c38e6a14340614735aab218fc1cb839b23324f542659263026a0c4c170876306fa067c1cc86d50872065c366850b0f9a1cd4434886310e2152433486e30e7a181443647cd8a76228239ad5590d8a0e5c1cd84cb031e15b421d863f23324f54931813506260b843b087730eca1e8c3b8819f07321b5421c81970d9a142c2868735109a216418a88448e6b0e5c1cc84390736142c0d687930e6a1f343f183688f9b238497e890e8f2705f43f191eb06c64b2c45c47359136220c445831587b648da189c3970736556436293d5233220f445584e5114a4a94454881b051e0a1c0be887a85cb1f443b8889281870b941cb839b0996067c1cc95590daa10e40cb86cd0a164664272886b114a242446c81ad02b20df418a85490e6a1d9405e80c30ee220bc44792e1259a22d2172c3970736132c0cf83992ab21b5421c81970d9a142c09a863f27aa4664260884d107a215c422883910a210f40d981590dda0f6c2ad8baf0f9a1f2435d87630f3a51f417292fd08420c4c3c948a1872e0e6c265819f0732556436a8439032e1b34285818f026a1b149ea919911422304426883d10ae21141be84df10a215b49528853107210ec409860502b20f6c0d780bd0f4923061cb839b0996067c1cc95590daa10e40cb86cd0a161b149ea8027002a138c270890d11be245c952812b10de20d409080b107b63c02450c3970736132c0cb83992ab21b34285819f0d8a4f548cc88a111e6211c473837d278e152447592a510ca209c0d6815901761cd235bc50d072a0e5c1cc839b06be22ec35b91992ab2132c9ea86cd032e218428584bb114223cc42388e7062a1d94398886502b24d5a35bc8bb24de230447988e50d6e0e5c1cd8847278e23acb358865104e047c0588f0509863bfa461c64b0cc9230645d926f11ca137442348bd89ba23ca45dc487004e0e5400a839b115f04ac40548818c960be2430c027002a04a235bc027002a04aa01bc0370d6d210e10b81fa903f168c9ef47fd8d9a1b0c332479f8d9a1a9a320c5112a810da63fe8369072e0e6432043698f3e230c1b488d1103e065c4608539117a210c46383970736134c963479f9086565c45d88c702fa220428883db25fa1e7c3ce87bd0f922184449c7c70d6232a2421c7fd06d24b74468481f87320e6cb6a436986d221823fec17d11250da61b4881f0ffa232a40fc8c703661b9c299817d11020e641cd88bb2b2e156c3e487cb0f3a48343f492fd0c12230c96c88af143210149ca47fd82fa22041cb8399050e207c320c4552c190da60be8881072e0e641cd836906d622bc96c87fd1176232c1438641103d1ff6461853302fa22041ed92370f821e8497e843f11950da6465817d11020e5c1cc8287103e0da445d864188ae58321b4c17d11020a1c40f86070dca14cc1cc839b0a9a4ae446192d9115e0da43fe939b0c8259ac467417da4720e6c1cc817d25b2230c43088d106e64f7445d92b9119505f691c886111a20dcc1bb94692472210c46893dd11761d5446585f9087e05f2a34d239115e234443093dd118e565c395526f802a009c094926ea473232c91c88c311820e641cd8539117a143496c88af10c251a446381b3104a1f2ca37d20d182d48e64309469118e144c0d992390bee4f7445d959711961814a555469a5ba210a91cc84325ba48e2a32c537118148e646393dd117610f443085291086)) (q (ReplayFast.packedGroup 6 0x5544af985690d6e14ec57f46b785ae55440e781d1272e1b1c13981910ad257cc35b853715fd1ade16b9551039e07449cb86c704e606442b495f30a82572c0e681d10d46096a321c3db113d0b5e16b885a85cb458482182bf21a10b5e32182d70c820b9443e464183a607441ba927c85cb21fc1b681b111221bcc36083890ef61cc49418529111a21fc44886f30d82055cae082d70df202c4952881685af21fc44c885b06e21adc3bd87730e621da41728889073621f41bb938305ae0474160864085cb21fc0ac851f05ca20ea16bc87f06e206c40ab8171015a0b5a360c87f063220ea35bc87f26da20ea333c52b250d0d0e3ac825c85c30d0c1704643823e20ea320c1d3039a2fbc822463f840a3b321cdc165073509ee306827a8b2b3764a564591853a0d722c5c6132b65160e2e1821d24c114c600a968e8a33027c969450580b616ec104943289e300f491d839e896f127c246917a8913126c24c848922fd117e28c85310a4a30da1cdc1d303a219fc1ae4399abe60b5a13fc27f15990e5e28585050ce6150a1cac36f06da2aaa1c5cdd31b8648f44ad437d9c7638f21b4c44d087e24aa189c64b05f9062e8e18f40830b1b34354417fa92e3dac8b984051eb905f6a339153228e0fec8af412b887a1902060c511087a05fa013cffd09263f72011cf7b1f3e0afc7d3401d8f461dc421f83db030a4aea00ac027072a00541cd801d004622ec9ed882e80470e5c1cd80230996063c00e95590d8a15a49ea8027072a0054428891709c64f6c06040c3aa6a1db2011c01d004e0e5400a839b27b6008c43385910b16160c2ca8849003a009c1ca8015073623940958121017746bc7f084891fbd008e00e8027002a008cace881b02561becb35968706d215a42b281bb06f206340c8843b2686030c26b813910ca23bc473882711a6221405d81592a89030e426884701862112011c01d072a0e6c011885709aa05f44234023803a0e541cd802302fb218425b402389ae22f200ec01d06fa05f40c5401d86260074011801501720e541cb845907160f5a061c3990736117c1ed80c309423fba1dbd20d25e10e2e04689ac86fb5564362801d0046005405c92a52ab21b341cc839b072e132c0cb850b004e0e5429e87db0975062e1b4837d031623ea1bec8670b22162c2c18595109206dc00e80ad0a1a1bd40bd418b83160c4e00e8023002a59ac05c418b803a02b428689030dde0c6c0c5946510ce591c47b418b92060074056850d120a219c1b7863506361bbc1cc839b036256fc1db815502b2199c28588f6826b2df424f848b226902fe2ec879a803b007405f926f062620ba00ed26f026a00740c54313804e0e541cd94871015062e0c593d50d6d062e1cb83990736062c47288472ab2132c18993b90d8a1b3436a8197031e067c1be856d254a142c21c843b104e239c47788d3036a02ec44283db0f621e940ac87388317062c48188c110ad062e2ca85830b22162c1cb83990736138c424955909960c4c31f86c50d9a1b540cb818f033e0df4429856d254a142c21c86eb0876204c426884528760f6c05e8605257a1e84360866910b2228439c829709e104d6475881b11f64f5448b84e310a102fe05f813502fb49bc40d4135803a02fa061c395072e0e641cd873c803b04d4061966b003a10ec229838b0c8614ec29a875502fa1e4c46e417d82fa20ac419883707b617e40c5417d82fa0f6c0c58705016221b42fc88708e0b0e5c1cc839b1ebe130c7b2417d82fa242a321c13909ae152c2868399073623bc39a882711a606bc05880bd0c0a1c1447392d928ca22c447a837b02ae4b24321470582b20f6c65287a4871704d4061966b003a114c1cc839b102621141c588470e0a519441c884d0162117c1ed8f648e0b211c00a802710a60e541cd88590eaa17e409588f88717214c1cc853b0a6a20e442c8755109a02c42fc94d0826b0e541cc84d509ba211c29d853510b221343aa88531ede17e4229818b07b62112061c85709ae23cc29d8535121a24741ca83990eaa246c7b785f908a6062c1ed88de81834f1c47540bf872e1d94aac86d507320e6c265819f0872065c366850b06260df409a93d52332030c286838b072a0304a0787c710521c140d687d7122e243446f891b089232a41ed87c925d61eec05f47d7835a0e641cd850b052e0e2c1ca84e512122364489815907b610fc30292eb017e54ec3e283590e6650423e3d3d5107903063b280c10e72556436283970736132c0c7856d08761b541cc819f0872065c366850b06260df431f92a510d2218c4368871102a15241ed86e50c0a19a405e87d70f464af23d8c3972ab21b541cc839b0996067c21c81970d9a142c47388d311de1f9447a47398a7620e439c886481831d94aac86c5072e0e6c265818f0ada10ec36a8399033e10e40cb86cd0a160c4c1be813501860a5c27881ad0e72030429d88e711a623bc0ac83db110a1e9495280bd104d03063b280c3052e13c439c95590d8a0e5c1cd84cb031e15b40cb83990d9a142c0cf81350daa0c4c9ea91990a1a1ec4060890b254a20ac0bec287051e05f444547b1872e556436a83990736132c0cf84390d8a2374952879390460a1c147817d110503060d6843b06fa11640604739890e2302278c3972ab21b541cc839b0996067c21c81970d9a142c189837d0c7e) (q (ReplayFast.packedGroup 6 0x4ad46fa49018b5a085c91348ff91fe00f40198c4c91ff338c0178c6891fb154c2aa88f49087170c42148fb8596344247cc2b50562350a47bc209298523d62e083c091e7130c312c8dd27821892477c26304be08ec1bb48eb860e2dea473c0430251236e46d8dd1056e364a472cd4d040a318a470cccb040a313246fcc5518ee237626191ec91b70afc1688d7691b315442a988c1243a231467b46218c3e1884699940d1a21234e6c384c31afd234666182bf1925232e72282bf1b0d231e6c682c11ca5231672282d51a6523064608d07198e0afc66948c1a8ae364c15e8d42917f153c2aa88c111a623144638ddd1c46101c20a8e111956116c1e483d501b237ec638805b0066126445f8ced029601dc38c878b26fa232a45fc8c111a623146ee84151956231c711850d0da21b2445f93fb0b1e4f841a048bf91a623044628ddd080e38441e48dfb1c2e130c45f88d31182153c4628ddd080e38441e48dfb1c2e130c2a98551184a147455648c591a623042a785530aaa0f141e98dfb18e20f3c4628e110ab2234467688ab1c2e130c5fb843f1851234e1fd83f511a60f4c1ea8de091a70fec200840311a637bc650825904ae36e468f82d11be9235614295ba91a723041e788c508060fd465788d30a1a1b6c0d3819501f609dc46a854f0aa217f49ba897491ab1b442a78553068209641ef8a0491a70fec200840307ea230446983cf118a094465748d39bde094465048c19db62302468c54f0aaa233e0a58a389197095c69347b380b61eca464cde5281a35f2463c41308023772462c8c5081a100470848c59c460fd471948c18aa2155490888c1118a103420c83cf195d23164608cbd081e0f3c71948c1918237bc20c8ca09183104c20a8cbc917f14a4556456b8a6e15aa45ed02905aa3ed245dc00f24e522e60209322916f155c9554815863618d42fc8814916b1ba429980b102f522ce29381be89bf137c50184e516b9137e26f84e1141522c68e3917d160e13844fb48afa9b64d1a456c8ad147a136451a48ad89b6507a3d9c4c30296040c27487b30e021ea49e2488f8b5a223a24ac103092a1192455c4b12521201e403813d099522a67878f45057e3caa453c2d51f5113ce28f84f2914b11a4265406ba4f64714480406780d6019a450c5d30b9a166244fc6f1255d227623784b491374114160901e9133034c01448978a620f7a44ac4491f5d224e23480dd0a7255ba448c891271113ce0ac84f329fa1f8a448d22b10be516a27ac159036613d2447c221244d201e26493470c9a0aa23dec66907620eb42db841f100e1ef495d434f869e0dda446c10b0251222e33986a691131b942fc9352910f14d42b4818f01b904be028810f096204ba442c02f1c31220e18b8fae802b0054903487f802a53ea43ec0152689040600a810090f700545e9442d802a10b21d5c015075521ce00a96c890e3005451b486f802a5afa21ac015086921b600a96848c8f0054323486b802a4b6a434c015296d219e00a930a90cb0054af44863802a574a430c01528b9217e00a947290bb005499a485b802a4e1242cc015271d215e00a924c90a700549864851802a4b52406c0151019213e00a91aa8fdb00543f64803802a48c23b9c01524151d8e00a91d08d1b00548e94081802a0202014c0150051166600a8598803b146c30285f90dca19a400e88030d190b863bb87730ec61da4170477fa3b2309cb30877e909b524405548499dea3c72423c62b09f21212422c405082e422a420c13306ed20fe0e981cf1a6d20162c08804896f126c25b43158a360c5241ec35f266520ee21d89a0907319cc4be4837807e34fa3d8c5970f6116460ae859082bf4fbc5de407f82be01fa41ac6f52cdd017e02f8cee9067017c6ef483180be31ca417c05f1c5920b602f8d829057017c6d2482980be34aa413c05f1959208e02f8e309043017c707481d80be38aa40dc05f1c69206602f8dfe902f005413282d725112056374881c9027165cade48058b1256623ebc39d2c2d1f1eac996c482f706dc0bd47b18c9e57523d2c1ad241d1e4e225952a8ee314bcb2d476d8946589a3b2c3612c9d1d5606995e685c70c341714751a53253ca3a5c2d70e960a0c14388c88e97263c16b473da1c202bc796470581961d421ccc8b7089222ca1a1c39906864b74382458d8b1a59ac93c4735831e0bfa382c70503a607441a1927d0e6a217c1b388ac8e6b1c140e981d1068649f439a836110b91cd61b687058e6a1c1444e82d7050a229a382c1d303a20d0c93e87050e9622b2382c2990e091cd616b875503a6073c64e86b70e6a1cf40e981cf193a0b5c1328895050a136447e46b78eca0b5c13e86b705ad1d9616b826510e51d56462828512211d2e0e981d1068649f416b8285116d1cf60e981cf065a2202382c2d703a6073c0e890ab04ce41ca360c05f1b7d1ade14088c8868707340e8834285af0b5c0e781d1295a1ada2c2c1d3039e32742cb85850b261634440884e8d6f1c1416b86c10d6e116a382c2d70e7a1d54aa887050e961114418475583a600940e68013025254823a5c6c111b51cf635b82d712225544416828f11891ce60ab893c8e6b210426d88be8e0b1adc16b86c10e6a1c1441647358d6e0b5c360844f088e235a382c44310411b0606a86130e951ade0e881cf05ae09cc9cb81910d8e) (ReplayFast.packedGroup 6 0x30fc64783dd088b139c31e86690dce1cec3de933e87bb067445f88e90a9e154c31a84e5185a1a8c20b8d58871f130c2a78553148e276c03b924b088a196c93f41c58346041c6c988f91abd002e24a84430e021e04005812d0c42121c690400b8f221edc38387950e321c942618495038a0e3c22188bf0a9e154c2aa88c10b6a341c6418103091e052c017812700b6002c2328463148e28d403b924b07ba188c22286ed09e916d63c88707098606740d186db034e0b542d2861f091a313423280ff0b6a332c173821b054a512c92a45b580621e543a385b48c431e543a381a3020e22fc474812d27a612cc6fa8c691afa169401888f91aa216d610281d6892b0e4c45f88e91a86188469984c3091a125468f85b50f221c1c2328103275e331a2dac44318a2016c1c98d330986041c688819d03461b6c0d388dd0762342c2da82e7043623e40fb80192a9609da24ac44318a20e4c69984c3020e34446a186210346524c3c087010f52237424a8d0b198e4f4c47c48d391fa31b2462d43f11b9110e46284430346234c46088d91a0e331c24683cd11ee33a4665805d0b760f4c671803f298e4df2469c393020e22fc4748043025a04a4a188487096603fc6c98d111b0e35f430f85a518fd23161c98107118a010ca1883cd11a5231622188d909860f3467444438726047446283cd07a612ec22184c31c1a0b54691444387262314247854f0aa615545f68c1107aa1b5c2218c128daf38dc16a8d2c8da3511c46e419d833a041c45f88e90da21b5c6a18d931ba20b3c683810d11fe251c64188e512064ebc6fa490389164ad247fc6d7033a350c6e882cf1a0e041c6c986d1034622fc4748487096637d401f890311ca320c1e68e0d26fa1e0438088dd11ee357a472c6d7033a083c6a146d78dae041c6bb819d1a320b5466e890b11c923de03188f891cb1b5c0ce8d1905aa337445f88e911ca36e4259941c91cb1b5c63186d1091a067468c85a50346524c3c0870111ca086c6a688dd00b223dc6dd83c91b81239636b819d1a321b4424681071aee068c47f82e711ca4ad247fc32f03451c260188059040a01ea36bc19d05a21b5c68f82d3198e041c68881a3120a1e0438088ff1a1623e40068708920b041c68894931216314247fc19d05a21b44384800d11fa237469148f9843639e2384c2d1033a0b4c66381072862344236bc2d105a6243c66346d1833a0e4c6998e4505a237121c9c8bf11d211749f688d8833b0e4c0838d930726068c368819d0aa2155436b835b044216b40ee879b001e004402582ab0b1e330c6fa83f107fe389a36bc249282a0e4c0d1822103ba092c0bf43938346223c2a985510dae48741c946d7820e35dc1698cd2872716b40d182210f36003447e804b28d6223c0ee88ff0dae0b4c6e28c631b72326c6dd83930206125c2d1805b073e1e043848dcb120e35a4a0a84051b791c262a885551d1e0ffc6de46d78b5a068c110879b0096223c0ee85510aaa338c64484171a023a3c1ff8cec8347041c36486d10346067436b8d731b661c246cc82d105a6345466c890105fa4d241ad9415049609244828da08e1323e4484870904be1b243848d15020e35cc6d982d523ce3362484c6c9282a3684126824f120b325c2028dac8e13091c364946b18be041c6b993f919b200bc2a88553243a369c08185ad04a6325c1c986db034e359c12a8dad04ee07246a582170b8624143cd41c98122072402c8708852f085c3cd41078d92041c15d82b9056e0a5a468c5d900d50a5e4688d06820f041c1608dd1020e0b0436482971b6523ee006879a852f0a5c08348dba4362212463cdf7024658da14bc2c1052e236c110825303ba095466188c7082e37d246dc11d052e2302465c933125e136449b4107852e1b2446d810719b2065446041cb841e4ad20cac6db034e0654a358221048e3134129890904ee333c64480f304ce082406f8950820f072c36488bf11d24fb446588fb1b4e34541c9810728d609544808c5f04a6091c6d68d4b192e359c02c802d01221c26384885491f71b2445f88e9119623449f6888f1a66123447d8c8d025a12cc68f85a300724f4c47e890d1a45243e45f93af11d123ee44788bf11d223e469e85510aaa04b42598d1f07fa484469348d19b66223c6a148cb917e23a49f68297057e232c0968487096637d42d3803f11f623443ed801911fa3834486d29328a523ee45f88e9096637d42a785510a7e1a8c20b8e5291f322fc474854f0aa250ba46dc6c91b32337446d888f1a311b260d183010dae23e40ef82fd0d9219948e448f991f223ec16682b5058e242448093f91a8d24262d686db034e332c66e82170b86091c3cd8277120b00340fc48fb91f216b436d81a71abe240410b85c31a0e1e6c162800d1ba2513c0fc48f9921223e448588fb120a3144105942b117e23a448493ed1a660c7c18e83010d92154c36b8665277524161658211190523ee48488bf11d223ec6a1890528564fb469988f906021b242a986d70cca130c32e890b18a2054452548fb921223e445f88e9120a0c0436486d7059650a433288fb090e12cc6fa85a7007e0e7c3c5871927ce320c485c043286123ee2a7855300d523e647c88fb1b2524264848d43059a331a484c2c90596341a482c3010dae1b2433283010dae068c0ef92e4920722fc47484870966)))) (q (q (ReplayFast.packedGroup 6 0x341e04192d098bf048c09289d496db168c2d3955b20dd2d661ae867918bd281e614900689bf137c5ac8a0709c62db2680cf8518f64e64a6c4cf78b860622678c623097533be08787da99db09b41134ce98daa1b1c3324ce38db206842674cdd8bea21ba66cc67906b9333e3668cce99a70fcc7b349fb861227ea667c5f51391332e527811f1571331e33f94ae998705740d4811106b932f608f9648995f137c5ac4cad8c46495a655c193034a03ca654d52723f2290a652cc9b0c5a059a650c6cd06960bfa628c69b18a1326e07880eb0351325e22c83c682c316440b04c939392125a647c38504ea09dc0328c76991b01940fd4c89a07640741608f7e930b067c4c24c838dee16e263fc26b05fd2b661868ad898ef153c0fd42ef85de125a403d1ef100d31ce25380ba98e302ec255927091d723ac5154c6d8bca19e42cc4c19983219442cc4c6988862f565e38bcb09b62892221c44309c2135c5ea45178a2e2f6a631d2cf06ba317e33e859898b3491c0a68e5498ab044c92b4c518d42125a626d2471cb53106b0a8ff2987f3bf478483fd1e0130b661684a709524462616d115095644e2252c4a51f8926c64da84e5136130a625084a3093a460a4e4c6530c9e1662465c9c9119530462248c10984b17bc24b4c118896535a5bfcc1916fd302e2f4859897f71a6434f849696fb05445be4bef8326069407d4bed83224bda5e9d1d91edd2ebe5d78f4c977b029c7714baf81c6037c7634b878b9251025bec14d1ce92dee9bb8eb69603077c664855505e61b7c2cc4acd864e537a556c3970a79292e0ef8cc903521d8c0c44a478dee1a9a51bc6f502f528d63c4948c9467086c93b44f18942052ca4684f10f16001c0824a1992223e224f8c5a90cc649da4edd10b05aa3ee2151c2a30b312396472915a9373191c27a49ad8a8a49e24d0d25110bd263e166904492fb15542cc4951821a00a24a3c9470246049448f4947925a047c4a2491d8dee1dcc352491b8326069407c4917847617d248ac8730a05244e143866a92230b241669064921f2f0c1868b868d131a2c34491a4921b24347e184ad1f89243625984b12261242e2d085a5201124269c593ca920f1a342654905a3fa0fc247fc28b05022d3247ed035040241f2474c207041a4042472c2d51fa123862aa82a891bf21cc28448d9a4264adc90e41038986040c30f93c311b905860b0802891a7125c352838106ed23260b0815d005123062d493a4917f159c2b2818f2719226e5fd889b1f0122e6437937a8cf70f8433d96d9087108fe11f816125d922de1a39212912301a403281a89007046431793e88fdb168c85347bd87da0fac2f785068f5b1fb41a0473b84da57ba033c06702a2052c7bf40679d120534736400b8016019a396c00b11711c9600588908ddb002cb4e46df80164b9a36dc00b26291b5e005932886a3002c1a8461180161842364c00b2a49134600584d08cb7002c48a462d801656ba311c00b2d31062600581888c43002cb3b45b980161cb22dbc00b290516d6005947e8aab002c31641138016044a2a9c00b25f5154600591f08a9f002c92f4545801648aa27ac00b1005134e00587ac892f002c36f41a9801606a224ac1b106c626e494144639dbe3b3c20a8e62888b002cb4c94b2888728ac2698a2687bb0f742218b0309b62c02221c4e12b510f764f789f109a627ca1c9c6470cc90e3e00591da8433162431382ff04324afa0e2c063043a4a520d3c371037d068e45b962e833b056493f419587ae17042ed41078b02176a082c7191109002e0d1800b029e04140d1819d00161b6c0d38247044216b412a825304ee1e6c00692951ab2354420b8c8e820b077c0d386db04f2068c00581c5029e068c005888f041206741af8195029604140d1800b111e06740838247044227bc4f284bb04ce50346b141c5838a002ca3581a30016223c08388bf11d2153c2a9855118b24874af641c58346002c0a7c22103b904160d1800b111e041c2a98551020a364c90e926a820b068c0ce835f0016223c0ca8107092e12ac464400b8726110c005814f11b204146a18d2318a2331c246814b07920f1469684bb146504160a7800b08860e4c2a785530aaa04140e2928b07920f141c7880b097601ac2ec8a3328a2052c47041c599d20b54706414f80164f4c0a788fd1a45053e221800b27a6234c00588bf11d204b4259848727a6068c08388fd1afe375c47c814f1aa5002e22183930346041c45f88e9092a002c6c388d918ee04b49e984b3090e379447c8d55029f081495a410599060b54626400b801623741c98443092a04140d18107117e23a40a7812d27a612cc6be88f91aa1053e00588dd0726110c24a81050986068c46083dd079e0e3c0e2841f075a015c02d814e838b068c2a88555038a0b546658ced181623e20e2c5510aaa07146058e2687bb37d416a8ce2871f1b5c678410589860ea40ce835f0d9222fc2a78553073a122c08284bb18220f5c21d81bf178d0416245803f26fa1e043d488dd0986068c083811d27a6071430f846501fe1f6c0828c59029f23e446f41058986122c01f937d0f021ea430f8465000e0eb408284610f0e1edc3ee878b0e3223742d3819d06be068c083838f029e0f7447c821b1882111432c8338888b0ec42dc85b7117e151422243dd876216e42db88bf0a8a) (q (ReplayFast.packedGroup 6 0x409e6f5837d06720c84586501d9ab20bfa809cd470555402e1c1864b0dbd134695884d09fe74374a6b8da92c893fbe465844d16c93f7e2c391cd257d36a621e961c992b325420b8da89f6b470c79b4f21a12621164228f209f3f422c84884031e413e164058f669ef7150c9b8853e9eeb338c60c4c938706324a7afc27f04be2b569b48bd2861b0c3456a4f198dee0e4a78ace591ebd2d4e9d8936894b33c6478a828b14b12aeead3944929be2aec21e8b529ed7495c4054ad98a82487425d431195b20c4251fd4a7064a28fa5eac3dd17a938fe51c94df06465122221d36923b10f76243844307ba0a2c71f9651149d38fe26b8e3e9e9f0a347a74bd5aa1a2f5414583dc9ecf346cb114f5f8e4e061c9e54f199e322a4a561c43713cb1b54367863110c1041e2c48106861b0a14561830d13c92b46579828515a1211e42385449eab1abc22d486d91763c14436827e9e9f0a2c4cc4aab84b617a41a0436594fe2aac1b28a8a9e97215c13c4f49a6ba217278cca5904fa29da78aca59050229ba601c58f18053c1600892649e0312fc25d853509093bfe2f496728b97536c2e587509b1b121c6c64def9bde3bfc82584031e253bfe1fd83ff1e3137be78a9047082a4162669d0331e1e0ffc817484d818a213200acef5002932e621d8cd28f5b17943d642198c5e0862444c51b1111227629c889c8b1b16343a5487da72e21f2080c57f020120162c7880490b33bd442c484f9dea213a639c04f18e527c66f78cb88cf7182c33d423f843627c2066c0cd047d15ae37c856a80ff19dc03f4ef5aaa21d2a770c4f7095a15fc1f7801f0b02120a76fc08b010a02343a580288a9f077c2a74abb8516563a1a8c38306a10eee1dd93468d2b1b8c34a46218bc61882433c1d310cd2abe846908b07f23c824eecabb155e13744ee4edb9fba0b548bc4c1fa6de307c5524b07863e2c1a70cc2cf2ae1366e6cd84091ee9366e89283f322590a8e0ae82a2940f12645034c299852366a6fdce191bf53a9673f921c940f127c5034ea180823a6e9d9808e922324449c94de19bc22c3265ec1ad197938de0ab93569c6b38d41b78e369d2b0b4415d90269ca7394c515831d15d9394e18c831713e5391e773820f20c1361e17d95690ec50ca61948e4698b331640e782f69abf334c8c88f6d07fe45d2669cd8719a5356612f8d47048931cea1385810f3512462488c7322fd35466a88e531abe08246ac4d519dba48141048d509cf33af410790349c333864203840d222d398e25c83a69ca7415c1fb820f04023a826a3c25f068e098a583cb0715ce0c9c4f743299a8e0c8c1948be29c8f2bb458e832713e5391681a92b5222138f689383f91e8938ee95a933c9c6f0dcc5484e35957a0db45f24e3397a20dcc5454e318c5e54149094d7f9afe150a435d56910d538b628584ad11bd04ae5148a1b145627fc0958a229c570dd4a984e2786422f3a711c31b063229123c2c7850bf538668969111082644aa6ebcc151bae103c79b4e178c46133250ac2472b6923ae475831906062852296cc1f157a14b45524e1186ea0912707d02d041e3ada706c3fd224537fe8849103081243f2151c34305460d6a6fdd137222a10248954df5822a06a26f7c207199137966a890a2997333241048c5a996732cc2098415197132ce7238417196537861068b609bbf020c4284ddd9d72105c75f4dd7982a44526e9cf4107f2448a188c31114612b6656c89f895032a041b6836717392a0654883611501307e2978533183d37460ae88509b9736841ab4dc58806118a6e1c6ad111614f26e0c6e30c6a197a5d1c8730c610a8e11d82a306b11d963b28ba29b7f195c24b4dbd8d1a13326ddcdb91cc60ff47344db9882e0ffc7704c71a4e231c494080ba908f211c25f4db3950e57426d2c1130db5334e6d2924319a50a4e13382929833306424b4dad91fa3a24104900a9b4f421482082051d8d23f6100820f041a3a6a053c0a707d523a647488fc920b24142cc4d1987ee3b3a689cd191d4a080474a48e591ca410266ec34b0cb531863668cdc989f332463082051a2d082e6648d130416080c6274d139992316c1028d128a9f33242a748af915e32726d2d17524863d626d0c29f065d36660cb80ab0ec5298e288852914c5364ea1384b89ae7149c6b94d8d8902202a6b4c3830ec600a40d4811505fd2e060148ee300fd2d865b08d691e250c4657983111701345668a8aec9b0f103c1fa84071ea9360e25f8d7f897613ec29f4d7d8a52148452f4d77962a14745324d738a662992268c4d12d42166218fc31d062e0c7c5174d1f827a347a6b4cb6129d1305660a912b08163d0255bc3810351143e2878ab69acf134c08984ba9ac71d8c19b4d5fa13a424a6acc7d71da9355634687630cad354e1de80289aa342341fe909a9a9b052c7c44d4b87da3dba6a3d6571455350eb34951c9a7f3d2c20291bc9a7b442479a841721f928664f5831b13ed211e42384ba8caf16fc32b4911943224441658ffc98b3272417d4c4d98b2313269bc19f23ba09e2699c3cd268e160a696c4bf00d534ae0a484ab09523b4a693c1491de2129c76b4d2393920bfa596c253044d27ee4fd8321165927ee4fd8a0a99ef33dc1134d1f88da132a68cc20f0412404a23cd48508f24be268ac9eb09b62ba2688d2450a7d342e33e86791141) (ReplayFast.packedGroup 6 0x140628084b88a1f117c291850e940f28845db84db17650e561ca8e328047008c50b82bd05aa42ba1b5ca0718510d965c1836517a20dac5cb4d5f85a2590a65cc42f1506290c553811f18c525f6909887a9013202441dc83b12f92eb6226964497070d941b88363175926be4d7892d09ba26d24becb83230210447ac43dd9972357c1ee897c9be337c4610442f887e10ba78dc48d09463e2a750c237139109ee40b827a9d371b7c1a04e299e5a0afc7ae4e1da30a0afc8704dfd9eee53d478d4c2f89ae30ba3b8c771154937d621f8bf0978f2f1c6fa84d509ba28926faca2f09ae2f3a5e3cbd9144e138c5e34ddf97ae2f9c26e8a2c9b47128c8cf4d81a2f2348615f90da9a2b460c15f90de98e3417c249906498c73bec1fc8fce94e3181c3028a7098832a0c5408449295530fe1748349035122ee45d82d115770adc87148bba09e0aec810489b893e12348a1487b907a226a07cd49f01f121b626e8c208e5b44fc8a083f91e8d189630995fe87bb10547b14317944e13645174089897e0c5c25d4083811202b41ea83d3079a22ec39683850db2064c36581a50dba068466481c70ada10dc267886d18e2020c35b827d2b4e0f7455d887b09b636046fe86251c5121b63968089015a0f4c02092251a1d1cb635b8089008231044368089079a0f4c3968c711bbe044c6b3863307aa59e45ea4a0f8892477a436cc6301121cb41ea8107137622ec1e68041187e283c2b685670d8a1b0c36386f926f610dc4368c552402020c6678540941f30fc044872d11760f340208a0f1bbe044c483806a941f30fc50748bb816a22ea667c4350a1531c67508088987f30fc631c089008231060768e9a987f022402083d30e5a359c6ef8e9a8e5b0664074872c980305746314b2790e6141a57bd11329b52b4e1c18491269912a636a8cce84fb58ec5698a0904fa28b2248c1111be902261ea8088817731c405d84a909212b4e14595c4956f1d74148472b8e5627ca4f3c9e7060627aa50bd01720351cae39589d28317470c0c58fb507f63cea507c37d1bd6138c1c5472b93d21cac4fc4919863a2b4a474cc3f109b310420284171fb51fae12f85e304c51f7661283e88c7b52242c78c008bdf12ec25f8bf509ee50622b5d34700d50fbe23c806a87cb04540888ab7054d0c5e27d8484862330941f7430d897e14ec6018f00860b0c7418b8305141d02261e98088843317ac2f78545137503e68248af71e2d009e0138ff6811348a41e68219061a0224180856b23f63d7cab983e504be098c66f8bd315aa387407c96c5038a569c9e58b270356180c4748375142e0c442fc94aa8ad7022447b830d0bce0c0435b85a91e320d02044c0892cca02241e6830d06720cbc3318661070630942b5957304be02a456a8d148ad73f7c044c30d0bce16a435b82190ad6191c1a09389061a24642f3887506821a0c35b8659079a08641978383268e2284044861d07ba1f748248f1720ca168c01c863d0fd6522a3eec2190fba45e415f82d521b650c47ee47dd8dee1a0c32c85a7256a348410087870fba18f47b890a5082a21348d1491991763fcc771456b8b520ce493c95632222368c2df8c150dae0d0210cc3d304320c34a3583cd204e15ac823957304be2f4c56a89191f09411e2b5946b1fbd15ae186821928d6409c1e685e70b520d0447b856b208e33a4b6250478dee1d2c1c9456b9c7e3b8c747856b1175409e1e68dd72cca23042d486a304b647647f996c5203b33a4ab14f85ad8a569c5938de18892285a473d2e313e90f962f9825e84330f4c19783391bc255cc41f864b061a4074813801f01520f94473929928d6174c45081c504be096c300821905fe38ac7c250279bc24074065832f067255cc41f80890106192c1868029079a4da421b81c50bd62864450501d865e0ce46f08875061a407400f88e7079a2aec9a3877f17aa33ee67d84bea03b4764ad992ad1575378691488bb061a37847f9c3cd1fe53f7e1e68f5e984b17ac6124de1a3b23b8c12f4d15838a407263bc02914330a8417f497d9eae100c8b541818302112c2248962909b1a5c351884d04b5184615d82d120490bb630882ed0aa123de18f8a1906320c84578430d861a0f4c7b7430d861a23dc95186f910ea2a6a48dcc83065d00de1338036909b018cb3888138b7231da2f1c23306ed0c361e98f6f102616a447b83cd2c1a409c04180890b9a178c81385cd11ee55cc1e6847b10261adca35891b196e21341898de1161a0c3468a484d8cc225f4197481391ee16a42e180891fbe1adc2cc80632ae6409c1e6847b17aa411cb388ce9109a23e440950478b52170c7ef86b7123626e4300497d8b520c4c17f86630c4225f22f1c6c70d9e178cb1986151dea52b442b8235049e2e0401486a90a7a3c14b004bfb89ea2fec1a1502787a623dc1e69027020e2694ab98f6f24f2217cb509043996e2812813d2770b523dba782c10d299923de1e983cd1e0a23dc94e827f1ede409c2d496790b9a063c0c8847b002a163c1a08b510ac20e2c23f880a91ef23dc7b75029886610c49b48191033e0292699cd11097523de91483cd204e23dc7f98f0511ce34ca7f9d36904fd34ce2e9874b04fe0df408088a10c8e0d0437b8665065e4d1c7f98d8d100a0e2a47bd2291a660df40e2879724ea3fcc47b8b0d1c7e24427f9cff32a41))) (q (ReplayFast.packedGroup 6 0x28444e819f0e4e10e2052d3d30e96174443f95470bfa088412d85a913920e0c10d84af0dae345c17480a1014a18941eb521b8442096c3a585fd0b5227241c1821b0dae21ec17480a1014a357c9a089a69ff317f42d485d10bb2086c946806a9c272a0ca558a808143096c22d83c926824f2c70980a5014210e2773cff91dce251a867c81704e530466088fd122b60b04867520fa3b2096a905c47d10153db690984bc9dcf3db406f8ee69137003c3cd476191361d82903d6112c321354b1b5205948624b41478a24a3f730f45f5828f13a11f363e69148a3f312fc25a91f1821e48fa8f5cdf70666584432a898293032604134503f87e640fa8edc487025a37a28e9c1c12ca54746aa9856c8d5f4a6439386aea38f00cc01e8e6ca2e745cc2018f5c81a7034c0fe51c380921f6ca18810b06a946f63ed8aa3ac6204240858c9a8ee34a64a56845a8a2b2a8c28a877094b70d8452d514fa29e3f2a61dcb9706ce2a2a46ac8d515052dbe5b78c3aa35f10cc21880d32c2546ae06f8f1c8b97172c8d54941abc636cc4cf828d12813ec6337866d170214f2608cc111f620b4c87a4c1185720aec7fe49a79822269a8d5c84f0b121d428cfc3950eca455405d5089865e172c17f4d1790fe1dcc3184c4fa34e2a02543cc9d00d52956b0884d989b25862518d423150d252649c8a31051e295226fd4dd29c20a1426f4517a3de12ea287c275109e09cc36a86cf102e04349bc445f88be143c28b8949051e2ae25cac81704ed2d5ea778a94950f213c139819f1433286440b4a7187021d92303c6050c0e2e54538837116ad1dae6278d168ecb1dac54387649b4f369c8be49c38a56147c61a8bdb051e270a5d6d19f235645f24d3cbad134e10fca6b4a0f941e578a4e5c9cb089a30ea4c9c993092d22660678898a08b0b9c318463f8c7e40f48c890448c7f18fc8c89083040a3b0a31fc63f211146ae8d59049082a3c5a8d5d2b505a245e28d3c4491505467e8ba92b520c135de5318d76830b1b140c25199a51e3a3a8cbcc190999417695a919120b93d4e87683ff1e651f363e68f52a323522c2d193668c231844a6a4cb99dc632e46af495b95ce256c1478b048e5b2d8439692b5230f0b3c1688fe49327153c30a462b8d2e18ac974498997922d045cb9541177525164c9894506c6262268bc093256a345a396cb61256a1cb28c1c49f1b99122e24f848b1c81417682e8f1ca2c316d493c4499a28a12641725145a2c245128c0c3430bfe1dcc354517fa07a433415f9148a2fb450495a9040a2f726dc31a89b5979e308414789b4a2db2a9c545828f128945963b182fe936f2f44611828f136d2aee1ab83550d864f2225bc01927e5122624484b68933126424d8abb209d1dc65518770a2c3126424d9148a2ab39fcac49154896f12dc8c1848b234d45168b0849f228945561ab83550c565412542ca851fa9145628a852f1565145e28b8be49d2b2f2cab68c1a85cb3a541724117822e58928a9d58928f2484a8a7cefb07fe3f3a550caa1155141761ff905c8c4318841a04a0786e60d9c503514b897647bc43d46118c22539274ace9520da0adc87c4c198d9a1b5436c8c1887cb0f941544d5f91ca357c83282d31f110d4e0548353048926364c683631299450e5a5832113fd2e36439850a86130c2418d830317190c265bc8309179d44fe888849322513eae67291b09ba7374c16682b51f55374e7ec82b321a9154e2a990851ba544f601e80331ce944c63b986a6975f2ebc07180e51cb9374e2a98dd2948b291418d8a24a24b44bc7a2840b2231448e8ec82609e2b4f2c1304c2d9d4e099c755494f81523c52134c94f04d2250a252cc2d1f7612947e451159bba396a6ccc19f1b31294688a8a5114554456190831917c543468689115082a105c89b51159e86104c7a05113a4a639fc05350dd85760b4c7d44a5186362942706d11321ba104c7065113a22e44dc1fd912496ff4f345bf510f835e24ca263c6a3097d131625d84c70989437e4ab81bf12c1437688a8401221d18b631680b8a1a3445c88a84191e6d42ae4408304a14f0c4c1824e17a4da16644378e16a13b3b0416a8e72a1370e9c00886daa043188c23e4e99a0420ad48274e879d320b2c15a8e869d333ad41588e98a123430c81782bf2231422e66c824d06b1421611d8598a0e708341098e92a0b3012c9124cad998e14fa3c2c59f0f0a0e7a48cc7db20250c161828918872f14f46568396a0af106479e4d9b9b36445cad29110a0ab1014890504b9d7a052c7e05047a6e60b2c0bf50278d46159280dc4bb1e0254b42224aa189ba2a82614cc2921893a168c584c3233936b624b85b50c2923f66d688fd1d091aae92086aaa02f3d647dd84a322313fce2d592769fbf0c2c7dac9c905f9374e9798598898b12ec25f84c5262d15de6e9912a84f7170c2bb4241848209ea7c5c9c905f13e16abb92549ec700cc03b4f5f806600f47394f59893e12847e4433da68e0cf27a3d4db07ad134e26991b09e7716b493b481f80b6207a719c3c526d1375e168910293cf44ec81c82d5057e3f1c8e590c8923324644f34c29a25e0afc81a4c1588aa1c125dbc89125290cf68e7905508f507de19e81f529b607dc0a096a093b7276c8164bb389220aaa5d4cdd7182a44425c1c6d526b528864308430942f2a945e583631751) (q (ReplayFast.packedGroup 6 0xa3c6f8472d804259542ec822104360084199874b0df226b4813874b135a2d4409686f90bfa16a42e889c910fe07fc12d8bad14aa1cd4396486590ca35a239ac3bb0ada363439a472d825a1cb24d6c6f90bfa16a42e887731926272422983c9134226b412786a304e606442b449ad8df2096c354963f046a09bc2af812d10ca01546b4498d851e2a9c1b18baa925f24bc49484e3133924be4c684e3123e0d8c4934621954227621cbc4e3185d0cc626a892e80430084198825904ae188401089ad068247342ec86fd06660e0c1cb86de97031764805832e8c4318843b5c09314e2460c3b54aab855221ea4d6c331004226b433186610bb20cbc1c18e9a935b0ccc1c186fd04b2095c74d963105d621ea471c51d186d22e610482011d2522769e590288f9b0884555433186620084320c32f07061882301cd0b06b116561c286208aa745141c543318042154c65583310cc6198474d433180421bf42a98cab1d362bfc96094990662093c2d4833306ee0bac5ac45538bb21d2c198821b00420d0408086fd06ee0e0474d8333072f195450243318442008455540a1899a01aa010c3970aa609641a180210142225c12c8343016e02d492e92791ac617042df960307ae03c40758d6906610e5e34e86970aa609641a180a104a200841cb838106ae16d46d0887e872f09641a180b7016a09442fe85a90b2a0e5c36a85bd0c2a217c22a8479065e55d41eb83b910c642221cbc69d0d2e09641a185fd0b52324c92a839717de16d44d6439784b20d0c34b869d0b5217f464980b7016a095c056845507924f6445c83310cc215144508d0f038e0e5c25786308b2b1a7434b8259068602dc05a82510bfa16a41c280c9255a4a64a5685b5002a1b548ee8dd901e2165444e8d671949165612c83431f6207c41974553804202842fe85a9195603dca5e94990b2a19041ba86752702496411985530d8a198c34e92790b8211548ec84cf2552487425a84891ecd154e2da949b0aa5165605080f7293252f465580210bfa16a422a83c911c6198c33085cd17f611ec36786151dea228419785952302095412794ad05ce18c4301800f003e04a43e646038c3a1a0c2c592a90c0635dc231c77108c637141fd8e5e8c07196430187cd897e2f52301c12d021e04a4243802b0c0618fc3b8c20f1bdd18fe77891911da5180e6f7905d1a291656050802111c617f407b84550b9a32ac33085a917f6185477a88a10c3a52f419794cf0c060f2432c843b01b21a0c2fb850d0d46384c8ed87cd2c061dc42ca82ff049608d41508029005618fc62047cda3b60cbc17385c704b6223c912800f0056162c8a787cd23220b0486648e3a97a16a492e92792ac649b4821402180420dd4320821b1b4d0fbeafa84be8043238c2e8802104b20d0c43f821b014217642d48b812aea0fbc25a81850c5e502a1f7c259068621fc05b80b50bfa06141f74b8191c617440108259068616a405080b7016a17642fe80f101d60f2445c806b097e4604365838e9313024c95a857a872f14f403f8b812c06065c0d0839691c71a742e8802104b20d0c2d487730436028412894ad0bb217f40ba8ff8804317442ec8221043607fc05085fd060232ac07b94bd293210ec22a83c91e220d7c12786a30d321a7ca56861513120084771850911c6121c16b81d31bde4ad47cf8267217a0afc85648e3804a1b6c265848911c526262fe861510fe188c28384b50912145474a81bf13113c4605080f7079252f42ec821b1e2246640c284cf140946663368cb69e23086c11085d1068616a43b980a101ee11542ec81ff0bfa17dc34e8f1113423fe664983329e23143412d8a55068652f4a4c80d9196e533c36a860306660bfcaaa8b8d0a7a121c620cc411e221f3495a85a5210620447614da78bfa16a42ec8da68daf268436b4f6da52a00349124551a3ba15445db4dd987ae11e43a840a19bb2028433a83750e9617f47b688a11ff2092c6e54ff9814237647b6874b0bfa228490d83750b52096c7fc823307ae536c8cc521b8cea0dd41288dca9ff3028433a83811eda151422d86130e9617f445083750b5237647fc9199975a0cba7fcd255252a0b9c9e9887a9edb0ce46ecc5d91bb1369e2e88da69bb3086c050874b0b5217442fe83751b4f21fc1998bad93920a7ca899258814302842fe85a9067217345d6825104b237641eb93b319ca1f6c6d34dd99eda116a5d6c5fd01420ce42e685a91bb20f5c5d6888f04960954912800d0022369e13f92990b96269c60888f9251a0a925d6c0a1067237641eb874b0bfa228429885a90bee2eb412786a304fe4a642e583dd233211d47474bad87ae0f7c12d850d175a320c30194cf04fe184c1368c41134e476c6d34bada39e09fc9a089a717593db694c827e9bb3116c3a580a1067214c46ec8c830c2609fa6ecc0a1065d2eb66af93490c2129566ec93ca8143088410d874b0bfa16a42ec85d10ee6028412c824f0d3e4e846498a5504361d2c2e8887f2a8e2eb42ec83d70ea205d25d6c5d90ee205d252ac12d00aa28c40ba462594aa25d2052d52128be4d3c28a40a18e96174443f8221014258c4052880510f502967fc93a081434e840e182211ff2028490d8f6d10f502869d0874b0ba221fc7fc9547090e070c2ec8221043607fc052866d01422eb44d393411409028612d845b0792) (ReplayFast.packedGroup 6 0x140a023c04700421b241e788d90d460dd412782550aa2029425c92132a4102962d783a7001e3b8c94c827f065a0292023c0210d920f3c02389a70f2e140e2ec827e808f008436485fd079e16bc46c86990d46096412a8551008e12e42e695552a41011e2d783a7008e3b9c28a92a90a0638c4a904b81879e178246cc0210b5e372c30085e90bca58cc3b78b810d9215443a58d17264e095c02684b910f647bc46c9213023216e49a383bd1b4d372e5c086c90bfa1bdc8c085890e96228268bc14f04b5318e13692949703008436485af1a2e180463186fb1701345e60680210d9215443a585af0bfa191c631853b0a6e49a4993825b0e4e59e41e285d9031e06441c5837d099e10cc6af84d710d1318e01086c9181a15441e285d903ba09fc9b489a71abd30361e7802097f30a3cac140d18c024b04601810101a20052518c29f109d28663cb94db235d1b263648338935721a426e89a3934611342208c0c9347273421f89aa90d321a4226844117f121a64de843f13451b2601086c90b5e180410d874b02020f1443446c98ba21d2c43f85fd00420f3c1e2821b07a616bc36483a316a2552419989c90c4a070c51882350ec6286443246c980420f3c110821b07a615442d79327074e003c1998e010bfa0eec2e8874b10fe3964364829f00d61be42b286a3135a2f1c6af892f175e251c631492f95060a3c49746c98bfa1d2c4e4838305fe345c0cb818f033e1b24a87806a9b8b123c251915c97bf14742998bde9b4f46fc01448bf9b0212b445f4d818992132c36294fe82c305843d74d698a362a3a4cfc6f90ee658fa4a6c99f250a2c8a396c72d09c6275c48f828f13bd25268fd84e312911cb64a68a95051e2afa2a8c0210e5a0144a0d8d69079e198c33085e103860cbc09494310706042408582ff0f5a15426b4c72d0671345696783768e5b008402885af074e17642e8888f0e9635a4127872d068250c468a472d8d3e21fc3968129286258026b4cd69068217a4b18825a9ad301442d788ab28361d2ca188d0a9ac707a442e4d1582520ddc08586fe9a17061468b4cb9821e241a5f6c56517da159a620c66d2c6500860108c37844a020a617c74b18064e9451089a6982300445ead3e90b124fca5e2c84f04e6066466c4bad969a18245e249cb9396112422589ce955f226421b49a19f960b548a44983823e548ca31495b897e114c2ae855f0a6a406a49fc94f04b521a619996111bee4d1c4c1484b9b02412241ec381054910d621a8b8c8f9b022c76f8771846a433a1a7c37707020d3a39acdf72c32135cb1b442d913210b4219472d8bfa17fc34c8ff88e0b1d2c672842c811b02340414595a3861d922c6d6110c6a0bb21a7c1a9069e125a215c4b507de1212176c97f127d08fe2158e031096324a01bc84f259e433a010c021006e08fc12c9654847f00dc010834303820bb42d492a52cd6116496093a52c6608fc54d80870e0a03ec68383d710b60f047d68332806f00dc2ec827f0bb20bb42ca430d8e6a58da01bc02105da2a6c10d874b0682040401b8ce50b524e9412c822103fe58c439a830d130245f42c6872c861b1cd41e49637061a4d1c8a54735930237a2396d03d22923b0c84185a527e9163695a903e88c73b5c15f8eae87bb15bca62870e806f118c1768a9b04361d2c2d4834118064e94080803707ba12fc1b5963687bb0ddc95b858d07920f722c6c12d07de12d4b078484806f00841768a9b04361d2c1a081010b524e94231824f044207fc2c6855d0e6a38042438b61256a2abc76d80370e5a3d7201bc3f9006e01647674735825a12bc39a403787f200dc85b47358666478c703458d85da118c54d821b0e960d04080858c8e5b0b5477e458d86820ddc1c091eb0dbd118e17687cd15350bb601086f9254a0bb49d98ce504b2094412b80210e5a163437c85fd0b522eb429883df2c7e14dc13f838b0b9a118c1c290cf04e601240c8819f101615b423f83c909a1118e9f991db236220f2176c72d04fe0084396858d0bfa118c12582550e6a14c41ef85371142223ca8b86f90b520e1494c877f05da09cc0c8819f1b9615b41e484d1071637a41be877110d2256c84a82091dad256e84784a3041239da434c49f09423fd41ff8f0a8ee3528c26b940512b90bb637c83df0a6e223ca8b838b253219844478de910164554ac48a83244a003c008816705da157c6088c2f089a10fc14589908e6b58d492e863f84ea09fa231c0210e5a163437c85fd0d062eb432c88a10a62187439a824f0d460cbc2b496870b7206340c889a104e60b9c434895b090e545c1f7957902523a3c015877108c618fa4adc12d06d60e2a434c6f90d4615a40c6861d0d0621a4243951707de55e40948e8f005637bc82e8d1512b60afc8b9495b9e5a100c86c4869825a0dac4ad47358e5a09fc5d6866100421be4396858d0a6258fc12d8bd5092e17f42d48613046a08cc1368869025a0cbc39a8cb8985f2564a518baf12c521a65d6866100421be4396858d0a6258fc12d8bd5092e09b4137823507be0f242af812d00aa21ec19782e900de21a25eac38504fd2eb639683389543064c2b4472d80421be4952872d04b216a42e883430ee6008437c86a90bfa3394b1f91b10a6e176410d8bad066510be2178aa113652eb61dd847f101626b2550c44117e526b65e389af240a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121c25f8c0325822634229855d0a6a0ddc747802513b6077c664834b0a2e188417986df1325276e8f291c90dfd009625f8535097613141278f01243a16a4012498d88b64a64b10480d995a0dda37fccd3256a18fe88c82bf218504c62a3854b0a9a2fda068c4c5049e1d2c02385a901a217f434f83930b522632068c083098a04c454d824f01a259e40c886fb0c7e09cc13f463f8b520d04b19900b04f504c626285a92c66093c31f8a9b0b520d042f284c5008e03446b981810b9a0d7c12c93a51b960c143258c03049e0954182838303020ddc0e185910dfe534c17881a9101a276c2a1812d0261276e1d189db05962d8237fd5a10dfd372e35591211e7a100c86f4d7381a216a402384c504aa23f469993a51432269a699d0731cf103462d4874b153634cc37d834120160342699c5a9274a372a647c3fb1f7d2e8e0ee8020957b4c9c934825a9567022c11349b787aa089a471cd73136e29aa28dc8e326ea2af428d8ab2971f480490749c19a66150a4dbc529163d172e4db89c08aa714fc6888ba2898b03543a584c50bfa17fc37b8047072513162e685d90b52300c1a09633181617940238c8f0bb2384c0ee85d91c264ef42ec8e131ba616a42e68c0318160d042a983d71c5a12fc023874b0f360044068864b098a14fc2e58e7f171d38b62ec80609c2717646e985a90b9a300c60596331c260f1461780470619384e12d802106ae01246728b9504fd374e1a085e50b5217346018c0b2c6617641e780211ba6323e9c386fb0c96323c13f4dd38b524e942ec8dcb9c2609fa2a9c5531b9617642a98021264e077477f825a8aa71d2c2a985fd0bfe3c622a9ce551c5a17642a981dd06ad154e1ab824b1ba6154a72ac74b0a864e1c2ec864b0b520346068827e9c5b17647164e3191ea0f5a716c5a918064b0460580611f56096a70cc5fd1371384e1e48f549be32ad455c4da7853a369a6e9c12d233d2dde1ab94272371243e5bb890e8337066c6e947b3891e1eca6f7d36506ad1c169d9870491c714a44714dd98cf2422a6ebd1d92225337677a8f4a98031b0c66e4025804a3002315c5e50c550d4e2f9835282033bd4080495183a62542605c1d1181532960788ca488f3160423c4c618daa3182695c8731c59349e6958d269497073c5254b0183a62c026e9c18d071d072601681c899bb1b3c66e4d998b522aaa6c9c3c900dd35a61ab943123712dde1938b769a2f0ee4557416d82d605bc0b68ef882d73ee4883816b1e6927ee4fd8b93050e2492620c14d02a239f260cc817181f215c13b4bdf9c8a44fc8974bafa6ba07c436a886a93b73dc48ca83ff22f1263e143898686af276c1ab8baf131e3e025d7c2c7058a3e424edc9db1c3240ec1698f7e96af23dc31091c8861b2d5c9a882c70596410206ac0d5061a16c4125898d84fe180693b8107109d0c3606a8a9b01aa09fc2ff830d008e263406a88f701062aec0c08601046623dc6f5837d13b613945404abba4ee23f24c6c0d504fe26342d792a11882011c55d4b57a6a2375c81a4abb80a246e408688171e924b2c9b2498d81aa09fc55d80d5061a011c6f59631253a0df412d84e504662a04707898c9577035447b4aab8ba2166206ac74b061a011c06a86212c412636816910b21fa18dc95a494598da0d6a310cc0f265e4ce436686d50bd2175c64940d5861a011c06a824b2c42472494c845b134e0abc9fc95b081ab0c34b10830d0386011c1c291b90c4224bc94c80d50466270a497c45b134e2442310d6311ed24d92300d29908b64e4a1abc2c905860b2c7ec430d8c422a6c1ab80470c42300c960874b125e076c12b824b03b21804b1993a50bca25146cc830c92b7374caf0430da65e0e0c11182172a020bf4362898d079e256c186498d8ada06349798765175e58ac4c6494583b647244a291d70eca5782497c621068217a44978047265e27444c6c58d1302442a497c3570c42300c1a085e9125d251615482a3054d24be12d8ce515550d5e3108a9b06ae58c402386210e96175c1a093a50bd224bc9d29631008e300c8e591c915761d94880910708063cd21abc621068217a4460874b2c62011c1ab892f84b607649fc8217118f366417b4357868217a42f288c12836300c8e591c906ae1d9488090fd07fe3cd2310c0470bfe1be43a58d17118e18844cf963f0a76162433a880f2372484c6c94621808e188412581dd125e0e2a463cd17008e17fc2fe86f90e96263412581d917be1d2c0969269118e24bc90289ad18322d5c4a29155019a36f25abcfb9023e45b2497c12d101637a48aa892e931b17fc37c874b17be188602391b90bfe17f43a5812d13b6231c8a9892f0466494c12d8197264e465c5c88620925f25144978d6916ad25164a2898d187535a60968637125e51847e44d17808e17fc2fe874b239223dc4e489d1181f4cbc0f382350496089c17e808b0ec518865e3836d0c412f7e2e8899e83df07bc17e49d19fda5842463d6112c6e231caaf49c389220a92471c53311c50e9673283a51dc926de49c84dd13a123662268441181d1b265ef8d69152d154678d9069091e3e42281c0e501c6117e72b8e5505aa39aa098c377256e517c22f916d138626da023c0210d92236402385af0c021794b19837707021512052c13106ed011e46c86c900421a8c5c088d90d92093c02389a72532) (ReplayFast.packedGroup 6 0x3c41e48864890b011c0ad84852aea088412e80b704360ccc2b5894f23b229543aa88668ad70cccaba856b044209741a1821b07ae1b8469689c10b222812370c3bd1f5a2142242c221008e0f240ad856b016e02d42eb83430436395419984bf0ec657ac24284de8ad7088405b85d70686086c1e783c5074e55d4b0188511a3e55d405b83430ad60cca0adc04702b511c61a186f92261056e22c93212636115c0e085d10bae02b410d822106020ccc50f802104a20f1499388bf128a4a942b393190a6a1b84286876511ca11c4500815a943f02dc22c93210382341c50f825d27a217c46e5845723b20d0c22c81c11a0e2144aba9321015a4a942b38fad1abe1b84362850d05fe11c408c8a010a16056e0ad8dde943f09741a1862110ce37642cc4a01887e288c1428a0088e32a1c26e84711bbe2afc61e8a1f177111c621f8470950f2a1c21f8ddf156230c45d88a1f836e287a543ca99174a2ff40d68a1e93bf49640c3853e8b2332dc11986d50d9e576417f8cf30555011e110804701ee0f3c02a821b297a0f24b0184590bae1764709802106664d1c2b5ca05090b032465b8cdd2a121b5463b40a1a7fa099c55b874c808f36fc2ec8ca104360934a56822103fe0ccc02383750ad655d42428a8705d60282242d575097638ac25f8c9d05fe14e43278d15090915ae1e4934700d609645b680d9090e38ac68040478bb236fc650821b049a02d405b83770dfa011c2b593212aea164400d89df00d515ae19983c90ad5011e199821b295a12fc29f8175008d36fe0e084591a0e55d499085d904364c642c84ca184360934a5683cf0bb20f14650931906664d1c5024ca184360f3caba83c52c0617649908591849a0ccc1bb8ca106ba16440e9885097cb11dc2a044f9897e12ec678853f09f211a46df44578382032c22b80fa9343268481e4abd97ca1ab41288abd08e621fa68aca0508da137a5f2c4ad156a4c9c2bf967a93bf0ef44ef48f1a56e17162e288f0956b12b41d34a4d849a345250ec6cf049a4ab239acdf1156a1cd24efc68d2c05056e4ef8a4d143a056cadf4b6f96de2f9272ac0b506661d8c6bf8c9a9c7b05a47ad4e3b8806052c47441e584ce01740f240a1a4260282716d58b15bd384e01095ca8b1b05fc47484ab0b1922e645c8ea297e72fcc21e8c1a9ba719d46e5c6f90d4d36ee9b9820f080535ce2e6953d0a8934be6978f209a7f016456f4d2fa6e620442014d19ac0a4122201cdbb0805068e0d1936299a719d45234cad98f6548420488bd917a43ec83782bd20112db65b6922097f7073c0368028928b0d0c4a246158c2a2fea617c3430ee60f7a38fc71f024d2fdead3817314b12ea6b048ab896c33f8c169918496af3bac74982bf1d612b7e7b1803327c52886abf880c93b73a4474b49cba08e4702053c4ff014d268e3b289a2936b008412f49ad8a62291a3cfc6c50f3d268e69f949c90834e2c42049938b4a57ea4c6ca590a52569a4a4ceb31d2e0afc77949158432480226cd2c10ede1362470c49515bd23668cd905b057e43aa45dcd4727ca356241ec8512979201e1b18a9c8e6b147461a472d90a203ca37fc9630bf2259a36fc1ad221d188611d825c8b9707147a3458d85821cf22bbcd191da915768068e8d04023a7a28bd0bb01223d6a26cc9150a3510e620983fd1fe1100e76a8ecf080a397a187c01f08da36f211fd347100d08c60f39340831b22ec8bf40d39ee20b5478140d1907a2382023ccc705d647ca012c0d10bb2131401280470d321a7c2ff83750d4617f4068824f04aa1d2c06983cf0aca063494c8621134e2d5c8979035057e43149a48910831b0f142b2874b2c2225d40ba8f7509b1034e2628259004a1a8c02380d30aba2ea2069c4c5004a011c34c869f0bfe1a8c2fe80d104b2093c12a874b136e153c43f80d32532188422d8569239206340c7819104ee1b54a78818b0efe3b8cabc8d4906d626b2069c9b70a9e034c11881df1992188c25a84892c6d034e3a589b7047e077c66480d308a649447ba8623096a1cd2069c9b70e96116c0ba854f1926034c21c402581a2176401241bb8376275a06bc30f1445009626280470b1a0f143b785af004a0964127874b01ae100c61789a30aba38f428b8635117e23642e54403808e16343b780250aba131412c82551e7a44842018577283624422c6c047004a131412c824f0dbe1bfc2ae8ba9161a44942c68517253214d43bf46ff9396269c9b092990c6a44944fd91ad0c491b7e6018047004a03440ff84c504b209542ae939317be2ea46978b0c8ac712bc09645178b1a145c94c842e8abb1d2c5ab89d08a2f18e431b91fa81af300c9d28a20804b0094096851708a6300c26280d104aa009402389b703be33243a5942527a61574a6991cb0c420bcc17880d71d36158c0d4455d8a2e114c01294251dc64f4c26280472582121c0688255136e0f3c0ff82590e9615745ab86fe8abb07f48f28e068a2f1bf4262824f08b64a6496080d104aa009402389b703be33249e9851703fa0bcc74d4517a7a607f48f28624804b03440ff84c504aa30341e780250aba145c1b5455d936a48148bd83211c7640ea28bc4c501a2093c3a583770a82331c28b872d1016252409291ef0c7218844e88fc88a2f26d4902917b29d645b2012c4c504aa034460683cf136e07fc12c824f0e96)) (q (ReplayFast.packedGroup 6 0xf3c0568257131118566f88d430d3a14e434b808d00420f3c2ff85fd01ee2fbc3e3825122c216d4a5686610c2937c60468df10042011c1e78bee9be317fc2fe8d430d460d0c34e853b011a0e4c1138d9904965524a568a049a87350c6f8808d044e0f24ae44df19a861a8c1a18d8f8b52170480e92791ab638626a9c14b1a7d350e1e280209a5b38f47f149ed9a8627b25d1c8c924a527b689690551e79271e08f953e927f1b1417580d08ff742a4102906e8fdf3d3c4e347eda61e1fea3a0c6f71b851c462e188fc8d2312ac3f644a78f12524a24ec20f2bf5119e06c885100ae57ea1f1c43f13d9041623380d907c6438c08283c521d1119e082849d21d10f8e233902b07c641e425396071d6904161f19079094e3ad402c84672056081401881050d2243d43f790e30b5624fc03c870f0e221c043a0942d11ba43b487b84b125224a7c87d966d1e6524fe2538eb50d22039487a47ef894e3ad434890f507c641e402c8467205608142d3875a893b04141e2849d21c5129e6968105011a127634890f507e6102c87685191e6504167db893f020a3ad41e984a121c5041649f84871f6e041487684a721c616ac1d3800f0022127424790f90c7a43da253cfb70d2243d43f784a721f2102420584f721f64ed479941058d2243d408283f321c504161f1907900b2119c81582051f6e1a4487a83c521d250b40828794927f0f8c83c84672056080449f92b521c524fe1e2846720563edc01d869121ea0f8c83c90e90b76017410092b521c624fc2d090fb07a63ad4072807910f61c3c3a493fd049e42ba49fc46720561a4487a90e907c641e410092b521c601743ad83d31d691d6e07295fa8d231a441ea8eb48d230f8c83c869121f601645d1469187c641e4348875b04ce0944857475b87c641e4233902b079e438c41b873f0e92080473d8d528d231a4479983e308ce3d4c20a90f90bce0d04351893e8d230f3c87143e388ce40ac1f18f330eb63ad41078d8f21c637c43a2966d0d2243ea6f8c3e31e661d6c75a80df08ce40ac10787171be2363c1e290e29b1f0f8c799875b1d6a037c233902b041e35143a28717081643d44558d53879243a2455c05b23e90f8e45583e31aa6363c8744ba388ce40ac10780311745363e02d84672056083c018825921f62e8e2d081d72bf61d14072878921ea0f3c87192b51746121c0968fb69aa70f8c1e483c521ea438c204825921f50f8e23383e310f52e8e233902b0b4e52321f1c3e311573ad43adc21d01050f8e3ad90fb1156438c233902b041e0f8c95a48ab88ce40ac1078031079e22ac87a83c521ee039487483dd8986016cafd83dd00f11d6e6c790e3079e16ac95090f5081a43e2348c3cf0d1703dc012446788ce09541298d5288cf43545d190cb08ce3ccc0258257049243ec85783870b5a416410b907904ce1a44162875b1f6e438c95090f90d5a1a2c5a6475b88ce3ccc86a8ba32196095c87d82c51b1e3eda348cba32196143c70f446788ce51ac75a4467a1aa2e8c86580af21f6092c85780df0122388c70980a1870e084c02c846704ce0284348875a9c4716c45d190cb244e387e1628fb69c27085c83c4df1a3ea016c8744dbf842e3db25d1cdbf04422e8a6c7cd8f015e102479991bd21e936fe6a98dad8096355e11092249aa743ec0578f329a5f13dc393421f843e020a696c3d321c531b6046802486e70dcc1b78a5c960331b46058b0106b93496188801f0db5347e4ad8d15a1ba57947e44ca78ce24b7a650d14306360c645054a45948a388c7134c7786861bdc2e785d5226130c61e484cf00d52ff69bd830f1aa52ee61a189ac976300941314ba5a4d2098a55fd51524152af676a820921252ade81983fd207126868c389a095630164102843488735a6c21c8fe108023f6a54cc45909892a1e65580468353059466393070351287e1f4818a896f16042be84b727d128068f7938b269d10de50084369423559c64e443788a60ed41c89311086d280622983b50d8e47424e0d2c511cb020c07b4887810603ea0cdc0eb0336326a433d08d1aae424a432cc251b591d5685588f68dc3387c6928ca68daf16942d391188c57097c662823906ed07962dd81e48b2345dc8b5840122e915ae209940289b316a42f3834124f2008478c44858a6a11a444385690d9a546221ac031276d0efe3a493fc85df0efc26742e5897e18ac25d410ba682184c17740478bb2042c07b83cf0042011c0968487021603dc1e7888f16da086c0ff80d904be11548ec9373256a34ba08dc1c11421042e023810b023610d42d4888f068601240109431275e22ac2e883c71a16136417244358236086c023810b0bae174402487db021e0d0c9e99431111e09744a784352aea0ccc17f86c50d9a1e7c9518cf30a360b9208dd1bd008d042e02391bd049a1f6c085812d23ce0ccc08d821b295a3274502411b83824a8c50886c32b69011e2ec80470236056e60680f6808f046c023822104c5046e023821b0442175c2e8815b090a0d0c05b802104a20f3c1e29327295a4c84aba89452c0621442b5887f157a55e408d8e630f8e18a436b456b86824e942f28cf31cc6046443d4485808e056c2e885d70686086c24286ad2bb244c41998cb70d8a15ac2c883330686086c1eb86e11409164605b80b506860e9c2568dbd140915ae05b80b501d6) (q (ReplayFast.packedGroup 6 0x21621d8d42512a10ac62438f6a852b098c708825e81430a547f280a120120ac420b8f0a8563207c74184351f220ac414a8fe5014240242cf8d0308120ff42098ffd1fea401c26c839f0f161c643ad821704420ec23adc81f1d0610d482c8f908d1708847b644d9890e107c40544358142402414a8fe51a0610241078ffd082e4ad478583fd090e202c1b58ff5083f4eac27b858f0146120ca3b811287633e746198fc885630a547f2803311a5028614a80211f920ac47f280a11f22169c01280d9011a3a0c1d7c1511c710ac60508f91041e234a050c295004210d47e4881f1d0616c40e682951fca340c1ff84151fea401c9d286970d3a02842da84d8852b0a5448a881f1d060f147f5805b079e3ff407282b11f2200c43ad80790ade1c3c38083af083a107c7fa93d90d150ac61e795c900490a5614a8915078a3fac1e78ffd103e3a0c158814f1f210ac602d890b0eb50a561e28feb1f92245440f8e83052a3e4401893e70e1e1c0402d83cf1ffa1d6c2b7890b05620ebc1d88105083a107c26084c31fea400c9ec876f090203dc5a8892e852b207c7418fc902a224541e78ffd01ca01f4389875d144203dc12b90090c320a5412983871fb128861e78ffd103e3a0c0728fc902a224544908935014218648044915903e3a0c48a82131f91245640f8e83122a083c7c8491583fe0f3c7fe881f1d06340c5108f0b0492095c80482091f3a0fdc7b68ff525322452510c3cf103e02b4510868b201128861e784111ff9281e26d8b1a933f016c24e498d83fe489221ac2571e1508460a882110869234e40f8e82906f07fc041481f903e51ac7c8481f81060f4c7f2821d1f3a20dc39f874903fe207c80488d31e1609447d382671cf60f347f548d387a63f941ea840b1ff9207e1e98fe507aa10247fe47c785620412050c2570496085c12a8f0b1f4e3e747ec80df012202823b5c5e709ee52245b1801f09061b6c2c0869d27491b2e0cf82fb191917563068ca68af749dc4dd8f8a89172a4c5fc8942869f430483d910511e643fa0afc0ad070a1b6436e86d30f8e071c0af834f0af6073412482530916175428c82570d9617d4257827f0c62076c55546cb8da60e041c282571b960bb4b1b87650c7237322eac15f0d964a92245c81f02bd0d3e245834f068607540af87c70706342419982250baa173c096899f0ed5122e1c0838303aa37bc1a7c1930d96057c0d086dd034a1b648ea834e82bf02b43e3815f04a615ec664820111a6024cae7848b2569057e46981a10db20e140af95cf099a28144478d5a82bf234cae787c7012602b42bd815f038e26345038105056e3732503c493256926363e380ad0af6071c72082bf1b09234e4c686d30dba1b2c36c825911a526364c68dc70d961b4c3548a70931b1b2c36986a9070a26345b7853314e926361c286cb0da61aa4293852914f62a5c1428ac0912336bc0108e4e82bf07fc041815e903f1b2c55047c78f8e207c0d28193079e221a40fc38504fe1f1e2ec81a10d96064c36c83cf0ada1f1c927806a8f8f06840c983cf0d9615b436c83850962133450247b1811a089a388c23504da1b5467681d910d51b5e8b282ff016e52f2288c23f09010cf6064888684171444b1e41f79e1e083c72d4015879e0f2404680d90dae005404680d90792121c3d8820b01e223f40e780eb079e359c428889100d202dc22c858103ee066c1ab41f7816e02d407580f11ace09341c794d3144212fa00ac08d01b20f2424387b1041603c447e81cf03fe03ac1e78d6710a2224405b8711002a116455d901d0ffa0cf40fb824d255a09ec641864b2aee479c6c141f791fa1c440ff825d1c1e291c0fb8f49259a37ba0fbd25514b2192cabb8351140d005607580f1015a121c1e783c908b210ec04680d90b52056c9608c03002a1ec40ff820b11fa56e45db8d6703ee20d40aa8089023a2fda3d8d2b51d1240c440f903a8daf40bc75c910d041e016c36b95fa8cdb011c19c46159d820afc756415b8a9e16a40ad82590cda18542e68c2e8cdb0d0c1e783ef097e4f4c42846158a9e056c05a80b704b21f1c128866d255a0d0c12b85fd011a2d4499093810c2a1ec46cc4615811a55d42d48d8f0c2a2aecb629449131a44aa3e3c3430bfa16a40468021079e2fbc02387c7098f228419c415b811a056c26349f1879e03da3e3c589185e041a263c54f011a1f1c26381850cda27c437b86f901ee52f4a4c83c908aa0f3c2678d432af23a3c0c54d43868621fc2e1904293e3153c263866d068617f42d491810d5216243698673011a03dca5e83cf1c2e10aa263c7c70a9e023407b8455079e131ca128ee303151f1e2fe85a90a9e02343e3869f06ea03dca5e83cf098e0fbc25a81292426004c62c8989872647223e3c5fd0b52153c04683430f8e46041c985d1297a18523e3c54f030a0d0c2fe85a9011a1bdc07b94bd079e12d430a85d12aaa502230ac5a924ba3f7a2a7c61513121f1c22a86a30d3a16a40ef8cc90d2e153c1a185fd10fe0e4c93b821723720d5c2aa91bd0b8e096a4c4c1df19921a5c34e854f0d460d0c10d91610cc221fc010832f095a41123e3c6a30d3a16a430a86970a9e0d0c04685fd10fe0e4c93b8217010e03dc9908251016a494c3d8c7b11bdd185635183430d3a1a5c24385fd0bfe37c430a8393011a45845f789f11956) (ReplayFast.packedGroup 6 0x24c1e281a10db20e141e985d917de133c7034127834a064c1c2888704fd02ce1a0960b0375024e059809307020e1409381691e2a1b820b4c12702de00920afc367130d049e11580ad02be07240e38d0f024e057c0b48ccd05723582115c0b3045602b40af81c719b6343c6ba812705663652115c0b3012605bc64c8417004a37220e4c0ad02be0b7a0b4ccc904ce05a466a82b91ae105a66648383070a0e1c1628b2905b63342059c0b302d2343c056816f004a024c1c08385039105a6059809304a605bc115816904aa0a6c0e3841719fa0b34727429b992202bc6c5422b824e024c12a8c9482d333241c1838505b625a2093c2211a1102ce0af816f27d6024c1c68cc907060e140b48255111e51ac1238969045602cc09382db0606358462b826701be25b2093ccc91ae235940938c5a82d305a4286815f02de4fac0498383070a25a420a8cb3004208ae6648d291921072612f93cb0dc105a60af816f27d6024c6648383070a25a40e4841704560b6c44882bf1a6a05a469c422ba7d6362c0b48d888393324464582bf197d05be0468caa82d30e049cf412785360722059ccc91a1a362a048c5c31f0901de16a82bf1df2472c795402b913210ca004d6b504c1001ea3582211aae077482c800d002200ac04880071daa3d6c00482470a2e037c8c2807721c22f542ba407784420774003918505820242004c22103ba001c4478b61228d001ea35822120b2001c734809102d2355c008800f001a3bcc6dc82c11d662f5472c822114b1001e6ab800700120884048816920b23c9410484f10b463dda004c0911aae0034110905911f2002479882c11eed00266ab8007805605a404880df029612840048077000a001c38f80b280131c5438987230e3a002409340918442355c007905903ba223c2d6946b1d023c241158d57001a0884447816f1f364a5413290591e120774a358e8102d200ac0078fa501224a6406f80b30e3621343a983ed0bba08ba0b7c88f02de0282115c0df1fc610541df900482df223c11081dd1fc6168ca358e8100b241647848d7901be08249ef416984424164447946b02d23a0478480df111e05a411090591e1208ac7eb816f200a0774a358e811aae003c2d6833b1f4a0efe7f18cfd109a102c8ec8c2b1ff6107421393ad0a8a3fa41df92771f350efe1049421287e22aa19dc22120b208ac11482608457088482c888f02d23c240ee8fe328d63a0467e8d57001e00341238fa5109a102c20a8ffb200a0f246158fe904563e6c47c8b87252a310c2c584ff18a22852115c0df04122fcca2188aa82d308ac160822120b205a411090591eee091c110946b1a12355c015800f001a41640ee8ef306764a5494c817f04320fb2115c22b020a0884a358d5700560044006905903ba2f540b482471eee3bcc19dc14b230a42a485f84a100b2037c1048d3f00ee15bc1df870e82d3458c0b48f76845708846ab8011001a41640ee888f28d608ac1af81691a5a2e8c734949317aa1e2c792871900b20824442422b8442355c008800d20b20774a35822b09462e8c76591471ea22c445ea814b210e037c69f422b844241640ee946b0456128c75990e11e62052c2d180df08162b7c879805b0792439a115c247044251ac6ab8011001a41640ee8bd511b63b547348eab1d4e30b4048869108161e0477487530e020f241158ed9067623749098eec91b7355c006801104422f5412384a3005641640ee946b0296236c0588c01012215d246dcf5b1e4a524c02c820911b515d60a584a318022af42ba8b6f1e49300685d907116df168c69f4abd8296128c2ba85a316de38b22bad093157a016413380750e1e1d4c3a4822f0aea4ff25b7c4a30b46102c1e48b6e97ef10949004bf380b616ec10493fc9753012c908809f08ae02e25d1d0d302d23cc25b7cee922ee354c8514b118b3a168c8a34ac1a32a46942028f70811f02340474abb89ee2d8c6924aab8b5a0652554c529155112560ab849508325702551c6b129f118f6343894c874f3b8425683a7001e004431e4aa1954646c254fccc5017111e62c784788feb0cf43fa4a8786862e8a53dc033186526de1c08cc28ad710242b5430f80220c3a00dc01b136d1eb637c87ac927f1b5449f4651865a020a177c65105dd033e06796908dbf06cc36f46d38da630020fac1fb0b12073c2be8c0f03e929c61af919e9307048c4c141618cfa05822cac35f0b2929ae0ff8aba885b01042164a21889236a2268cce309a111e62cb8478936f003468b49159dea3062301c3430c05242e0af91bc91a70d0c89848b183aa2442349c52b0de20564334819d0c321a4a40fc26303a2096a3d6c6732c591d6ea3880288dbb2fcc2248df48d532ea4224843d153d171e2eb8aaa868306b40d781b11251074604681d108b20d02235c047065d074604681d10683094407b41d18bd20d0412585ff03a21b7404684550b8e0dccab18047136d0dce6068ce883a302340e885e904a217fc1b9846b049e092c6558047297a526411387ad0b86302c22a815b23b21aa43628c308d531aa43118aac88d71bdc3238665011a2a1a1b9c5ff04a217a40e8808319560dcc2e689b886e7020c2ff824b06e60ce455d43738bfe094404194bd162222c4936846b181505b61b98af306da29aa0b5c16d02d63d040b48fc489b3032466e44358192)))) (q (q (ReplayFast.packedGroup 6 0x69e0d080832982064c0d082b9183e0a2c0d341df9482047c55241a794862a9c6118c1b0646069c374817b0876077a15cc1a103262b2458289ef0de6020c52f83031606474c05682b9161214cc0bd42b9810648bc8e983bf015a0b8c52f8b050de627bc4e382b9063257041ba815715b90c0e1718a5f13de06dc58286f3089214a439787d50efa4daa171c36d14bd077e05688e4834b0c641818a12834306840ef835f034a0d943bb82e303ce37bc1af81a506ca085c171c0c9196e09cc0e895d883bf17640c981a1071a079c0ef931b05c50e363bb81a1019209cc0e88a45071a49a412382491a790e360648cb7071a09ca171c309299e5384466877b0fa21d7c3bc8b8905c630723bcc4e5155220923afca4113b214a441246ed892e19cc37641a183421ddc2ec8caf0326280c18c808d16b61bcc22b8b4f14e604b4302836d023e1d7c7dc843f0ef21f841ba861b092a2cc23bbc08d008d06862ec8a0303262d7c9b687750fd21ddc3f9836f06322d6c3798b5d2a7217e40d048ab8dca4dfa3e7d4351841064e5a08193025a518404687cf263653723e7ca4515ce0ce47398209041e3e4c79d8f7e832759ac46a843b179a2f2c3788a250372023422a8bbb1516518429486050e5e1f2c3e7920d0fc222ac056949911b62e5ca2681930c35236e1b38e3691571e940b98bd102aa22aa46acbcd17961bc45128a8b28c202348fb9321015a11243d2817317a222ae0ab944d172d229e04694c08edb1db47ff80a09133324c0684865991221940508891857a0412432c2bf114d01de7a280771e1d214e429840b082e428a429cf2508123c8a049c0931575107e049841e88d7024c235476b81261daa2dbc0930b6d19b6049866c89a7024c269419b8126066a426c09310c906a604981a889f3024c27c40478126011a423c0932135204e0498c3e8217024c08547f5812633da3f6c0931ae51f7604989c28ee3024c423472581263862316c0930c591c8e0498e168e3f024c810471d81262eda38dc09317650c4604983108e2b024c6b344918126124210cc09304311c4e0498c548e1f024c61246ed81261f72370c09310251b6e0498da48db3024c62846d7812633c232dc0931949190e0498c9a8c47024c4dc444581261112005c093001516d604987248b47024c376457d81261b6a2bac0930cb515be04986228313024c0c4455581261552089c09302251516049854489eb024c27a438f81260e3a24bc093092d15ae046927481bb0374234965c8a2f024c928862289ff0b2c05044f186ce0aba238c857255910ce47f8ad087bb3afc104907e877f024c5504385801e0e121c6c08d19d906960648ef5034902060648ef5265e079c5698235196e02043884055874601521c2c01f0ee10e0e6b1887c834f14ac0d3430f861e0e065f284cc86b7004414e8d8686ab024c2da4341893e1284050433b842a12dc3cd42db8ad6464c1fd91a0855f0b6c7e583cf1fa208ac7eb82af07ee3f3a157c2db1f960abc15c96b8855f3bec1158fd7055e10447e842af855e0b6e16d8e7504563f5c1ea834085b70b6c7c082b904563f5c1fe84171f9e3bec0258d571f72027c82c82171cb217644e842db841e024c1158fd712064ad420b841307fa10247e984871df63f547e7841f1fa10ae616d82b91f9608ac7eb833b1cea598c1a0c4091fa10cee16d822b04ba0ae47e58f811fae167c06c8409041e3f44afe8fcd275a0ff47e742db84563f5c15c8fcb05b60cec15c8fcb04563f5c05a841307fa3f547e78c2b148e59ac682433b8126023473a85ad014208ac7eb82b91f96167c06c82df1f2a01641048409082e4f7c7e8841307fa3bec24384931faa3f3c20f8fd285bf085c93b42db882e3bea15cc2b903ba3e040468e7504563f5c2d080d9078a267c7e642b9811a39d406c822b1fae0f3c1e28fd113823f3430c805b05723e042d0849c8573023473a80d9042e09247ca85051f450abe1e78fca8537162c956422b804a023473a822b103e0a6c10982091f723e54a228020853700940468e7505363f3402d822b1df600b407b80d900f21c643c583cf004a023473a8fcb2926028214dc025045602341e480f6845700940468e7503a203641a182571f02083c1158fcb264e16bc050815b132616943b7963300b2016c2338c15255a3e547e6928b1c061954187429380620f72115cf81041e0e742d380211c7205447dc41c984ae0d5a0e3c051286106ee064823304e6214c0f380b7010652620d2c23304ee09cc0f486cf02ba37441ad4037846600da0d0caa30d1d06661ba8dd283272f442fc8bcc82df1474321416984660d540cc87ec82bb0d0c11980cd06b6096c0ae81d9005207a4867412787aa364a074c233047630e2063ccc52c96098a062c093039a012c42d810d01d203ac0628191018e011c3cd857d0fea0cbc336864b0dad031e0648249039a012c42d810d01d6067c0cc825306aa0abc48082f7024e031c3cf85d90eca472483d90c121624424133861916720a6459541278f361d540ee857f19be366a063c0eb04a6032412481cd0096216c086819906aa067c06280cb018e0abc096890105ee049c08780d920b216b40ff85d91b7a472447a816929be235483d90b121fe442430c829282d3121c2388765069d049e2be85d1244d035e48780d71479024e04983cf024e) (q (ReplayFast.packedGroup 6 0x327c6f68de70802376c04f85190172338402583ca81db001c0008131012e03b464f8ded1bce319c20087051bb503b600080ef01da31e2077c05f012e104c1ea8c7c800f000400382510786017c04b80ee878704c40468c46800f1014000805f0262001c64f8ce101e203ac024838e800f001c02f807929261e04380857308260f247024007812e01e4a4983c30f1605443a38dab000e34ec1078d4481df03bc1e844258262025c65d84131969101608e800100be15342a3836b097e116422a8bf087a331e42098c7c84a3017c0988c9f01de319a000c00104a20f44670890b00bd0f4603c825105a636dc128800100f20b541298d1c87970b5468e43b38342099474a425181da000402f83b312160f2c03c83d104a231bc1028cea87a300cc01e8c4a84a301e424f854b0a8e5ac4a4587870f6e139c32e8251040a33d466b93ab008e08621d9c0ed00020f2c1d98c6f0a3209466258079093e00f402f854b0a8e1a44b5887810f0e31d438087b709ee4eac27392110cba109462e8c6b04a2314c10d82188767017c03c8033292608143c096b10e0215cc1d983d119d6312467a43d18a3238521e5c079012e0f2c019820507fa5ac43d343cb812e0ff463e43c3893e152c2a3878329250ece6fc851919cd00060988079193e0004643820501da311a102c4ab0a96151cb4f9492800304c40008563196103b61ea805e800304c402f807908ba000202fc2050262209c03c80ed10664e8c259805f05a61b0412982d510510dfe02685ab156903b603c8131104e03b441482d500be0afc8f3882c81db08140988827012e208c03c80ed106200cc1bf96b110390dfe02585490a8e0ff41248821013e13dc9d580b9175217ac9568b67186a0a145ed40ed8262209c03c80ed00be0b4c12986c081db04c4413804b012e58c406280ed071d081604b8823105e08142098832840b20bc102837f00be15342a5854707a60f14418881902965aa21bfc131104e20bc1028097104601e49d184b1103a187cb5784010f5220843f3809f286e196432e92d310560f4c33641318262025c411837f083220ba1bfc13100f2025c411837f082e20ca1bfc37f103a0e9c202882086ff152c2a3841710661064417848d2d5e1eac3da837f0966017c16a8829236e139c418865d2d1220aa1bfc417106649a441482d5025a017a128c54d0a960eca102c49b00f104c604b8205079e37b401c83c91c12025c03c849f29161e041ea8701026108161e780790b3a15342a583d50792105c6338dd500b60eb43ca87910e8e1c1c3db84051bb6081424384a3091a126c5858ce11bc6379c933858f1a925222102c54b0a8e139cb5784e90cba378c0a58d9d19c2223c68e837f040a0afc6a788031af504c62b98c7c800315342a58cb109265ac4b57800100661eac623870307960eb4651409784a2025c345870d0bce0f0c2d783d10a9a151c012845508b252f446b813110de133a386c09700f2094434585af07a215342a48547004a11541e18459297a526446b8bff026249b45c68d2b08f611d443f8bf12d76302204bc251012e1a2e4e08024812f025c128854d0a92151c012808d08aa0f2422c94bd02622fc44528bfe812f008403c8251093e1c3464f8d9d012e0b1c6db409784aa093c3518d1d1ada1a2c39f878d012e23046ed470d80f2127cb59468b8b4a08341bf4251804a1a2c2a685490a8e2354128845917fd0946128868b11aa09641e785a9016e02d473f8459068615342a38131180e2a745df8ba707921a34265828506c621c494b8de903411a2e12c825700f220a416886c08497056c99340798496350403c8e5110360f541e783c9190237cc70580210b4e016c1088db0849701e4728881b0a9a15242a3824b004a095446a84591b9e2ffc73f8ba7100e2efa03cc68b1a8207344728cc10e1a0ff403c8e248e1b1c3440d48e59036105c386c3cf1be51a2e4728df30d16105c66045738a9a152c2b9468b903623946f983fd1c4a1c342d0820f0d16382c21292110826393427b89031c8523fe10781d691cb0f3c40d470d99021c3466083d3082e37ca386c81b0e1a0f446f9470d903603bc1fe87051c491a2e01f854d0a96083c02d81d7288e0eb203cc24900f251ac64040799036104c7268d6f0096027ca4a80b901b24ab407880791c1610945fb80a70b0e190c005868d078101e6019854d0a96016c1d687950e1a1c645f980791aba084c3458db091ab11540124867860a08b447b485390a6219a3f0c7d10d5659941e288d50fc2237675f8ebd0822396a46ad0351e1e104481c47e18fc2447402d899322751f862d0849d00b6446c2088f388fa30f3c1e4875f8ebe3cdc78792b5093e3d123afcddd0ef2037c3af85a7082e57f488e4779a05e105c81c475fa22e44342d0899e88fb3714157438da77e11f21c5c41107ee3d921b2c0a1020a123c15e906882bf057c4a141939ece0e2c13281928607008413142e396822d6c0d0828f12dd0ae631a811f0141069e09e88508343064c0d08f668327069c0d082b903260b8c22a92990c26020c472879716a609243938d330ce6320c19c42e38192184c96592990106115c21d88e50f2e2d4c12682490e4e19cc6418b070672383c8d38a168327068404194c10dba0684041819305725304171830311062a9a181c2b90516064a171c28b1835) (ReplayFast.packedGroup 6 0x300c0e880550b520f3c54d885f274a11c40c5822723922c04b3e8a0482b730340ad42e5827620f20adc5fd004a17fc04688d500aa056c12c86990d3e52f417283cf097e12d41f78355284a04a43d38ee3002626240c542e5804a01540c4812d079e08ae1b581a104ca064c2ec84de82b7235402a815b04560f3c1b58025011a062417285d103250b961b58185068617f42ff887f185e291418493d9297a0b9403543098392062a172c4cd0f4e11d41848a1e8457056c02a83cf097d056e01281d10456056c12d42d7896a04b20adc15b077d08ae1e78025011a095ca5e834300aa0624115887f24da17348fc806a845716249fc83430bfe47c46854055804a0154115854f025908ae012808d00aa06242a184af0a7e4b043ac85a911822e34485949881570aac433405580aa0d0c0c48025011a115460680ab0bfe1a7434b854f0bfa0d54115876b27b252f48cb88d1029908ae055805506860094046869d0d2e07442a7835510fe06242ff8455181a0724a4c825b155a145c2b794ad06e60b7a0a6c87f0bfe4074392810681570f3c0c4853f0a860b9401281d100aa39fc1a1808d08aa303406c850d087635fc6828cf30156190c05b825710a201a402b8555219e1182055cc0306860624a6781d1011a17dc12d85b12c6611c4055814d23be578c30394aa829b08ac13e814d16f502ae12d83430bb2076437e82ab09f20b7c463405583121a8c02a876f1a09015635181890a7e150c1728025011a095412c805515fe107460681d101b233cc285885b015600a402b939f06ba47bc5d7846105ae51c2230c6c104fa29642308067023e264c050446182961c32172c5e50cfe59cc172441d84b2526220ac14b0d810f8e1f189f48313105437d86f9004a2a6c0468047004a023495294c125ba11640e086c525822a6c07b93211a0e021c05a841d04ae0624113441d84b2025c0e44415a54a0092205ca0f22be0fdc8a84407809a02e40128cc486d326ac1b443ff81b62d9414788ca86d30da451d844112690fe69b4889c87e71a148ab43ab93f217e44fa4399879213220e9c5ef24ad03fe07f81d31f7503fe07f8f7f07560fe47e340ff81fe3f041d58fc70b520fcc77c8c6d1ebe0e640e683ff1f7e179c46082550d061a7434b80a1080e0d5443f83c9004a2a6430e94bd0a9e4644268927a880f03fc7e0839907563f1c1ce84870ed62e421f9c3ab1f8e0fcc7bf83f998da39cc3868f5925690fce3f383ab87563d7c73980ff1f82105c77c841f03963dfc24d87810e920f247de9059042e3e4c5f9879487330e6477c8fc501fe3f0420a83cf1f750eae07f83d51f810e667e281d31f760e640e98fbb1f8a03fc7e088d527b2323a1ccc4131f8d074e3c180ff88760fcc7dd84071df20fe47df80ff1f8a156420e840b0756074c2c288a307363ea414c8398875710ec1f98fbb080e3be41fc8fbf01fe107420584e7078a4da42d5929f009a21c450285010755107607f8fc5080e3be41fc8fbf276a10347e340ff89ce10742038ef907e63eec1fc8fbf078a3ef41e98e7300b616ac94f8487009a10ec286890d0142130c30f83ad0f221c1ca29846108ca3ea427780ff03a647fc2f58aae89cf101c77c83f31f760fe47df83c51f7a0f4c739805b0b564a7c243809f009a48041f5859309de21c4401850d0a6a243405084c30c3e118451c86a90f561c0c3da83ad09ce10fc5b244e78cb2139c51b94de9007101c77c83f91f7e4f647e3840d1f89102e1e396b887f3101c77c83f71f8e0fe47dc80a105a2095c7bf4407815a10ec34584111f8d0fce4018f7f08163be41ce84091f8e31b4739870d256a0fcc2038fbf1f8a179c9d58b909007102c77c84090fcf095c7e347a9870a39623d3d55518b11e561248fa08f1b0db47dc449b8b3e0e7c20fc0a1083e12347e1849b1f8a0e9c7df83f70f070f3c7e0441f890e3eec5c884a5082e0ff42048ef91f7e107c7e043f987f2096477c47378c720282386c20f04263dfa237cd5704bd00e601c8033007e395a0b3c58f021e12bc2378167120a1ffa1eed549078a12ea103c3dd040e084c753470b87fa3aea360c6c1080a4272360ce8928ea39b21fdc3fb1cda080473745afacfa47222c8d1a10d0e468a2b9c6f70a62056c35243aba3fa174c2e683aa81db4c7c076430f9a0e03dcaba86c5061e21422b1ceb91d7e3774a834555808e089a2a6c4051f1a0b34836454b890e1c4c40541a7a97a05040d345278a4e2c522a4c9c713a604944f7454789661a9227fcd4706ed0c4624b8873062113a655b902e8963104c2049060890b00c4abe44258aaa404a202c2c909fd0b6e16d859088032fe4a7643fb841e08247bc415f86be0f441e58a83051a0a2c0af43d184fe08cc12e43cb879629741b38ada87970db452d43c3803e0a7412243178d52047c51c42d785d60bcc11342518232484c28888f109050816899911d1d7e1ecc7e3413193c20c6c4eb40ef84ca0b5c42b40dbaa5e0c5c26d84e517b1000600080da81db000439b40dd80021c2a04bc9511b0d01e694c877e80bf44e481b82bf218d001e24286c50d860372000c001079e017a000c0070002025c077842500f203b4209851907f63882076c00101de10940038079012e39241fe85191c3501e600080ef01da01e4102809719f2104c67f40ef800e0004098809700f2))) (q (ReplayFast.packedGroup 6 0x124027825f04c601a42aa810b065a010c0288013001e00341ba86f7015604b424385310b722db463195ef29763964a5c8dbb08064dcc06c8811256a3c82085c0690aaa013c02180510092004c007810b0316079c11885d10bae04040108303136a166411982d70fd602ac09682f502ce12d40238c930a7652e216bc10b00d201440278049031615544da82330606079c08085d700261b1c69b8d23116e0ddc028804f00920c0c35082d685eb19cc34d8c270ffd07e60cf8c7e821701a419c8069008619b40348049009e014400780210aaa0044085821b193a381a0c5c33900d1042e809858f1ab102ae2c1880906ee09145e9869b0d42042a034c04905be0124027825f001a003c02880430aaa062c18e80690b0607e4119826310121fac5e986a10d36184c24b864f26820bd400884250dc2408c07b80ab025a13245a888ca863b012402785550022162432990130b860be2034c00d001e0124021804f0aaa062c008856f03f216142d8831f297a01a41be8319063a15ac4ab431f801a003c0248043009e15540c580110ade07e42c285b104be08cc17d822d0c9e0c7c05587d0863f0c7c024804f04be010c02881f68b6300340c58049009e097c63182330022509c21281070dee1faa2c2c049009e097c119818b0aaa010c00988fd0fa21d54a1385811f6a40743fc41f983f2356417b94bd04fd15be12f858f046e404c0fc88811375062e2aa804f008601440248013001e089c0f385d90bae05d42b7818b04be16142f989ca8b0b098c12f834d19260a5437e45838be63dba0c5c5d9031515be2aa8043009e175c2ec822703ce07fc0288049001e04b40c5825f0fc215bc2f988ef0a761ffa2b7cd5918b252f44e845558ade1554199456f809e010c02880490aaa47240c582f08ad708ac74380df2356156615a8f0c8aab17641978305009e01442aa804904be010c0fb455580920b7a2a7cd791fc6128c8c242c591e6404201cc22b185100aeb06874b005500b601c93a91d1a00b4789405f858a017a2a4d5d92599149e2d683550bb5145e325886a8907145c241450b8bf21b9431a85270fee186c35c850a8a4f18d435f86bb0fe23702285c7df0d1d14060ab934a886310c4015810d13c913b63db84ec862f0c5ca4944f9855e58a416482b3203d13be82b912c89cf086c7f94473896e49da18bc78b0e3229ea0e4cc4120950536096946101fd03560a686a301aa1a8c2a7812d03920b7a0a6c69d0d2e0d5435183430bb20532162c30104564c12138c2c7058a0282079c2710daa073c0f882fb031e03ca16fc15b0d15062e0c5868a81eb214407a424f89ce290c1428a248397072c2e1801903fa09948f081ff0b06210c0a285d9049e0b7c18b801107ae11cc273801528ee18b2273c1a1240911ce07f806702964ad475c43178032210c2c185c303fa47840ff81cb0bae093c13280ff0792391418b81a10d8203940a5892c862f367c25d8473242e216216fc7e105be0f2434542df83160f5a127c01923c2160c42183cf049e03dc268424f8032210c2c183c5079e170c0fe936901fe3394a6083171221072e00c8843090e03fc0088d912bee046443241098b5a0b7a079c13b0e5901a68ee80690212093c273856b033e063c0e5804f009203cc012856b05e3097c0fbd1c12cca4eb43af81f71bba083c3bc41cb839e0424034802923ba093c2e181fb05e24a5411a84ef0b5216b40e5825e89df4a5442e860d0d8e073c2e181fb072615ea273d2950b56014480e885c87bb027c0128d9a849f139c08480690397073c02494250051065e6748276828b073c0c78069039608740cf824f0922477410b819705e21fd4277814509a21f6c07f83dd093513be428965287bb067c0c782f109220aa48f783dc89cf063c10e819f09cd093e0e5818f043a067c12784e781e6085c8ee84d183fe00943f044c9895e45bc06f8f2b057e3c3a257c6151d11093e0e5821723ba2194084824e8937251ca30828f1951093e3ed88648397170c03481fb05e24a548ee819f0396126c8ee81cb0b8601a40fd82f110c9072e2e18083039601a40fd82f102764a548ee819f031e01848dc87db01e63c3c25782771e92093c0288778895f0094877449b8b5a34544ad8247203a09da0e5c1cb0b8601a40fd82f123ba020c09680ff057a3ab41078548839707542e1806903f60bc409d929523ba121c43281cb0c7e16ac028901d1e91072e2e1856b00d207ec17891dd0396185223ac0ef04ed0c9e193832318421764582403d807e471a01dc03d007652fa232d0d124223832230c801031e2d4429d818915ae53c2003c535000d1076a93812d055d02063e18080877f0b5475443738dee20e21a5c6ef0dd230f2184c05d118a2212081c4a30205082e105852716310b3e24b834b0ae9096e16782d10141095648d833884570b2c3e341d185e60f920adc18b181a00940ad92c10eb2074404680550876062411582570b620954a4c93a5128a237c3b2851b1d92441c10981510bb21caa115c025011a096c20e815b25821d6460181d100aa06241bb85a9079e0f249d288df16b208fc115842b0259096e02a802503a206241e7825a8317056c012818b0312300c0e880550b520f3c54d843504b647e426f425b84b6242c115c4bf0455062e012808d083a096412a818902b61bf460692c10eb2) (q (ReplayFast.packedGroup 6 0x4962020d1ef24265404752402586024b9200fc08d07a61d2c00f8c6d07aa0f340128041010608942ec80852c963394382842d07ba018c2b382db0aca063c98180d680c702341e983d5079a009400f8041010608942ec964b07ba1d2c0428ce5085a1f3403186f90a6e14ec6a4848310162912031c08d07a60f54012801f0082020c1128c6d044617642eb964b0e0a0f7404e809b19ca1f34063874b00c6022c4fd950105f2479c1588f011489022e63084a90cad018e1bb91c9053e3762020c04100c6087404740258106007c1ea83cd18da02341e982230bb238bc12f8ad50b0610dc703401f804a022c1ea8083011a010405c801f0fb6088c1128910804b020c2ec808d004a0f540418225043a088c04683d31ede38bc72c96650c4a54044fd408b87aa02341e989a7079a4da40e28c37036e06d4012885301160604101946b01f1022e04683d5134e0f3401281b726d21d2c1e9808b0bb2175c11185d1063605d4557431b803e269c9b49171107630ac312817504be0e445bf41b787aa02344d383cd0e96020c0428ce5085906d60129664824315fc53540ed81da04b44fa8b0514ce0484577831901fe0cbc2708b1b036e258c26b8b0f268e10dc57d844106820f241e28fdc83131bbc18d95be81db062459181b712c603b458d8a670f2627d20c4c0ed16362bbc37a81b712c606241af8375036a299a0c4c37907be06221bcc0ed163606245338539162e056453381b712c62bbc37a893d06be528c33a84c5148d06260c489f4836b1ce45704189863e546c076c1ad14ce06dc577837912c627d40da864101622d440c4846108a62c5c5878afb02b204e405e836d01d9190659181b712c62bbc45a89f4836f2bbc3268c9714ce190458280830c9a06dc22b853b0a6a28fc57d8b23162e1f8ca7e83148c9b2c6c4fa84e5036e0c7a320c9f5036e138c18f41b7acd62c6c32986f513ea06dc43c8641161e008432681ad037e156c1af87d517721df49b68b228ca70c644fa464d8aae10ec09e94488c8327d4b358a068c7f1914318448b801a005c0f8886a8803122c2008fb2850725ac59c8283131518b69b481752d89187e5e9825e8c3b1b6425e45838b06352a30dc013263916d69988ea1265d16c6388932e8ab352a42248a508a7b1134b1545338b1e0a7c1224489890e4a5c24444478042009206bc9251726111c06b44df89be51ac83744df89be30dc89d44df880a010c10683d3230a4ad424392972b190b7e1398b8304e9095e13e811f14b1092e046866c82b72df45bd402184ae023402386410042092c0ad89c08043008412bc08d02b64b5c16f8257016e35a21dec3bd00d511de516811f152501de8e589e72122102420b8039121601da0c2c18501aa1e7a1dec3bd011a27c496e808d0c9219542ac91c9025a03fc80b8983049d0ef61de86d525ba192412692ad09bd0ef61a192dd016e02d423c868d24da21fc3cf86ad0a7a4dec6de83bd08ee214219dc33b001a304215ac2d9239d00e6614803929950ace43282b305960ad2296c5b112b5141e9b7852c82cf06bc058816688d3317c17143df8686225a194c9eb09ba2ba212cc45715e906b6286816311c6325c30e81630a662bcc4b3828f1645058e286861b0c3e14bc3168d7716062bb40b18961051e2c6a0b1c9f3035a19cc43b85070bfe17f40b183df0c8e096404194992af216d20b1c9f3063e0ca42348163011a2354990450793e606b41b9831f0652141c0b1846988d204ca0b1caf928922c6c57686f313e605940b1959507121dec3d1846927fe0f648ec95b30c124ab45654507811a0dcc18f89f30ce6115423493210a0d11a623495848c5b187c37c851d03124a9458b8aeb051e257a0c4c1890f5918a608f80fe8c3f186c53286f90a1a4a9c30eca6714ba0a3c49d461b8a1a155c2948a631afa19cc30d968d1b69186e4e980250ce6136c53084691126141c9ff86d5188a2ef230ad299177d181e85388f68be3242439345ef803e32e22f4c06111f9179e460912283d300a40f4887c8bcb14ec0c4968c82c308ec0b0450186ce14022c1c5e90b05175633e891683a318a40e844719dea11c22d8c2711a2911e6326847886971bcc1a54485806223fa01fc03f09090d6e00f835a818b0314b1845858bfa175200dc0190035154e2c485528af7121c55f41b383661a4a2b7c9a50af515ae1a18da682c3164c0b0419b845618fa024c04903350b3e524828f144d034606882f3059d0ad615a82cd1ef90ace0508105056621922acc047066d13260c7819f0e350dc6454822b0ab23c7218fc4c9163a2bc459086f31bd60a140e08acf14d20dc40419653015a15ac1ba8ae311ee0c7c0ab95c08ad72c845788285159e37ac2648b1d0382020cb29833d14d223dc19c831f12161e322aac45316a1132647b8af116422254534442582b224f21d8c6e71b2d0dc64b2837116422bc4046828529822b3a1b8cb2114d22bc45928b1d13ee0dc4224831911650c7e4fb811f14d105069e98013076104f604680cb256604f40a080f4863b083474542f59b42336216bc0ef2c2508c62d285a12349062e11492c282cf17e4455410b93c20c6454a40ab8bda17c42a24069903e2ec2027c95515b60a3c570401380a201a401080130092013c12f826300d21554085832d0086003c3f5834d04fe03dc22a87ec8027) (ReplayFast.packedGroup 6 0x32844ff8313060e2ca21bcd08d00b215e21a8c53d295100d63b28037130100be4f688dd005e446c79e84ef06f244ac5c283a706a100be1c583a7005e4a8407f402f805e052c01a8f3f1e721ecc261805b087a112ca2a83ac87170e2c208840f226d0e2e7a1840d1e8100d6208911d006a44ca1bcd11b1e7a13bc89592a1095a0d4607f803522510bc653587e08507545c47b94a905ba472425f85350506540456c82f9269a193c7804283a39223dc0f38ca103da0a1cb1584570382116471880fb1b3e021c42d420786823e0c251904e83ef047c54841b985062cbc4c78283173d03568e0966500aa07fc3e885d902120f241a885e706be476421d80d52c220bb431a850b223e420485a916f0a0a3b0206ad4bd08b2281469884ca80ab2bfc06782f10b5a015475c827d244e48b2067d665079247041a887a90b86033c213842925321abc9658d2f03ee17cc27e85ad0212166431f8135032631cc67d40cfa3821ea4b32835123b21dfc12f84f7021224045c881930a6a33a4956845a80ab16b402a9665079247041ec843b06a2143447d9295019e4764130835f04fe036422c827d2b4e20d40dc855b037e1f243ce9641175a081c20b85f91cb63ce478f85051e4d033e2d683c9084e114c698853f0a86033c33d922717e901561a880d500aa2c3206ac35101aa23021a8c44721a108b61e7919c828703fc24784a3226904ee22385d30b9a33a4405813b028647ba09dd0170bb20c142e687fd19d217643258c83045a2204ab486cb031e04fc09d872d06fa253419bc1230e6d0cc61198cc682870dac4058d8d028659f43d38c650ba90c861a0917909463f7214ac34118f5006eae585c321de006a016c25f0156098c1ba801f005a4f2c13f829501ee095ca1283cf11d100b600f866104c60dd412f95cb046a0cc419080d923ee0f3c3ff8b6d005a4dcc2018dbb0db2075c4cf873b0e8a0f243c488112926211484c4321ab96198412f82350662007c1be83370d9e0c841e794b91c761794096432184be572c330823506620cdc137861304c60dd439d945b0b7a0cbc00f80ab0dee3dbc2d583c5275e16641a88d232a42063c19089a686a33dbc197826306ea572c90982e9054201bc01483a30326126c246900107163fda19bd5cb0a621512198c7a90b16170c00dc01b09e90c861e7856c8013002412e4131880e098a085c1310642042a196c331126d0c9e3bc8f0e863737ec6cd853907d50c3e2c585c485e7110c2f842e189ae138c4df42db959a068a156c5650ace1b14aef42978246568a101c14b01fd07f6009838e83f7055c54a41b780763e0a0c0ced102923f720b9c15702e505160258296822b3afc408907e80ef02442ec85d30b9a111c35b82570ee603fc0308013025250c408791e90c7e01da048c5d923d20c1200bc5c3002e07f432a844715ae281496e853b1c01005e2238065042e07fc00b81c503da01b48e487e127660f5c00a84590779019692a8017003647a493b4017839e170c00d8773088e086ca6d929524aa003400b806505ce355c04883cf115e49dc523891d0a8a4ebc1ba873b04be46cc55a85e5158609f4ad38a212a41024610d9295001a355c0328019002e536c8ee8447039e170c00d877324ee291c23d891d0a8a4f4c2e583750e7626d49d984550cb603c492885390a96064a00dc01b043616042bf81cf098d006e2eb801b0b020244a1381810b5616b42d4857f0b3642440798135032612d429c801f095e00cc1cf878b0e8e1214274877923fe3c3a079c0132b35024607985c3040607ec0db81810122006c2d585ad0b52097c13682b301fe484c17995f70db212f40c940f38b86080c0fd81b70302024400d85ad0b02093407995dd056503ce94c81450b5616a40e7808d255a2144acf80f3022a190c6cd4203836e006c2d6801903e20a9415941b78302160400d85ad252a00641558864836b16e413d41818b0215fc0e788a10b8e23da048c5d7012216b400d858116ee16a42d6826323ba12dc43d80492c6102462d685a904c633140488181003e16b40da92d310f506d62e9866c830315fc00d85a90b5a098c12e93d101221e7c2d5818116a62e3c1828d9a830316042bf81cf05f6051445088f6812316a4356801b0b5616b42c082ad04ba484ca13809111ee366c5c887270a72064a048c5a90f3e4e2200dc58106ea16a43cf86750afe291c2d681cf294a098c12e81c50b8e4a5492a806500364ecc07883510cda024200dc5ad0b5252940e7857f0b02171c94a837504c619d452395d90b56006c90088f7026f0ce46cd40d7943a47da065cedd0fae15da063c3752601030e0658bcd0186035c07640c3979a04dc06180c70d061f3c0968ca90141031e0618c210dde290c06589b3154e308c654836d083a0dd45d58157018d030e0c08c2301f2290c553832d025a32a45c5836d01860abc1ba8baa8303290c55380cb116a26ca065ca4301960c9c5e64137864e290a065cbcd1486032c6098e4b148659ac43640cb954e032c60d88ed026e1b747d7413788aa04f2065c08d11da070422c83c7254a4b7418740438196070426985b70086488a07cc12d195203fa06bc2891365031e05895c08187055c18c81b106da04dc14c82e107121ac435980c30a0102768b58d6b2119023e08c85748117261419b4085825a251c07f406386ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4f5c26e84e509c62c4c58f88bf16110726881809d017e0f4c763815114ae19748ad40bf9772456405f90410b420f4c76383c50bb2453402d894d01b257ea05fc0510b6602fa021c0430072111c0f281c907e6456a0f2c1c922b1010e0018039096649a4a0d83430d06098c2598051254215fc2a185411f564a8c02195cf24061b0c9008cce83931a242c841c58686214440f4039800601c40e281c903ca0f4c4808447041603dc8f3803884174ebc1e283d30b5658c4017865d23463dc420c91a483cb072432c84e68393014422381e5275e04bc1058211111a071c2f09445039e16ac2e18b270a360722108c1cf0a625a32105c21b063d079648081e48393468c0e49060838b01c40e2800283930afc87841c5838a072403081e580a250c401c41c9838a07249d78051025e27043a581e5078a509448341e5938217647038bed07fd07261e98b2c838b07142ec812f078a071c1e980470e9601446ab85ab111a17449d78b27039207946c08e0683cb1d2c31285ef025107263a584470a1e4da45f6824d28260e144838ac116ca07240f241c587a601446ab8447025e0f1407681c503ca082c086891883cb417c772909f231208c4018909703c9082e5ab909703924194852918d046200c40f2c5bb1226267a0e4cb57091a072481282c520a1072611882bf090a41dc36890e4838b0ce409783c50c6603b433185ab038a165c0e486310a6219dc09780511b22121c25985e10416428411681e523150726223861b021a1b4c2598547035a468474285f9162507162df86610bb501c600181ff00e207741e981c5039222e20f2c8f321e107260ff8ff303fe04bc2e181cf0b560f4c0ee844700a222349d788410bc2247428d8e46838b01c400181ff03ba0144a188610830317847f9409da75e1ab2038c003287201c203ac1c906f901c641b8071041e39f416a8eea80e307fc69988b91f123a4c832814b00e211ac1be407185ce547a036c0ab0c060912002c533210a0aaa001c003088e00141e68ed100ea09940368aab209245e490f8031041e075c18f873f0cba1d248888071211a0164a0081e280e3000c002806d22f20f347688aab2092083c18f865d22224854690406d888e45dc0028075000617041c3874b0ba601b49a092990c26027411b82470c4645e431e914080db19640018075070e1d2c03688f500e2004c0c08901013906061c2810108f2228204ec6592092001400183cd1da2083c076809d22224854425409d800600141e68ed1041e111c8bb85a10062075c3a187670e8a1c5c0a8839118660a3c84682b5065501c62608003088e45dc1e68ed11fba052c0389049041e1684a7b87450f720c842754071800600141e68ed10302000c00283cd1da23f740a583872222416410992491ead01b68bc8003000a0f34768806d211a082403a800d003221f43638101219e174c01b8057088e45dc1c3874b0b3a0e4c6ab90492bf6037c7ab824d22822ee46d9405d80262542002c05d000601d41e68ed1000a4444223921f0442412424287450e2e086c0808385211a0e1c3a585c70e1211e40a580131fb9017603a80052222086c8468447243e088482481ff00060f347688059268217041c383c10ea20034afd80df1eae093454f4005800601d41e68ed10602027410b9049074e001494c839101be3d5c126805c800b000c03a83cd1da20c0404e821720920e9c242873f0ea64a2c2eb839101be08447ab800500e2071423c8013116107160018075079a3b4410b9049074e121439f875304ca17041c3874b10b2166413585dd045e42e204ec00300ea0f342e083870e96089c9a08385020251ec0ec859908f2111c03a8101070a000c2e087510492352a03ac0752092027403a90492222111c90f81c5044a3b4410d908d22f20e1c2ec88112c423804b088e0708c218d44bf41c5870e09fa03ac003079a3b4403a91110442060203ac003079a3b441c3821300ea0544473407580060f347688213088e45dc10b908d00b207148a0815104a6091c7ab92192172037c42a94c900e9071616391788007000c1d7409d859645e2001c3d700060894888400387ae000c1119049038a0c041c382c91fba004ca1881290bb24d344fd40038006027411081e501063b420f2c003013a06068bc888f1fba41647ab844722ee0b0416990db22820cec12383792171027600183872222027482c8f5703ca3b4410980df222201840c0892083cb02749148002813b4444001936904ca459c0ff8217044642340808ed100b239ec3a7874d0e2e1d5c3ae81e50492480404e41e59eae486406f807506320a42038c265046a027c85c87d322d5000e1d7904904ca111c8bb85a10006444411281ff22ce3b44242821b0e7e540c8464003a092000c02ec2c32281000e824844722ee16841d781ff071609948b3824d2172177c0388ed1043a42342dd805d03ca000c335407180e20f5a1d7c08307ad0e2e9b484470c3d0e1e1c3904901b20234768838b075e44421c5c08d008e0e2a1d7c021072216848bb43ada64248243fa438b870e41241c583a78b4a45e21c5c38b22220e1c82480831da203641c8c20f075d0e2e1c3904901063b4406c844722ee16848bc849d1022015c84688f91a410e1e1c3808d20b203da1c3c217011a03dc1299141049242e4aba908d295a099c1109111070e) (ReplayFast.packedGroup 6 0x3c40fe801700420f3c22c843b055e029c08e850d0a3612f40b2811702f9047607580f103fa0abc05b8343016a023423587630c860554023830108b2533c056801700420f3c21d811d08ee048441a855b0f964834a2c8a970bf235fc8af412183ee28aa08ec0eb01e207f41578459299e02b421d81bf199623343bd873102ee0a2c53240a78a0e029a05fc3cf011a0abc7648a85220e052412740098b1e15fc07580bf19ba03c40fe80b5016e0234004804710d604748e483e51a3d04762c7857f01d602fc66e85d9001315fc07580f103fa005c010800904761d9412b82ae817f161c07580f103fa02d405b801700420f3c22c80bf04ba188411b85f30eca292c6bf817c817f15fc0a240a783be06fca30402d811a069a00bc121014e04740168301017e23dc04083cf011a005c11341218042029c3cf811d0caa00b405f94a908761164528810b0a52227c3e4879d08aa0c0447b80811942023416e81db048e12a41ec86091159029e22a80bf005a023447b830105ba04741628081014e00841e7947105fa0bec09083751bae46ecaec85d50b8d04860a09530823b00b49ce8304814f00b4010811d014e472463b8304814f008408e84590e82008408e879f068600b40968301079e023447b8a45058a0bec405921309025624053888a823b00b4096830100420f3c0468375017e23dc8e48a4505ba0b1408e8ad72b2202ea08ec02d017e472418088f70102291422c811d0caa471208ec1750db102fe01683010dee230c01685d9060900b622a802c814f51c48f2835b038a07642b5402d814e00841e780bf23b200b435695d904ba301412a811d09ee14e40968b91032504761f483eb0afe226a016c0bf23b200b41e7808d0242047437b812b08d6192c37694952b66003c6ab89b482570d7c1ba843b037e4764010814d06e6082c095411d805a048405f80a7011a19b41af843b037e05341ba808d023a061429c83e907d615fc007879b14d5061601083cf056a4342090c37506be02fc053802d00420f3c046850d28b62b5c37686c30dee095408e90d12402094c09040bf8042023405f866d08d6029c01686b7135a061428685210ae6064a0c2c02d06be10ec0df802105561bdc053818517822e7c5498a2d11b61ca43dd92e109c22f7441c8192830b00b41af843b037e029c01082ab023a1164a6786f70e5e0a043e487cb0f7648340c28a2313ae286c60b92e1034220e4514418588761164a67802d0e5e1f2c90687c90f761bc41af81bf014e0084155808d0d6e0b1432586f7079e061453e8a8925c22a3c33988392d1a04b4a3088e909b6190c54684fb073106160df811f11b6067426d8b99173613849968192823b1164a67843b01da058c39781bf0f962b6c52e89eb241a236a05fc0a700420f3c04691c103d2242c07f82570b0a158c05f825305aa13a205fc3cf00424704aec964d259a4ab41e58249041e13a2053c021079e023402380a71c1a029c046804700420f3c28680bf023a0ad48e0411d814e143405f808d008e0b7401083cf030a57644d6811d045a47020f4d13b22320ff4893411d811a011c01083cf2382023402382dd08b203ac07880b7016a044c5fe81e9140902fe0468047005a00841e7843b01f204b40a680ff23820a140df80eb01e202dc23481a106be57dcaec81130705029e8ec8021005a023402380bf255a029a05fc43b28b657642f5850d06be0fa40df85390299029e0468047005a0f3c08e850d014e4e04095853909ee03e4096814d172202fa095c45900420f3c046843b24220fac88a8261284a0d7c07f81bf029604aa08ec08d008e00841e786ad21a2242c12984a5002a04c2016c459005a08bc08e8ccb04860b0c0108459011a19b4155837308d6011c1e782cb1c7609ac1458a2a85970f3c04680eb01e21c5432d86b7058b04fc17242c3879e090c01091c1005a0b0ca1e8014858711541e7824300424704117802d08b2023415a964d15024b342ea856308b2052caeb42b584a60052121c22f023a00b41e78cfb045e116422a83e907d6090caeb811f14e908be0168021079e08bc07f942512164704868853908aa0faa155c37519a508be010802d011a19b41b9804708b2569c11783750a9108be22c95a7150202545158b9d15222f6c0ab851d26ae1ca43b487bb25864b841148614812b0aac55c8bb50e6a30d494187290ed21eec96192e104524a64603402d80420f3c22c812d0766153c22c81df025a0284010808d052e19b437b8dc3008e025412682470059025622c81df011a0a5c02380210cda1bdc6e1835f06ea0ecc09680a10c76025454894cf173a305c394879d17c2185cad380c908d60f3c21d94ad04ee4a641738bbf045e0f641fe88e9287a05e2117c42107524d1c634409588b2569c132868308760aac5278ab9176a14bc24a88db02ae1ac435a87290ed21e741a282290bbe4a642fd8c070fb21d4c11787d3012a108a155c6f3051629940b188e0852f04b407f81df852e077a148c319112909ae71d89f2845b242c25d4223879e470210ec613259908462fc8bea841733a495641e5a97a097c26c8d230786404a0e4c0b50c5504c607c814d017f0a140d0409d800600e4223809c8063111c0e4803107a6011c0288d57026100c605f809d22b20f4c763831f03ba410401885a103ae1d1438b83c5229a)) (q (ReplayFast.packedGroup 6 0xb6004802d00aa015c0ee8f8880af00241ce807101da010c04e843280ab052c13e4049804200240ee9062805b00241ce80710042036411895fb00ae4a541e29096802f023400480f6802b045481c4009802e0f3c22c843b01120024056890b0976202c06181a1050a2f2c5458a250f4a2f42004c009002a198432585d900a9005605f81ff0042023433683cf08b200b41e4804901021d7c00a806a8103023433680bf005a11648e494a9010202a2024c08d0cda02fc16e8089079e01240c7819f058a07f48e484bb101604c2024c0bf042e023433683c905ba580c06780eb01e2094c0248851092214b2067c00908aa1b5405f8217196e008404680170cda0f3c06a80090daa02fc10b8cb7005a1164a5480a981523282016c08d0cda02fc16e8089005a0f2426540bf811226941e480bf005a132a05fc021011a002400b86c50cda23dc22a86cd0a4e26941e7845900d6005406780d4817712ec0c940a784ae03fa044c089014e03ac0788113016a02dc0048627011a02ec0e69059042e1cb46aa81268177005c04480bb014e03ac07881fd08b202fc47b80150a86051205fc0090176029c07580f103fa023411381d1056502ee12580898012198400486d5014e02dc07580f1022602ec1c186c50c921114313871303fa1b3401083cf011a0b74044824903b6191c67d85f48113192432580890fe902ee00480a701e203ac32591ef03fa0cbc18280ff04ae029c07580f103fa002436a8017259a09dc1bb8765049213e2053c0090c4e1b5400b80212b96029c06487eb04ee32dc11b85c90b5a1662053c009014e192c33080bb00ab0c1400b8021079e023402a40bb8bb2029e0048459014e472465094a90caa02a614280da814f0084046866d002e0f3c22a80d4814b16242e1940680170ddc3b282ae8013002c22c8017079e008400480a9014a344405395cb011a05fc71d88e9017619b416682228177174c45085d904fa032411b84748153005c00584591a62150c05383cf0975029e0058009002e008422c8141014e11548ec880d04c1029e00580132b9a11640108009002e0f3c052c53f014a4b644d1400b801200841e787ff001616b40058009002e008440f825f0fd607241a685d3002e116437e84551099002e05d87270152029c2c4800b002e116405f8435048a16f48f985cf0df902fe05385c30042023405380bb01521c9c08e866d08d6162400580092b9652f40f284d905fe09141a980bf271504760048021079e047418290d0823b002c0468009297a316417e814103e609141a38a5904ae05ac13882ae817f203c12885448177029c004802104be098400b83770176331c9fc938b02322804005808d297a4e2c2c483cf011a02fc3cd800f07da0bbc0e940bf808e07ba05dc00b08aa0fa2053c00b00420024ae58599011a526400b83cf014e47f4393826106ee2d64aaa81410979029e005808d0012005c01083cf025a029c40f84ff0566011c09040a7825a0084ae5808d2932005c1e78459014e0984538837716b255540f080bb0342099408e40a78042572c2cc8149025a0234a4c8017079e1164123814d27961d9413282af014e02fc0d081df0a46149469389e2829b04b400b83cf08b219e411983592aaa078405d8395023905260469499002e00841808047022e091c05387650cf236841ac40a7825a005c22c843b014e0aba08bc26105ea0dda005c009002e116400581170e1e198c37e411780420f3c3ff400b801200841e787ff0016002401081170476097c0ec808d29321ebcae5814907ce4e2c50081190eb50526004858f0afe002c21a811704760234a4c87af264a0d7c010825f27f20f3c25f811d802e0f3c22c95890176068406183b3282e0a14a308a8b03662f2208bc0210012005c08b837704c1045e2c7857f001610d400b84590bda08f497a84970bb21bf2005c57f0012005c01083cf11de1e6c00583770ffe17cc130400b802200342c7857f0b0e02340049499297a08ec3d78471266e0aa2004c14d022e163c07880eb02920f9400b845900120ddc126857f08ea164c33e89b710a2002c08e851b04a6017a0a6c14d0293005c0048377049a03ac07881170b1e15fc23a85930cfa26dc428800b016a02dc3b18643069205246c3400b802e0ddc22c808d0a7e20340b281a907ca002caf541178012093400b837701d603c40fe83cf08b2023408b853f0a8620340b2839b0c860b1440283e4822f0024126801706ee023408e8117029a052402386b6829b02342354149802e00241bb80eb01e207f405a80b70ec6204c3219165119207b40a2c3cf025712fc090c36b0325047604681650736331c32182c51401045e8ff800904a603ac07881fd00420f3c21c906b05923832004c00901d603c40fe80b5002e00841e784590876045c08e82af024204ac0538bf52c9904ae05b808d028a056c095414583fe084c912831c82570abc1a180f101d6005c01083570a5a0b34124849122c639fc42883ab28e21f72090c53f23fe05f208ec11701d603c40fe801700420f3c22c811d002e1d94046816528f2061c73f864304924c1c11388fd02d9047629f91ff04e2383208bc34301d603c40fe80b5016e005c01083cf08b20234023846b0ec6190c08b876502ca14fc8ff843904ae06ec0b44117816e0d0c05a808d08d61d8c321830101d6) (q (ReplayFast.packedGroup 6 0xf1499093a30bb218b40298080810f00240438e3301220054013808d29be5124354836d1fe6383c126820a81230054013808d11fa4d04a244087811a0054013808711fa03b422495a6810f4a549e980a680bf16b42ed4025804a005401380910ab100be00a802700122d9409e8a3909ca068a012c015004e009414b844901f100960108015004e0234004802514721aa4a6f811f06da03fca12802f01124c8418d8053a84a009c25981c7025e017c3de840d07ea2362017c0090d5a4ebc6ff402580420054013802f076a00945dc80db16ca014c1b6844913b9014e00483c51bfd00be010808d00120f5cb62960d07421b1c2f5802f107247fa012c08d001203dc1da8015049a4a6450283c500ed0056046800901ee0054012804b004207340e0808d00120f1c98c92a30d8a55d407d84571a0e216c0628e311b3e0e02012c01503ba0054b358109078a07fc00a85b300a659ac04481cd0382023400492692aea03ec2e883c726324a8c25984ad10b61b1436182a3004a1d94005907b220a43fc184806a802b036400a81cf03820234004931925461b1404383ad01f6216c1ad83771ad1036600a81c1011a0024990833d0e390056b3580f1002a1ec40468457063e009c27183e2802b00543d8800910ea0c2c95286c52ad203aa00ac017001203d408d80f10aae023400a84470b560f141e392a106fe03fc10287b1082a0eaa00ac0f5001221d408d80f1004e02343d880ed153606542cd8619011a036400a40f5818603c4013808d087e089c12c40f1811a23f2075c08d00120be417e813f022203d206acbc7051e030a069cbc70012033c903828f01860e5c16784d503d5033e4d782e1065a24b205fc7fb1de501ae06780bf00d63a2c0048ecd05aa58c415740cf819e02fa035c0bf001201acb1880cf9cba0f3c22380cf1d8501ae06980d5017e0f2476284471d960abc10b8e9d03fe00241e78ec3227a12842cf839f0f021c043a4806a81ab1764069c1dd20b23b0c72e8447019f105c76540c9a4ae0024780845a817f02fc0648e8b019e08846d681dd1cba105c76140cf81a63adc06a80c91d16018406740d58bb252a2069cec70c3202fa067c447019e3b0c76584091d8d033e0648e8b00a6355c75b82af059a3b32064c0c91d863b1c22384091d9503262238ecb1d8e103476493af055e0b5476640bf888e3b2a018c39d006102ee89d82bf219102a6092812d0e6d0226004808d04a603da040c02701021aa43148a388103009c16d8a3880b70694512830716f1016697f849309563fda021c341256900c60218030808b01140ff8058808b011478b80831cca083c02cc05b008a3c5c95a849f1ee101160228089111e3c0c7b88d570022088422382d305823d3479782472b5a0aa41529381022d01162d68089008a39940408f2300b23dc44478f0300b60b641698f4d048e3ca4104826703c6129c3a740818112223c7818f7101020b0479740899ee202a40448f0281533cf47b8946b1cca016c18b89011e45020610a833a80b7020478b805b01a5020602d8f031ee20204044c2cd1e7902060a78f5680d747b473d84c104ca381a02dc0391e9a3dc402d82c71e79016e01c8f4d111e0b4478b40578162042a02ac8bb04be08e49f84001823e0d9c0004049891e12340504041803e081c10783411dae128c73b40339016121c2888294805b4a6c07f40278012023400b8027005a3a4c1298ec71dd6002415d8eb127f20b4c73e402d811a009c00b80091dd6075416a8e7d23ce2d5a013c02d0012009c02480330082000c046802101b20f5c02a8d1915ee169c4088de480ab00b40248033004e010402a808d00120ce447b8d3317bd01560248009011a00b41eb8033002e009c0208055016a30ac1879575016e15146998bdf00ae15c4303405780120234aba830f0a8a0ee44a8886680ab005c05b8489096a064a020ccef002d00ce0248027002e00240168003006602d401080550082487c1a0839f0f161d1c24290631a3212c410c948880ab0124016880b017501060138040809301240ff8027002e002401680030066008406c921f00aa01f471c871920c641943c584b12916573c6384055811a011c013800900aa054481a405580120084016921f011a011c16e81ff004e005c233810f02a22f7a024c027011a011c020c0091221009e00b824904a600240469575005a000c05b80210b5a355c024879b042e1764a56805502164724a8082f7028201040138a4505062812013c009024a009a02ac00901b244b4859907d0b3e099c02c93df090e317c096841e8093005c05b898c805b00b402a8009073a01c400b80390086012404e80310492165202ac009005a1ddc488802d011a1ddc16e80170bb20024aba80b7049249a42d983c5042e0154a569603156a21441e3846d1409015600b802d0492002404685d92aea0f1410b84cb295a28143bb801704a602340049575254a1b1401295b0809300241ce80390eee0c32016c009073a00b4024804300a90126004839d00e2008406c80491ff6052c1188e38809300241ce807101b21684ae395fb00b6052c1e28fe6805b005c004802d114e0234990839d00e203b402485f900aa015c0ee8d4c80af06b400480c9110e06ac07680ad13a60eac4f589f3289a20944f483b70f950156004839d00e200e404e816d0061) (ReplayFast.packedGroup 6 0x20445a88f99039901661ba9213073238ac06940039a32000c02c92b48193005412680c906ee086c2ec85d70666074c51882de819300540dd824d06ee086c2ec8333193a0a7c04c85d7109d02660a481eb038e0ae409f40418abe0f5a01dc223013201340bb80150376093409980ad04364e8c1e782730bb20f1401581eb027e00ec0508635038e0dd45a881b9028a54440d381728077047c0a44015849a04cc0a680150076088c1bf8099030209cc0b5403b82fe005404181bb0076094c1eb8033046214ec0c9403b849a05ac94c826503d2094c2238b6d02fe005404181bb029a0f5c02080270326155c25d85350efe032432c82391f0e00ec11e85f901da090c2ae904f11f205e2121c39f13b61e1c0a584ec847b41bc826901920b64d64348423983d20104223823901da4ad42fc918505aa3f8a11cc1e90082064c1eb820f2a9e4d1c56c94d88193020c0bf83d7037604cc0838335019105fe0dd8015078a0f242e08253049a05ac94c875102fe0dd411c823b8326202c909829484732d4471581a72a4105fe041844703d23dec0be8041032614d43bf80cb02fe083c0a58f8682ff03b40bf85f92bb6346416a91a48083111c2a780410bf203b2118c24d02d64a6401341818b56013494a88f926aa2454367863f1fe5005604181bb04a604cc00a823102ee060402683c5079e00aca2f817f01d906060268d13078a0f3c0158e470302069a118c1bb0255005612981bb002a04cc0a6844702ee0134118945b10ba05aa118c377256e146c5c08338802b06b402084bf032500260048350800b0054002422f801226c20dcc009037108b600483fe806b002401a4075801201d2111c0090d7902160048084843b00542da404f8012013a10ac015086108360048e0084170024203420980120da2102c009093507f600484d082bf00240af41f780120f420f9c0091fdd07c600a88988167002405941ef801252e20f6c0150b8d07ae004840083d300244a641e580121fba0f1c01522c9078600486de83bf002437f41db801258820e9c0091c0d0746004892e839f002443441cd801210ba0e4c00913a1071e00482ec838b0024b2541c3802a21ba0e0c009128106fe004898083770024b1841b3802a1c8a0d5c01516b106a60048268819f002406741a78012269a0d2c0091e9d068e00a89c883430054311419d802a22820cac0090a31061e00492d2830b00246f5417f801225620bec00906f905de00496b882db0054298416b801209fa0b4c00912d1056e004963682ab0024b15414d80124eca0a4c0091bed05160048974827f0024b08413d802a2182099c00919c902e600480b8826300248da41278012070a090c00912590476004893480530054014411b8012257208bc00912a50456004893a822700244ab41118012249a085c00912e503ee004897a81f300244b640f7801226a207ac009125503c6004899081d7002449c40db801226f206cc0091335035e0048960818b002449040b7801225c205ac009124502ae0048978814f00244994095801224da048c00912cd02360048942811300244a540878012247a040c009139901fe00489ce80db00244bb4065801224a2029c0091329011e0048998805f00244ce40278012116a012c009138900860048930802f00244cb40158e96002600a808d008e005419c8015065e005c05a80b7005e0d0c3b1864b004a00842238027011a00246d6825d0156014c17f80650282313c52a93d1055e01ac3cb88ce80a70054223802f002e36b412e8009011a4c8419780b505ce01b42e18015065e0b9c223802f002e36b412e80ab0cc60d0c32580b50042009c0b4826d0a8a26b42e988a1062221cc2a9851b081500be0298377005e00541978009011a005caba883f049a4c84044864b004a019417385c329b62d642d5808080cb00240469575002e008401382ff02820a7442895eb07721aa451c811f07f5014e0178009011a55d49908089002a0cbc325802500421bdc1ba806505fe050490980530266344c25c851480a7005c00a832f00120234aba802500ca0bfc0a080ad0042009c28686d90d360d5402983c50b5657ac431860b29be1aa451c8a372b4d014e04480411c56346a017c015065e002404680172aea20fc126932106be02d401080ad088e0c0401380d7255a52b494c829b0c1a0b9c0f894df0d5228e41ae8851023e0ddca2d850d146e025403f88a0804b06b401380ed0892008400b80ed015a2bb44f98a650de605ea010d66b0496005600a80270042009400b80b7016a014c0448249010e024407c80a701fe11dcadb8ccb0112073401080091bfe07742ec802e814f009c00485951bfe4424259840d220d02462248e352b85021e00a8027010e37844754087802a029c04380910a2d029e0138a390632537a048d2991b7d014e0298021002a009c04680092aea021c2ec8e531c7e219c224814101da084c1068e971cda102412b8e331d19021e2ac802680a7005c0128021002a009c046800900a6021c9908dfb1b36029c12e8dff23b2283c10e809113bd029e05a8015049a203414d80918282029a043c053002e02d405b8025011a0b743d880150bb202b401080091bf6366c286853f01022fec04383e10b8e29346b44087804e28e4a6f86a9069605ea040c08d00120f5a029c017004200540468009010e)))) (q (q (ReplayFast.packedGroup 6 0x2f8c2278a9525de1f2c3cc852b0dfa08440b380b108362e8402283d90cfe05949af8331004e07bc98480d1268102b60638beb005e2f9c0318be3089e2a5405687a5145d031e0318be3005e2f9c54a82871696031c06ec1652899031e5f386f1005e2e84a77873880c7018c5d08be7005e2a540b38beb0a6e02c4a7780c7179e14bc092812d1e0e0abc001804b0a9a03fa063ca9500c653bc5d08be7005e059c5f580b1035e031c1bd800717b228bc09c811f02e21ca406e80bd0aaa2f0a063c06303f62e82031c1650cfe2f9c0318beb0422010409f8331088e031c2848a0103ce1ea2063c02f152a02c429a8bcf0c7204947bb8737026646c2031c1650cfe114437c85372a1e031c03193810bfa17fc317811923b204f40f840e1873a0c9c0ca84e881ab2f0422080d8819b0aa48e581ca80f31c9c03c40c9884e2d8c29b80268033351c173801881730974025c0b90492012c12981bb0266053454380c9029207ac0dc811f09e1032605c8249009650f45ca40b981724164124804b0266085c86740b98376094c05c82af0292047c0f540b98096094c05c8765019a06fa05ac205072a0aba046c041032618dc050812500ba02260468a9305120222046c28d05160232015c02b021e0852059c2b7020902ae77780e11ee5015e02b8154813f007c04b409b85aa03fa04bc09b1d7a025c1e78eb88137025c75c84471d7e10ec1fb88dd02ee3aea04bc097088e3afa04bc097013606543854097873a025a04dc39d01363ae420b8e5b00960ff475d809f0171026e07f8e8905aa3b0204bc5f7222901d62238074810b17640004023817a008a041c675289a08cc0ae809b04ba012c05c40758dee05b43524059888e2ee202acc3b06c20db453f404180020612012c4df1de5008e21f816e8037097c01280548023071c31a813e801f0554042400d816a1394055400182d6006c00680110082003c00081e9066e05f2007c447043218342ea837680030034000801b0256064c25d804100b201d404b802307aa111c041825f1aae003c1f88e3b02f9025e29a8026810701042f1801080eb198c30992990a8a1b5c11b823325d1016600686630046006c00084471ede086427b80590c264a642a286d704661a0202cc44707e24764007846e8083003433080110002006c0958023088e1b64306861300b2097c6ab800f00ea064c0208d4a80eb003401184470002006c008812b0cc21b64309805904be355c007860d101601d486b8f6e80eb008c006844700220dd400d80011016484c243812b0cc2198c049858c80b3111c1ba812b048e2f4c11d80418a76009a008c0230036000400684470606098411b86631aae16b400880412bb2291c3378d3703660ac43b881928083003401180010606111c10f801b04c208cc0e0800b00ea01aa011c447004641640af4023803600040068447000637a40c984bb20b207dc4be401b81e600342238661111e008c9a09299046a061c00d4023801a198404180130002008c0c78127099a04a409693d307de23d40204023801a1984011401b80361faa011c88f0026111c1979431071e07e402c4001801a111c0ee80230002064c04b87eb0192082a04bc3cf16a10006000800d022e05f4328864b03ba111c2438123025a0fec2d583372366006c0f44001800200340ee84470fd60774027c00304150006076800d02fa07742238301294a057c0598115009e055c0b19357241a1dd44668113000211340a381528047008c1e280ed022e05d40be934709b6025a011c3c5022e008c0be934701a9045e197800c81df10fc07840d589b6036a04bcae9051e046a03ac14b02f9017608a80ec80330a941538019279d0036674817d001a09d413c82290466067c1898607022e03b41e5804f022a0354000828f2a6d00963ee826f0b45003602e9225001a210c325813b048e4a642d6806103ba51ac82c8447270e025c0f4837701de0a7c16b819d0baa05f462683370326009c25d8cfb00ea1174a6f94490d52038c145832309e6009204bc05d0276091c0bc405d888e05a412f817f0026060c02e801902e501762e1809723c201740c0418399d24d520bcc6f702f105fe0b4929902fe07420b4c237033a04ec126826d046e170c223858103421faa09dc447027607dc6628b7706ae46e46f786450026122c4a8413b888e4164a3581dd00c20984119852d02d204ec0c940ef8b9a03bc32286cb032d03be077847504f6060632586ca82ff1bec0bcc7fd19d206d413a4175a676035a0b9cce91729036e0b980530516036a0b9c289051a2f5a08ac115051e29720b4d21303ba12ea08bc16b0466020c08b88fd0bd2077407f95310409045e04188fd0bd2091c29640d5822a044c08b81570de606c41c48299067d025e139827703ea1b5404b40cb84662f1202cc25f0006097201fc385109e11e40ec8ab2807b08bc090403b807a00fc0db403381aa033a011c1e5034a48ca00ac1b9038e04fc0c18168800700540dd8253049a04cc056803b01920dd41af8447044a086c2ec800300460b7c199402396da176434181ff03d606e409f8c7b117a32b40118157007a104c2ef83c9031200cc3c2815b1a020a1c37584bf0a7624f45a340038bb2086c112837503fe111c49f9213000608340ba861c80070dd49098b6d25320e1472c80590196000c0729075034e) (q (ReplayFast.packedGroup 6 0x7ca00ac88d286206ac00a800f03b500be01285d90012006c1e785ab07a600a48e48097004201540fe8051048e04242874021873a094c01780e5004206ec02d40298b620872012c5ab004a0004300816a804b00042d583d30036002412385db049a111c1788107061615bc1a38052801302140148487088e0094131810900360f141e783d3006204bc25986ad27f200241a786ab035100c600d83d3004a0f3c02a800980ae00240224029804a111c5d240258096082a00dc447079e16ac1ce814f004a01c40428a330036098c0268d5f013a00d4018401b879e0094042814f078a0e7401c801b00c600a200dc39d004a0f3c01c8085029e0f1400d8029aa4208fc0e9401b8b5602145198025029e111c1e78029031e067c69b82730d8e03a4126804f05d2006a027c39d00725482014c04f0b560214519810103da0e141e78025078a0f4c032807304e609e4037824d0daa0ccc02282ff116e0a8401483a3074a037c06740738b560f140428a33009e040403281ed079e00942e883d3190a068c17f95550542205c1d1804d074a033c06f804480cb070c267404f8b560214519816b0bb616fc0458a33246900ae0d181e2804b053c027802500a2009409783cf078a16ac042814f088e097c6c884b305e600ac0d38d81041100961e983cf078a16ac0428a33029e0194223807308be10440124073888e097c1318073117a22dc03a80bf231e46a4149906e80eb562c03c807520a501e6107899280eb40547c7810320cd01ce223825f04c61864040807500f218d4039807f06ea0fe203cc0a1020a0af4208884880eb1864223825f1a8e0fe407b807323b210447b04073810218d403f800f034d0196281812f088e097c07280e31cc2183c733823f1a8e130c1fc81ce80c70f3c9b4405b82a2080a02ac09701fe052c355802080a716fc26480a4805f00bc186404781f60dbc07c4025804a3a0416a8e96805f00e448840238c0216b412f4017800205f40118017005e0104272828d008d00be5f380d900460c9451680730672027a00bc00100aa003c011802f00a6008c0f4828d01e21f9400b405380b61b2406c8a9317d22f045ee8be7016206bc37180bd062a05641ed87bf0f821f143f987210f1e1e8439980e70836108c9c882130d7e1a1c32f402f800210dc22980631bbe0194017805309ba0082032c44d008a02c45468a9509ba275a031c45300aa000422380230096018c11181c500ca26ec8ff406594323542031d6a30c2605aa02dc05b01a9015602a8007001e008c04481e90152064a02dc44d01dd015600080630046036c26e817c80472974020805b06520154576800f15e6044c0768437000e2b9457586690045016e0208ae709c627aa02ac05b0796015202dc05506be111c032807680ab016c223807700aa019608980ed04660a1c563405b81da010402a837514ba016c579405595b603b408986f10e722972024d09103363a62013c22b0175008602480eb023a023405386f1088e0154010802700ca052403c879701ea1814060811106ea020a032c065018a047404680a70892220c0434027829201940468027010e078403a811d014e20943e4876900aa0084995811125320d8c0c5408d801e0124075407580aa008404385130a3e029c00780ea80b718d433340558292012407580dd0222021c00781e1014e04742248529104a01543e5946f0241015600780a7088e021c1b9806502aa3eba024c06502fa01242ec80948093021c40a811c806708cc03b400f801e01d42af91d500b6023402a80ff006601d400783cf088e012437c880b0cca024c4748075088e14dc0248133033216bc23f405b8066023403a800f079e111c29b855f00921be436a880b0db615f4051813311d10156019800f00ea0f3c29b80490df2202c02a86d50cc21c7c32a833280ab01d429b800f079e00cc04684470df2023c1e786a70cde0f242bd4033801e01d4223808d0092016c05583cf06660154047865500650156223808d0092374c02a82ae81570f3c02c8661011f000c36c80c911d1016e046804901fe29149c3864b00b50236024820480ef02e41304075888e01d403b808d04360ce2046c07500ee1be4024812d066615a40c78ad70d4a516c17f8675011e28443b6803280ef1be456b86a50ce219bc9c381ed001e114c3d683cf11ee1192024c4470a761be4352866f1072003c23083cf0855003e5a880850092003c93486f90ada063c0968561006601dcac49521086e073203bc3c5099501260428b51001e49a437c856d031e04b42b0801f088e023436a95d9015a154426684050286000c02480cf00ee368c7fb4077889a01dc05540ada49e0e32046cb51001e1be42b0808d0b56211a046c08516a204b404691e323920ccc0a1408d96a2003c934812d0aa20214b53840502860ccc067825b08fa1b64175946d06ca113403bc637072e294a007c6f90ada06445a88561088e0234007805900060934674827700ed003e37c8447003e2d442b0808d009604b41eb85c1001e153c4058321040e56242048afc801f291400786a711a619c42eb91ff026d023609680c7011a2914b328339044202b2046c12d0bb20232063cb550a9e0c8424f84a308223bf2007c04b0186000c0078a45089a34cc72240ad9ede1c9c12f4063805e2f9c92d80ad018e2fac0178be700c6) (ReplayFast.packedGroup 5 0x32741164015800635347494003888e000c0068015003e0754107801d037625243078009082e118a00ec015003e083c7384003800607fc004801503aa08ac1598049256a111c24381352b56009a001c1ff002a07540018009003a063443d8013256a1d84ae684988007000c223800903aa2db40ff8015003e4ea40eb87450f12086c0108dfd1292037c01794932c0e42a2017c0151c3900860048015003e07540108463082e183a010c1ff088e00240108013005e105c95a8487252e2b12017c1d516da0054017873d01be104415f899f00720f248b4402f802a38a2010c003088e00540ea8021117a028415f80af1ded009e00a81d506e2009c20b8048803b005416880b2802b0024017801503aa0074018801f04b6083c035401d801a00bc223801503aa07fc00e8031821a1f6c181401d83aa2db400f803b04b600740eb806b055e28d43a2402f83aa00542238357198a061c1314025810a041a00ac141002a000c012401583aa0094017804303fe083c00a801f03aa08041df83fa805f00940ea844716da00bc01a803104360004239403590222ac406f80fc8063425416a8f96805f007c73b82d51dad0096012801f03aa010c10786c0804b0754202809b2679008616a8890803b07544d04019837601a200ac447003100360008015001a02440be8017063e077c0d69532802b005c14780ec801b05f4007801701da1bcc0d6805d02f60a4405880d6800f00540428b4b000e0b8c2718020800f00540428b4b001a003c5a68635169227fc26e8b43000e10dc00e4021802a27fa00ecb45003a2cfa00dc14b013d003600d800d0041006e010801501f22d24378801b06be0dd453787390049006e010802f004200545a68059003500865a380158042052400d8145001e071c00a813126da13743ba87e9051e011c271888905c602dc003810a802b01b400a8b73001e111c5b586f500620b8c01a805906e629dc1af842516d100d600a8b73001e006c5b54031941200545b9800f09c22daa00ac01514ed00be341800c802b282445a806c801b008400a800c804b29b40108b3b004a005459b8b3d13fa32f426e8b3509c62ccc00382e2804b0084007801b166d00862ec816a801b00345ba401b803600845a5801b804a29e400d8b70804b139450489d50037328444a4015802a003600d800c804313944ff401b803629e427289d4803706f422583b10f961fa400d80210f26282a010c5f90a561a5200dcb7109ca282200ac4e51419002601285d9005e0724004801b079e0f4c04b8021003600bc01285d90ba200241e283cf0b560f4c1ce805503fa014401c8247275e042400a9347055a))) (q (ReplayFast.packedGroup 4 0x1600080850016089c1598009009a016c0028043049e0d1c01c803d100a0332005c0010566021400488f7008200bc0168635032638ac0f440058566013402d824f008612ec01393a68003007c0008005111e0062002c0850002004c19c821b0bae05049e99425066600ac0b08377001e0072000c447000208840058cc500ee00242eb85d10bb2086c02d887b0666001405a800f0065001625d8f052aaa0014024400b8012111c00082210bae17442ec821b03fe016c199800b0076030c0228205049e012401883bb0c32034c00a403b897638acaaa805d0091002e004844700b6536464e803b045a015c0a5800f00ca002a01dc00900762db4a6c8c7b073e1e2c38c807d00f6039402383c92a4100060008338802f12ec7829531009e5552006c00d002e0c8c0be403d91ee009c8e4403381865374147803c800f00cc00340238046001a014c029000d000e00180e080cb032c003406384ca05aa01fc03f000d0046132801080bb099404c405b8006081a016c003005900161328004806f00dc003405984ca076a02bc26503a5015613281c880a3143c003404f8482001a026c00300cd01260808006808f000c807404584ca056a021c265029100e69978006806b000c817403180063e3a017c0032075009e0f380068043006c07f401d8666) (q (ReplayFast.packedGroup 3 0x1c0308001010a16b40068001010a001c084804b000a111c001807700124fe44a791c0800f00140018018800b00040428005021216b4001852d000e076400685d10a5a021400480ff0036005480b8017049d001e0008085088e009402f8063000e014a002c00300020d5a001c001010a001400980030b5a4894005800da3920154014400b848e16b44808001010a003402c800f0015003600980508017004485a82672101000e000808500060154006803d044d000e00080050012111c0018034800b00140258247001607640008085021216b400a803f006e08b40078376802b010c02a80208017021422380630045) (ReplayFast.packedGroup 0 0x1f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36253 : (runProg 6 (evenMask 217) (s36253,get4 s36253 0) p36253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h44 h76 h78 h86 h88 h90 h96 h100 h102 h108 h116 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,Z7161,(R u1 Z3 1)⟩,⟨(R u24 Z971 24),(R Z4958 u76 76),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1932 38),(R Z5829 u120 120),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6579,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z173,(R Z4328 u96 96),(R Z7342 u122 122),Z173⟩,⟨(R u24 Z1189 24),(R Z5134 u78 78),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2133,(R Z6027 u122 122),Z2133,Z2133⟩,⟨Z3175,Z6746,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z414 1),Z4686,Z7635,(R u1 Z414 1)⟩,⟨Z1394,Z5292,Z1394,Z1394⟩,⟨Z2339,Z6164,Z2339,Z2339⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),(R Z4835 u120 120),Z7764,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5607 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6422,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3632,Z7042,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4018,Z7217,(R u65 Z29 65)⟩,⟨(R u116 Z1011 116),(R Z5001 u76 76),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1998,(R Z5850 u120 120),Z1998,Z1998⟩,⟨(R u49 Z2921 49),Z6623,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4444,Z7379,(R u65 Z232 65)⟩,⟨Z1277,(R Z5172 u78 78),Z1277,Z1277⟩,⟨(R u44 Z2151 44),Z6064,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3219,Z6771,Z3219,Z3219⟩⟩,⟨⟨Z472,(R Z4734 u76 76),Z7660,Z472⟩,⟨(R u26 Z1410 26),(R Z5310 u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u38 Z2359 38),Z6198,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3395,Z6922,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z752 79),Z4876,Z7828,(R u79 Z752 79)⟩,⟨(R u100 Z1752 100),(R Z5661 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2548 49),Z6464,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3684,Z7070,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4078 u76 76) u96 96),Z7241,(R u65 Z62 65)⟩,⟨Z1064,(R Z5038 u76 76),Z1064,Z1064⟩,⟨(R u38 Z2034 38),Z5902,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3024 63),(R Z6670 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4532 u96 96),Z7567,(R u15 Z318 15)⟩,⟨(R u26 Z1298 26),(R (R Z5191 u78 78) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2189,(R Z6099 u122 122),Z2189,Z2189⟩,⟨(R u63 Z3247 63),(R Z6828 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4756 u78 78),Z7690,(R u79 Z556 79)⟩,⟨Z1469,(R Z5457 u96 96),Z1469,Z1469⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6231 u122 122),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3489,Z6978,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z793 79),Z4893,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,(R (R Z5729 u96 96) u120 120),Z1817,Z1817⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6508,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3738,Z7111,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4148 u78 78) u96 96),Z7274,(R u65 Z116 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5067 u78 78),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2104,Z5986,Z2104,Z2104⟩,⟨(R u116 Z3106 116),Z6722,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z366,Z4648,Z7595,Z366⟩,⟨Z1364,(R Z5255 u120 120),Z1364,Z1364⟩,⟨(R u44 Z2255 44),Z6131,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3264,Z6861,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),Z4780,(R Z7729 u122 122),(R u79 Z658 79)⟩,⟨(R u26 Z1501 26),Z5495,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2496,Z6298,Z2496,Z2496⟩,⟨Z3572,(R Z7008 u122 122),Z3572,Z3572⟩⟩,⟨⟨Z922,(R (R Z4919 u76 76) u78 78),Z922,Z922⟩,⟨Z1911,(R (R Z5747 u96 96) u120 120),Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6544,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3829,Z7133,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7172 u122 122),(R u1 Z12 1)⟩,⟨(R u24 Z976 24),(R (R Z4963 u76 76) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1936 38),Z5833,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2826 63),Z6595,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z180 100),Z4350,(R Z7352 u122 122),(R u100 Z180 100)⟩,⟨(R u24 Z1199 24),(R (R Z5140 u78 78) u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u44 Z2137 44),Z6032,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3196,Z6752,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z434 65),Z4696,Z7641,(R u65 Z434 65)⟩,⟨(R u26 Z1398 26),Z5297,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2345,Z6170,Z2345,Z2345⟩,⟨Z3325,Z6899,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),Z4842,Z7776,(R u15 Z735 15)⟩,⟨Z1629,Z5634,Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z6434,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3639,Z7046,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4028,Z7225,(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5007 u76 76) u96 96),Z1023,Z1023⟩,⟨Z2007,(R Z5857 u120 120),Z2007,Z2007⟩,⟨(R u113 Z2953 113),Z6630,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4460 u120 120),(R Z7397 u122 122),(R u65 Z239 65)⟩,⟨(R Z1285 u90 90),(R Z5176 u78 78),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2155,Z6071,Z2155,Z2155⟩,⟨(R Z3226 u122 122),(R Z6778 u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4740 u76 76) u96 96),Z7667,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1414,(R Z5432 u96 96),Z1414,Z1414⟩,⟨(R u38 Z2363 38),Z6206,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3451,Z6939,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z757 79),(R Z4880 u120 120),(R Z7842 u122 122),(R u79 Z757 79)⟩,⟨Z1765,Z5689,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6486,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3697,Z7095,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4098 u76 76),Z7250,(R u65 Z66 65)⟩,⟨(R u86 Z1108 86),(R (R Z5044 u76 76) u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u38 Z2044 38),Z5958,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3050 127),Z6695,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4542 u96 96) u120 120),Z7576,(R u79 Z334 79)⟩,⟨(R u26 Z1302 26),Z5215,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2236 u108 108),Z6106,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3251 127),Z6835,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z579,(R Z4764 u78 78),(R Z7696 u122 122),Z579⟩,⟨Z1479,(R (R Z5461 u96 96) u120 120),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6246,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3498,Z6983,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4899,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5733 u96 96),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u113 Z2635 113),Z6526,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3758,(R Z7117 u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4172 u78 78),(R Z7282 u122 122),(R u65 Z128 65)⟩,⟨(R u24 Z1135 24),(R Z5071 u78 78),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2110,Z5992,Z2110,Z2110⟩,⟨(R u63 Z3127 63),Z6729,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z380,Z4658,(R Z7604 u122 122),Z380⟩,⟨Z1370,(R Z5262 u96 96),Z1370,Z1370⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6136,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3268 63),Z6867,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z688,Z4800,(R Z7740 u122 122),Z688⟩,⟨(R u26 Z1507 26),(R Z5500 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2503 u108 108),Z6308,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3589,Z7014,Z3589,Z3589⟩⟩,⟨⟨Z949,(R Z4925 u76 76),Z949,Z949⟩,⟨(R Z1918 u102 102),(R (R Z5751 u96 96) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2733 113),Z6556,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3847,Z7143,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z7181,(R u65 Z21 65)⟩,⟨Z984,(R Z4983 u76 76),Z984,Z984⟩,⟨(R u38 Z1940 38),Z5839,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2850 127),Z6604,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4358 u120 120),Z7358,(R u1 Z200 1)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z5144 u78 78) u96 96),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2143,Z6050,Z2143,Z2143⟩,⟨Z3200,Z6756,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z446 65),(R Z4710 u120 120),Z7645,(R u65 Z446 65)⟩,⟨Z1402,Z5301,Z1402,Z1402⟩,⟨(R u38 Z2350 38),Z6184,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3352,Z6906,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R Z4851 u96 96),Z7799,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5643,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6447 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3647,(R Z7052 u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4038 u120 120),Z7229,(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),(R (R Z5011 u76 76) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2024,(R Z5861 u120 120),Z2024,Z2024⟩,⟨(R Z2961 u122 122),Z6647,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u38 Z262 38),Z4488,Z7423,(R u38 Z262 38)⟩,⟨(R u26 Z1290 26),(R (R Z5180 u78 78) u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2171,Z6079,Z2171,Z2171⟩,⟨(R u63 Z3232 63),Z6811,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4746 u76 76),Z7674,(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5447,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2367,Z6211,Z2367,Z2367⟩,⟨Z3456,Z6969,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z761 15),Z4885,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),(R Z5695 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2574 113),(R Z6491 u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3706,Z7100,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4108 u76 76),Z7258,(R u65 Z70 65)⟩,⟨(R u86 Z1112 86),(R Z5052 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2055 u36 36),Z5964,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3061 127),(R Z6711 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4552 u96 96),Z7584,(R u79 Z343 79)⟩,⟨(R u26 Z1306 26),Z5221,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2241,Z6118,Z2241,Z2241⟩,⟨(R u127 Z3255 127),Z6841,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4769,Z7708,(R u44 Z585 44)⟩,⟨Z1490,Z5483,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3506,Z6990,Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4903,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1857 100),(R Z5737 u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z6532 u122 122),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3762,Z7121,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,(R Z4188 u78 78),Z7305,Z141⟩,⟨Z1174,(R Z5094 u78 78),Z1174,Z1174⟩,⟨Z2116,Z6000,Z2116,Z2116⟩,⟨(R u127 Z3152 127),Z6735,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z394,Z4666,Z7614,Z394⟩,⟨Z1381,(R Z5266 u96 96),Z1381,Z1381⟩,⟨Z2317,Z6144,Z2317,Z2317⟩,⟨(R u63 Z3272 63),(R Z6880 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z692,Z4807,Z7746,Z692⟩,⟨Z1516,(R Z5506 u120 120),Z1516,Z1516⟩,⟨(R u49 Z2510 49),Z6402,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3613,(R Z7021 u122 122),Z3613,Z3613⟩⟩,⟨⟨Z960,(R Z4931 u76 76),Z960,Z960⟩,⟨Z1923,Z5819,Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6566 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3859,Z7148,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,Z7200,(R u65 Z25 65)⟩,⟨Z1004,(R Z4989 u76 76),Z1004,Z1004⟩,⟨(R u38 Z1944 38),Z5843,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u24 Z2875 24),Z6614,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z221 65),Z4366,Z7368,(R u65 Z221 65)⟩,⟨(R u26 Z1236 26),(R Z5166 u78 78),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 Z2147 44),Z6058,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3212,(R Z6763 u122 122),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z452 65),(R Z4722 u120 120),(R Z7651 u122 122),(R u65 Z452 65)⟩,⟨(R u26 Z1406 26),Z5306,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2355,Z6192,Z2355,Z2355⟩,⟨Z3359,Z6913,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),(R Z4855 u96 96),Z7813,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5657 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z6452,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3672,Z7062,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4052 u76 76) u78 78),Z7236,(R u1 Z42 1)⟩,⟨(R u86 Z1057 86),(R Z5032 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2029,(R Z5869 u120 120),Z2029,Z2029⟩,⟨(R u26 Z2984 26),Z6658,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4512,Z7446,(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1294 26),(R (R Z5187 u78 78) u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6094,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3237 63),Z6819,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4750 u76 76),(R Z7684 u122 122),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5451 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2380,Z6226,Z2380,Z2380⟩,⟨Z3463,Z6973,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z765 15),Z4889,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1798 100),(R Z5705 u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2608 49),Z6496,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3730,Z7107,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4120 u76 76),Z7268,(R u1 Z91 1)⟩,⟨(R u86 Z1122 86),(R Z5058 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u100 Z2074 100),Z5980,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3071,Z6718,Z3071,Z3071⟩⟩,⟨⟨Z353,Z4636,Z7589,Z353⟩,⟨Z1341,Z5246,Z1341,Z1341⟩,⟨(R u44 Z2248 44),Z6124,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3259 127),Z6854,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4776,Z7716,(R u15 Z622 15)⟩,⟨Z1496,Z5490,Z1496,Z1496⟩,⟨(R u44 Z2465 44),Z6288,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3524,Z6997,Z3524,Z3524⟩⟩,⟨⟨(R u86 Z902 86),(R (R Z4914 u76 76) u78 78),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1871,(R Z5741 u96 96),Z1871,Z1871⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6538,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3810,(R Z7127 u122 122),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4242 u120 120),(R Z7331 u122 122),(R Z164 u36 36)⟩,⟨(R Z1180 u88 88),(R Z5100 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2125,Z6015,Z2125,Z2125⟩,⟨(R u127 Z3163 127),Z6739,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4678,(R Z7629 u122 122),(R Z403 u88 88)⟩,⟨Z1389,Z5288,Z1389,Z1389⟩,⟨Z2327,Z6155,Z2327,Z2327⟩,⟨(R u127 Z3293 127),Z6889,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z696,Z4811,(R Z7753 u122 122),Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5601 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2522 49),Z6410,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3617,Z7037,Z3617,Z3617⟩⟩,⟨⟨Z966,(R Z4936 u76 76),Z966,Z966⟩,⟨(R u38 Z1928 38),(R Z5825 u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2767 38),Z6571,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3866,Z7154,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R Z7162 u122 122),(R u1 Z4 1)⟩,⟨Z972,(R Z4959 u76 76),Z972,Z972⟩,⟨(R u38 Z1933 38),Z5830,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2806,Z6586,Z2806,Z2806⟩⟩,⟨⟨(R u100 Z174 100),Z4340,Z7343,(R u100 Z174 100)⟩,⟨(R u24 Z1190 24),(R (R Z5135 u78 78) u120 120),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2134,(R Z6028 u122 122),Z2134,Z2134⟩,⟨Z3177,(R Z6747 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z415 1),Z4688,Z7636,(R u1 Z415 1)⟩,⟨(R u26 Z1395 26),Z5294,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2342,(R Z6166 u122 122),Z2342,Z2342⟩,⟨Z3320,Z6894,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),Z4836,(R Z7765 u122 122),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5627,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6423,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3633,Z7043,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4020,Z7218,(R u65 Z30 65)⟩,⟨(R u116 Z1012 116),(R (R Z5004 u76 76) u96 96),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2001,(R Z5851 u120 120),Z2001,Z2001⟩,⟨(R u49 Z2929 49),Z6624,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4454,Z7381,(R u65 Z233 65)⟩,⟨Z1280,(R Z5173 u78 78),Z1280,Z1280⟩,⟨(R u44 Z2152 44),Z6067,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3223,Z6772,Z3223,Z3223⟩⟩,⟨⟨(R u26 Z475 26),(R Z4736 u76 76),Z7663,(R u26 Z475 26)⟩,⟨Z1411,(R Z5311 u120 120),Z1411,Z1411⟩,⟨Z2360,Z6200,Z2360,Z2360⟩,⟨Z3417,Z6925,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z753 79),Z4877,(R Z7829 u122 122),(R u79 Z753 79)⟩,⟨(R u100 Z1753 100),(R Z5662 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2549 49),Z6466,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3686,Z7071,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4080 u76 76) u96 96),Z7244,(R u65 Z63 65)⟩,⟨Z1065,(R (R Z5039 u76 76) u120 120),Z1065,Z1065⟩,⟨Z2038,(R Z5951 u122 122),Z2038,Z2038⟩,⟨(R u63 Z3025 63),(R Z6671 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4536 u96 96),Z7568,(R u15 Z320 15)⟩,⟨(R u26 Z1299 26),Z5209,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 Z2191 44),(R Z6100 u122 122),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3248 127),Z6829,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4757 u78 78) u96 96),Z7691,(R u79 Z557 79)⟩,⟨Z1470,(R Z5458 u96 96),Z1470,Z1470⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6232 u122 122),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3493,Z6980,Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),Z4894,(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u100 Z1845 100),(R Z5730 u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6511,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3739,Z7112,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4160 u78 78),Z7276,(R u65 Z117 65)⟩,⟨(R (R u86 Z1128 86) u88 88),(R Z5068 u78 78),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2105,Z5988,Z2105,Z2105⟩,⟨(R u116 Z3115 116),Z6723,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u24 Z369 24),Z4650,(R Z7596 u122 122),(R u24 Z369 24)⟩,⟨Z1366,Z5256,Z1366,Z1366⟩,⟨(R u44 Z2258 44),Z6132,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3265 63),(R Z6862 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4781 u120 120),(R Z7732 u122 122),(R u79 Z659 79)⟩,⟨Z1503,(R Z5496 u120 120),Z1503,Z1503⟩,⟨Z2500,Z6300,Z2500,Z2500⟩,⟨Z3575,Z7009,Z3575,Z3575⟩⟩,⟨⟨Z938,(R (R Z4920 u76 76) u78 78),Z938,Z938⟩,⟨Z1912,(R Z5748 u96 96),Z1912,Z1912⟩,⟨(R u113 Z2727 113),Z6547,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3830,Z7135,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z7176,(R u1 Z18 1)⟩,⟨Z978,(R Z4964 u76 76),Z978,Z978⟩,⟨(R u38 Z1937 38),Z5834,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2846 127),(R Z6599 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z183 100),Z4352,Z7354,(R u100 Z183 100)⟩,⟨(R u24 Z1200 24),(R (R Z5141 u78 78) u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 Z2138 44),Z6034,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3197,Z6753,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z437 65),(R Z4700 u120 120),(R Z7642 u122 122),(R u65 Z437 65)⟩,⟨Z1399,Z5298,Z1399,Z1399⟩,⟨Z2347,Z6172,Z2347,Z2347⟩,⟨Z3327,(R Z6900 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),(R Z4846 u120 120),Z7778,(R u15 Z741 15)⟩,⟨Z1659,(R Z5635 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2532 113),Z6442,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3641,Z7047,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z4032,(R Z7226 u122 122),Z35⟩,⟨(R Z1044 u22 22),(R (R Z5008 u76 76) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2009,Z5858,Z2009,Z2009⟩,⟨(R u113 Z2955 113),Z6631,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,Z4464,Z7412,Z244⟩,⟨(R Z1286 u90 90),(R Z5177 u78 78),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2156,Z6072,Z2156,Z2156⟩,⟨Z3227,Z6791,Z3227,Z3227⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4743 u76 76),Z7669,(R (R Z507 u76 76) u78 78)⟩,⟨Z1419,(R Z5440 u120 120),Z1419,Z1419⟩,⟨Z2364,Z6207,Z2364,Z2364⟩,⟨Z3452,Z6959,Z3452,Z3452⟩⟩,⟨⟨Z758,Z4881,Z758,Z758⟩,⟨(R Z1786 u36 36),(R Z5690 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6487,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3699,Z7096,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4100 u76 76),Z7253,(R u65 Z67 65)⟩,⟨(R u86 Z1109 86),(R Z5045 u76 76),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u38 Z2045 38),Z5959,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3051 127),Z6696,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4544 u96 96) u120 120),(R Z7577 u122 122),(R u79 Z335 79)⟩,⟨(R u26 Z1303 26),Z5218,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2237 u108 108),Z6108,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3252 127),Z6837,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4765 u78 78) u120 120),Z7697,(R u44 Z580 44)⟩,⟨Z1480,(R Z5462 u96 96),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6248,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3500,Z6984,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4900,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1851 100),(R Z5734 u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2636 113),Z6528,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3759,Z7118,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4176 u78 78),Z7288,(R u65 Z129 65)⟩,⟨Z1167,(R Z5072 u78 78),Z1167,Z1167⟩,⟨Z2112,Z5995,Z2112,Z2112⟩,⟨(R u63 Z3128 63),(R Z6730 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z383,Z4660,Z7610,Z383⟩,⟨Z1371,(R Z5263 u96 96),Z1371,Z1371⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6139,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3269 63),(R Z6868 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,Z4801,Z7741,Z689⟩,⟨Z1510,(R Z5503 u120 120),Z1510,Z1510⟩,⟨Z2504,Z6310,Z2504,Z2504⟩,⟨Z3591,(R Z7015 u122 122),Z3591,Z3591⟩⟩,⟨⟨Z950,(R (R Z4926 u76 76) u96 96),Z950,Z950⟩,⟨(R Z1919 u102 102),(R Z5752 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),Z6562,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3848,(R Z7144 u122 122),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3976 u76 76),Z7184,(R u65 Z22 65)⟩,⟨(R u24 Z987 24),(R Z4984 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z1941 38),(R Z5840 u120 120),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2852 127),Z6606,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4360 u120 120),Z7360,(R u1 Z201 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R (R Z5145 u78 78) u96 96) u120 120),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2144,Z6052,Z2144,Z2144⟩,⟨Z3201,Z6757,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z447 65),(R Z4712 u120 120),Z7646,(R u65 Z447 65)⟩,⟨Z1403,Z5302,Z1403,Z1403⟩,⟨Z2352,Z6186,Z2352,Z2352⟩,⟨Z3353,Z6907,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z745 79),(R Z4852 u96 96),Z7801,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5650 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6448 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3649,Z7056,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4040 u120 120),Z7230,(R u1 Z39 1)⟩,⟨(R u86 Z1051 86),(R Z5029 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2025,Z5862,Z2025,Z2025⟩,⟨Z2977,Z6648,Z2977,Z2977⟩⟩,⟨⟨(R Z268 u22 22),Z4498,Z7427,(R Z268 u22 22)⟩,⟨(R u26 Z1291 26),(R Z5183 u78 78),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2180,Z6086,Z2180,Z2180⟩,⟨(R u63 Z3233 63),Z6816,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4747 u76 76),Z7676,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5448,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2368 38),Z6212,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3458,(R Z6970 u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z762 15),(R Z4886 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1791,Z5697,Z1791,Z1791⟩,⟨(R u113 Z2577 113),(R Z6492 u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3725,Z7101,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4112 u76 76) u120 120),Z7263,(R u65 Z71 65)⟩,⟨(R u86 Z1119 86),(R (R Z5054 u76 76) u120 120),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u100 Z2061 100),Z5967,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3062 127),(R Z6712 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4624,Z7586,(R u79 Z344 79)⟩,⟨(R u26 Z1307 26),(R Z5236 u96 96),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u44 Z2243 44),Z6120,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3256 127),Z6844,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z586,Z4771,Z7710,Z586⟩,⟨Z1491,(R Z5485 u120 120),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6260,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3517,(R Z6991 u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4904 u76 76) u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5738 u96 96),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6534,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3763,Z7122,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z158,Z4194,Z7321,Z158⟩,⟨(R Z1176 u88 88),(R Z5095 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2119,Z6003,Z2119,Z2119⟩,⟨(R u127 Z3153 127),Z6736,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4668,Z7616,(R Z400 u88 88)⟩,⟨Z1382,(R Z5267 u96 96),Z1382,Z1382⟩,⟨Z2318,Z6146,Z2318,Z2318⟩,⟨(R u63 Z3273 63),(R Z6883 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z693,Z4808,(R Z7747 u122 122),Z693⟩,⟨(R u26 Z1519 26),(R Z5507 u120 120),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2511 49),Z6404,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3614,(R Z7026 u122 122),Z3614,Z3614⟩⟩,⟨⟨Z961,(R Z4933 u76 76),Z961,Z961⟩,⟨(R u38 Z1925 38),(R Z5820 u120 120),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2745 113),(R Z6567 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3860,Z7150,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R Z7201 u122 122),(R u65 Z26 65)⟩,⟨(R u116 Z1005 116),(R (R Z4991 u76 76) u96 96),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u38 Z1948 38),(R Z5847 u120 120),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2880 u52 52),Z6615,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z225 65),Z4368,Z7370,(R u65 Z225 65)⟩,⟨(R u26 Z1238 26),(R Z5167 u78 78),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u44 Z2148 44),Z6060,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3213,Z6767,Z3213,Z3213⟩⟩,⟨⟨Z455,(R Z4724 u120 120),Z7653,Z455⟩,⟨(R u26 Z1407 26),(R Z5307 u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u38 Z2356 38),Z6194,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3372,Z6915,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4856 u96 96) u120 120),(R Z7817 u122 122),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5658 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z6454,Z2541,Z2541⟩,⟨Z3675,Z7066,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4062 u76 76),(R Z7237 u122 122),(R u1 Z43 1)⟩,⟨(R u86 Z1058 86),(R (R Z5033 u76 76) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2030,(R Z5870 u120 120),Z2030,Z2030⟩,⟨(R u26 Z2985 26),Z6659,(R u26 Z2985 26),(R u26 Z2985 26)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4524 u96 96),Z7451,(R u15 Z308 15)⟩,⟨(R u26 Z1295 26),(R Z5188 u78 78),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6095,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3238 63),Z6821,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4751 u78 78),(R Z7687 u122 122),(R u79 Z550 79)⟩,⟨Z1447,Z5452,Z1447,Z1447⟩,⟨Z2386,Z6227,Z2386,Z2386⟩,⟨Z3465,Z6974,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z766 15),Z4890,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1799 100),(R Z5725 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2610 49),Z6500,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3733,Z7108,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4130 u78 78),Z7270,(R u1 Z92 1)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5061 u78 78),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5982,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u44 Z3083 44),Z6719,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4638 u120 120),Z7590,(R u24 Z356 24)⟩,⟨Z1343,(R Z5247 u96 96),Z1343,Z1343⟩,⟨(R u44 Z2249 44),Z6126,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3260 127),(R Z6855 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4777,(R Z7717 u122 122),(R u15 Z634 15)⟩,⟨Z1497,(R Z5491 u120 120),Z1497,Z1497⟩,⟨Z2478,(R Z6290 u122 122),Z2478,Z2478⟩,⟨Z3545,Z6999,Z3545,Z3545⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z4915 u76 76) u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u38 Z1873 38),(R Z5743 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R u116 Z2695 116) u120 120),Z6539,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3813,Z7129,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4320,Z7332,(R Z165 u36 36)⟩,⟨Z1181,(R Z5101 u78 78),Z1181,Z1181⟩,⟨Z2128,Z6016,Z2128,Z2128⟩,⟨(R u127 Z3164 127),Z6740,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4680,(R Z7632 u122 122),(R Z404 u88 88)⟩,⟨Z1390,(R Z5289 u120 120),Z1390,Z1390⟩,⟨Z2328,Z6156,Z2328,Z2328⟩,⟨(R u127 Z3296 127),Z6890,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z697,Z4812,Z7755,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z6411,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,Z7038,Z3618,Z3618⟩⟩,⟨⟨Z967,(R Z4953 u76 76),Z967,Z967⟩,⟨(R u38 Z1929 38),Z5826,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2775 u22 22),Z6572,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3868,Z7156,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,Z7168,(R u1 Z8 1)⟩,⟨Z973,(R Z4960 u76 76),Z973,Z973⟩,⟨(R u38 Z1934 38),Z5831,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2814 63),Z6587,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z177 100),Z4344,Z7346,(R u100 Z177 100)⟩,⟨(R u24 Z1191 24),(R Z5136 u78 78),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2135,Z6030,Z2135,Z2135⟩,⟨Z3194,Z6748,Z3194,Z3194⟩⟩,⟨⟨(R u1 Z424 1),Z4692,Z7637,(R u1 Z424 1)⟩,⟨(R u26 Z1396 26),(R Z5295 u120 120),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2343,(R Z6167 u122 122),Z2343,Z2343⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z732 15),Z4837,(R Z7768 u122 122),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5628,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6426,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3635,Z7044,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4022,Z7220,(R u65 Z31 65)⟩,⟨(R u116 Z1016 116),(R (R Z5005 u76 76) u96 96),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2004,Z5853,Z2004,Z2004⟩,⟨(R u49 Z2932 49),(R Z6627 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4456,(R Z7382 u122 122),(R u65 Z237 65)⟩,⟨(R Z1282 u90 90),(R Z5174 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2153,Z6069,Z2153,Z2153⟩,⟨(R Z3224 u122 122),Z6775,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4738 u76 76),Z7665,(R u26 Z478 26)⟩,⟨Z1412,Z5312,Z1412,Z1412⟩,⟨Z2361,Z6202,Z2361,Z2361⟩,⟨Z3420,Z6930,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),Z4878,(R Z7832 u122 122),(R u79 Z754 79)⟩,⟨(R u100 Z1754 100),Z5681,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2550 49),Z6467,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3688,Z7080,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4092 u76 76),(R Z7247 u122 122),(R u65 Z64 65)⟩,⟨Z1075,(R Z5040 u76 76),Z1075,Z1075⟩,⟨Z2039,Z5954,Z2039,Z2039⟩,⟨(R u127 Z3045 127),(R Z6672 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4538 u96 96),Z7571,(R u79 Z328 79)⟩,⟨(R u26 Z1300 26),Z5210,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2229,Z6102,Z2229,Z2229⟩,⟨(R u127 Z3249 127),Z6830,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4761 u78 78),Z7693,(R Z562 u76 76)⟩,⟨Z1471,(R Z5459 u96 96),Z1471,Z1471⟩,⟨Z2401,Z6242,Z2401,Z2401⟩,⟨Z3495,(R Z6981 u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4895 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5731 u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2632 113),Z6512,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3741,Z7114,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4164 u78 78),(R Z7277 u122 122),(R u65 Z126 65)⟩,⟨Z1129,(R Z5069 u78 78),Z1129,Z1129⟩,⟨Z2107,Z5990,Z2107,Z2107⟩,⟨(R (R Z3120 u108 108) u122 122),Z6724,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u24 Z372 24),Z4652,Z7598,(R u24 Z372 24)⟩,⟨Z1367,(R Z5260 u96 96),Z1367,Z1367⟩,⟨(R u44 Z2261 44),Z6134,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3266 63),Z6863,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4782,Z7733,(R u79 Z660 79)⟩,⟨Z1504,Z5497,Z1504,Z1504⟩,⟨(R Z2501 u108 108),Z6302,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3578,Z7010,Z3578,Z3578⟩⟩,⟨⟨Z940,(R Z4922 u76 76),Z940,Z940⟩,⟨Z1913,(R Z5749 u96 96),Z1913,Z1913⟩,⟨(R u113 Z2731 113),Z6548,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3831,(R Z7136 u122 122),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,Z7178,(R u65 Z19 65)⟩,⟨(R u24 Z981 24),(R Z4965 u76 76),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1938 38),(R Z5835 u120 120),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2847 127),(R Z6600 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z186 100),Z4354,Z7355,(R u100 Z186 100)⟩,⟨(R u24 Z1201 24),(R (R Z5142 u78 78) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 Z2139 44),Z6036,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3198,Z6754,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z440 65),Z4704,Z7643,(R u65 Z440 65)⟩,⟨Z1400,Z5299,Z1400,Z1400⟩,⟨Z2348,Z6174,Z2348,Z2348⟩,⟨Z3328,Z6904,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),Z4847,(R Z7781 u122 122),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5636,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2533 113),Z6444,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3642,Z7049,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4034,Z7227,(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z5009 u76 76) u96 96) u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2015,Z5859,Z2015,Z2015⟩,⟨(R u113 Z2956 113),Z6639,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,(R Z4470 u96 96),Z7413,Z247⟩,⟨Z1287,(R Z5178 u78 78),Z1287,Z1287⟩,⟨Z2167,Z6075,Z2167,Z2167⟩,⟨(R Z3228 u122 122),Z6806,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4744 u76 76),Z7671,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1429,Z5441,Z1429,Z1429⟩,⟨(R u38 Z2365 38),Z6208,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3454,Z6961,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z759 15),Z4882,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1787 u36 36),Z5692,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6488,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3703,Z7097,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4104 u76 76),Z7255,(R u65 Z68 65)⟩,⟨(R u86 Z1110 86),(R (R Z5048 u76 76) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u38 Z2046 38),Z5960,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3056 127),(R Z6699 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4546 u96 96),Z7578,(R u79 Z340 79)⟩,⟨(R u26 Z1304 26),(R Z5219 u120 120),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2238 u108 108),Z6110,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3253 127),(R Z6838 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4766 u78 78),Z7698,(R u44 Z581 44)⟩,⟨Z1482,(R Z5463 u96 96),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6252,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3501,Z6985,Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4901 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5735 u96 96) u120 120),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z6530 u122 122),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3760,Z7119,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4180 u78 78) u120 120),(R Z7289 u122 122),(R u65 Z130 65)⟩,⟨Z1168,(R Z5090 u78 78),Z1168,Z1168⟩,⟨Z2113,Z5996,Z2113,Z2113⟩,⟨(R u63 Z3140 63),Z6731,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z390,(R Z4662 u120 120),(R Z7611 u122 122),Z390⟩,⟨Z1375,(R Z5264 u96 96),Z1375,Z1375⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6140,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u63 Z3270 63),Z6872,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z690,(R Z4802 u96 96),Z7742,Z690⟩,⟨(R u26 Z1512 26),Z5504,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2505 u108 108),Z6311,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3593,Z7018,Z3593,Z3593⟩⟩,⟨⟨Z951,(R Z4929 u76 76),Z951,Z951⟩,⟨(R Z1920 u102 102),Z5817,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),Z6563,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3854,Z7145,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3980 u78 78),Z7186,(R u65 Z23 65)⟩,⟨Z998,(R Z4987 u76 76),Z998,Z998⟩,⟨(R u38 Z1942 38),Z5841,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2855 u120 120),Z6607,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4362,(R Z7361 u122 122),(R u1 Z206 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R (R Z5146 u78 78) u96 96),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2145,Z6054,Z2145,Z2145⟩,⟨Z3203,Z6760,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z449 65),Z4714,Z7648,(R u65 Z449 65)⟩,⟨Z1404,Z5303,Z1404,Z1404⟩,⟨(R u38 Z2353 38),Z6188,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3355,Z6909,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z746 79),(R Z4853 u96 96),(R Z7802 u122 122),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5655 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),Z6450,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3651,Z7057,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4044,Z7231,(R u1 Z40 1)⟩,⟨(R u86 Z1052 86),(R Z5030 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2027,(R Z5863 u120 120),Z2027,Z2027⟩,⟨(R u26 Z2978 26),(R Z6651 u122 122),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u86 Z276 86),Z4500,(R Z7433 u122 122),(R u86 Z276 86)⟩,⟨(R u26 Z1292 26),(R (R Z5184 u78 78) u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6087,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3234 63),(R Z6817 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z512,(R (R Z4748 u76 76) u120 120),(R Z7677 u122 122),Z512⟩,⟨(R (R Z1444 u76 76) u90 90),Z5449,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2375,Z6218,Z2375,Z2375⟩,⟨Z3460,Z6971,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),Z4887,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1796 100),(R Z5702 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2594,Z6494,Z2594,Z2594⟩,⟨Z3726,Z7105,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z87,(R Z4114 u76 76),(R Z7264 u122 122),Z87⟩,⟨(R u86 Z1120 86),(R (R Z5055 u76 76) u120 120),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u100 Z2063 100),Z5968,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3063 127),Z6713,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4628,(R Z7587 u122 122),(R u79 Z346 79)⟩,⟨(R u26 Z1308 26),(R Z5244 u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u44 Z2245 44),Z6122,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3257 127),Z6846,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4772,(R Z7711 u122 122),Z618⟩,⟨Z1494,Z5486,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6272,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3519,Z6993,Z3519,Z3519⟩⟩,⟨⟨Z864,(R (R Z4906 u76 76) u78 78),Z864,Z864⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5739 u96 96),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2688 116),Z6535,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3764,Z7124,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z162,(R Z4210 u96 96),Z7322,Z162⟩,⟨(R Z1177 u88 88),(R Z5098 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2121,Z6007,Z2121,Z2121⟩,⟨(R u127 Z3154 127),Z6737,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z401,Z4672,(R Z7617 u122 122),Z401⟩,⟨Z1387,Z5285,Z1387,Z1387⟩,⟨Z2319,Z6147,Z2319,Z2319⟩,⟨(R u63 Z3274 63),Z6884,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z694,Z4809,Z7750,Z694⟩,⟨(R u86 Z1535 86),Z5508,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2514 49),Z6406,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3615,Z7032,Z3615,Z3615⟩⟩,⟨⟨Z964,(R (R Z4934 u76 76) u120 120),Z964,Z964⟩,⟨(R u38 Z1926 38),Z5823,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2750,(R Z6568 u122 122),Z2750,Z2750⟩,⟨Z3861,(R Z7151 u122 122),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4006 u96 96),Z7215,(R u65 Z27 65)⟩,⟨(R u116 Z1006 116),(R (R Z4999 u76 76) u120 120),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1977,Z5848,Z1977,Z1977⟩,⟨Z2912,Z6616,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),(R Z4426 u96 96),Z7375,(R u65 Z226 65)⟩,⟨Z1273,(R Z5168 u78 78),Z1273,Z1273⟩,⟨(R u44 Z2149 44),Z6062,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3217,Z6768,Z3217,Z3217⟩⟩,⟨⟨Z459,Z4732,Z7658,Z459⟩,⟨(R u26 Z1408 26),Z5308,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u38 Z2357 38),Z6195,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3375,(R Z6916 u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z750 79),(R Z4857 u96 96),Z7819,(R u79 Z750 79)⟩,⟨Z1712,(R Z5659 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2546 49),Z6455,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3680,(R Z7067 u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4072 u76 76),Z7238,(R u1 Z44 1)⟩,⟨(R u86 Z1059 86),(R Z5034 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u38 Z2032 38),(R Z5872 u120 120),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2986,Z6660,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z309 15),(R Z4528 u96 96),(R Z7452 u122 122),(R u15 Z309 15)⟩,⟨(R u26 Z1296 26),(R Z5189 u78 78),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2187 u122 122),Z6096,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3239 63),Z6822,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4753 u78 78),Z7688,(R u79 Z551 79)⟩,⟨Z1452,Z5453,Z1452,Z1452⟩,⟨(R (R Z2396 u78 78) u102 102),Z6228,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3467,Z6975,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z767 15),(R Z4891 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1800 100),(R Z5727 u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6504,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3735,Z7109,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4142 u78 78),(R Z7271 u122 122),(R u1 Z104 1)⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R Z5062 u78 78) u96 96),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2083,Z5983,Z2083,Z2083⟩,⟨(R u44 Z3087 44),Z6720,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4640 u120 120),Z7591,(R u24 Z359 24)⟩,⟨Z1362,Z5251,Z1362,Z1362⟩,⟨(R u44 Z2252 44),Z6128,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3261 127),Z6856,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4778,(R Z7722 u122 122),(R u79 Z656 79)⟩,⟨Z1499,Z5492,Z1499,Z1499⟩,⟨Z2494,(R Z6291 u122 122),Z2494,Z2494⟩,⟨Z3547,(R Z7000 u122 122),Z3547,Z3547⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4917 u76 76) u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1886,(R (R Z5744 u96 96) u120 120),Z1886,Z1886⟩,⟨Z2700,Z6540,Z2700,Z2700⟩,⟨Z3823,Z7130,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4322,Z7336,(R Z166 u36 36)⟩,⟨(R u24 Z1187 24),(R (R Z5127 u78 78) u96 96),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2130,Z6023,Z2130,Z2130⟩,⟨(R u127 Z3165 127),Z6741,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4682 u120 120),Z7633,(R Z405 u88 88)⟩,⟨Z1392,Z5290,Z1392,Z1392⟩,⟨Z2329,Z6162,Z2329,Z2329⟩,⟨(R (R Z3316 u96 96) u120 120),Z6891,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4827 u96 96),Z7757,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5605 u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6412,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3619,Z7040,Z3619,Z3619⟩⟩,⟨⟨Z969,(R Z4954 u76 76),Z969,Z969⟩,⟨(R u38 Z1930 38),Z5827,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u86 Z2788 86),Z6574,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3873,(R Z7157 u122 122),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R Z7169 u122 122),(R u1 Z9 1)⟩,⟨(R u24 Z975 24),(R Z4962 u76 76),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1935 38),(R Z5832 u120 120),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2815 63),Z6588,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z179,Z4348,Z7351,Z179⟩,⟨(R u24 Z1192 24),(R Z5137 u78 78),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2136,Z6031,Z2136,Z2136⟩,⟨Z3195,Z6751,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z426 1),Z4694,Z7639,(R u1 Z426 1)⟩,⟨(R u26 Z1397 26),Z5296,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2344,(R Z6168 u122 122),Z2344,Z2344⟩,⟨Z3324,Z6897,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),(R Z4838 u96 96),Z7774,(R u15 Z734 15)⟩,⟨(R u24 Z1617 24),Z5630,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2530 113),Z6428,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3637,Z7045,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4024,Z7223,(R u65 Z32 65)⟩,⟨(R Z1017 u88 88),(R (R Z5006 u76 76) u96 96),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2006,(R Z5854 u120 120),Z2006,Z2006⟩,⟨(R u113 Z2952 113),(R Z6628 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4458 u120 120),(R Z7387 u122 122),(R u65 Z238 65)⟩,⟨(R Z1283 u90 90),(R (R Z5175 u78 78) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2154,Z6070,Z2154,Z2154⟩,⟨(R Z3225 u122 122),Z6777,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z481,(R Z4739 u76 76),(R Z7666 u122 122),Z481⟩,⟨Z1413,Z5431,Z1413,Z1413⟩,⟨(R u38 Z2362 38),Z6204,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3434,Z6934,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z755 79),Z4879,(R Z7839 u122 122),(R u79 Z755 79)⟩,⟨(R Z1763 u102 102),Z5683,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2551 49),Z6472,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3690,(R Z7081 u122 122),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4096 u76 76),Z7249,(R u65 Z65 65)⟩,⟨(R u86 Z1107 86),(R Z5043 u76 76),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2040,Z5955,Z2040,Z2040⟩,⟨(R u127 Z3049 127),Z6694,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4540 u96 96),Z7574,(R u79 Z331 79)⟩,⟨(R u26 Z1301 26),(R Z5211 u96 96),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2230,Z6104,Z2230,Z2230⟩,⟨(R u127 Z3250 127),Z6832,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4762 u78 78),Z7695,(R u44 Z574 44)⟩,⟨Z1478,(R Z5460 u96 96),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6244,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3496,Z6982,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4898 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1848 100),(R Z5732 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2633 113),Z6518,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3756,Z7116,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4168 u78 78),Z7281,(R u65 Z127 65)⟩,⟨(R u24 Z1130 24),(R (R Z5070 u78 78) u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2108,Z5991,Z2108,Z2108⟩,⟨Z3124,Z6725,Z3124,Z3124⟩⟩,⟨⟨Z375,Z4656,Z7603,Z375⟩,⟨Z1369,(R Z5261 u96 96),Z1369,Z1369⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6135,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3267 63),Z6865,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4783,Z7734,(R Z669 u78 78)⟩,⟨(R u26 Z1506 26),Z5499,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2502 u108 108),Z6304,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3585,Z7012,Z3585,Z3585⟩⟩,⟨⟨Z948,(R Z4924 u76 76),Z948,Z948⟩,⟨Z1917,(R (R Z5750 u96 96) u120 120),Z1917,Z1917⟩,⟨(R u113 Z2732 113),Z6555,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3842,Z7138,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,Z7179,(R u65 Z20 65)⟩,⟨(R u24 Z982 24),(R (R Z4980 u76 76) u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1939 38),(R Z5836 u120 120),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2849 127),Z6603,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z188 u76 76),Z4356,Z7356,(R Z188 u76 76)⟩,⟨(R u24 Z1202 24),(R (R Z5143 u78 78) u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2140 44),Z6040,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3199,Z6755,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z441 65),Z4708,Z7644,(R u65 Z441 65)⟩,⟨Z1401,(R Z5300 u120 120),Z1401,Z1401⟩,⟨Z2349,Z6182,Z2349,Z2349⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),Z4848,(R Z7796 u122 122),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5639,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6446 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3644,Z7051,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4036,Z7228,(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R Z5010 u76 76) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,(R Z5860 u120 120),Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z6640,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z249,(R Z4472 u96 96),(R Z7422 u122 122),Z249⟩,⟨(R u26 Z1289 26),(R Z5179 u78 78),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2169,Z6076,Z2169,Z2169⟩,⟨(R Z3229 u122 122),Z6808,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4745 u76 76),(R Z7672 u122 122),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5443 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2366 38),Z6210,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3455,Z6964,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z760 15),Z4883,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),Z5694,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2573 113),(R Z6490 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3704,Z7098,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4106 u76 76),(R Z7256 u122 122),(R u65 Z69 65)⟩,⟨(R u86 Z1111 86),(R (R Z5051 u76 76) u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2050,Z5962,Z2050,Z2050⟩,⟨(R u127 Z3057 127),(R Z6710 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4548 u96 96),Z7581,(R u79 Z341 79)⟩,⟨(R u26 Z1305 26),Z5220,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2240 u108 108),Z6112,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3254 127),Z6840,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4767 u78 78),Z7706,(R u44 Z583 44)⟩,⟨Z1483,Z5481,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6255,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3505,Z6986,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4902 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5736 u96 96),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2682 116),(R Z6531 u122 122),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3761,Z7120,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z139,(R Z4184 u78 78),(R Z7292 u122 122),Z139⟩,⟨Z1171,(R (R Z5091 u78 78) u96 96),Z1171,Z1171⟩,⟨Z2115,Z5999,Z2115,Z2115⟩,⟨(R u127 Z3151 127),Z6732,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z392,(R Z4664 u120 120),Z7612,Z392⟩,⟨Z1376,(R (R Z5265 u96 96) u120 120),Z1376,Z1376⟩,⟨Z2295,Z6143,Z2295,Z2295⟩,⟨(R u63 Z3271 63),(R Z6873 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z691,Z4806,Z7744,Z691⟩,⟨(R u26 Z1513 26),Z5505,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2509 49),(R Z6347 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3595,Z7020,Z3595,Z3595⟩⟩,⟨⟨Z952,(R Z4930 u76 76),Z952,Z952⟩,⟨(R Z1922 u102 102),Z5818,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),Z6564,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3858,Z7146,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3990,Z7189,(R u65 Z24 65)⟩,⟨(R u116 Z1000 116),(R (R Z4988 u76 76) u120 120),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u38 Z1943 38),Z5842,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u24 Z2863 24),Z6608,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z213 1),Z4364,Z7363,(R u1 Z213 1)⟩,⟨Z1235,(R (R Z5147 u78 78) u96 96),Z1235,Z1235⟩,⟨Z2146,Z6056,Z2146,Z2146⟩,⟨Z3211,Z6762,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z450 65),Z4716,Z7650,(R u65 Z450 65)⟩,⟨(R u26 Z1405 26),(R Z5304 u120 120),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2354,Z6190,Z2354,Z2354⟩,⟨Z3357,Z6910,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),(R Z4854 u96 96),Z7806,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5656 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),Z6451,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3661,Z7058,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4048,Z7234,(R u1 Z41 1)⟩,⟨(R u86 Z1053 86),(R Z5031 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2028,Z5865,Z2028,Z2028⟩,⟨(R u26 Z2981 26),(R Z6652 u122 122),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4502 u120 120),Z7445,(R u86 Z285 86)⟩,⟨(R u26 Z1293 26),(R Z5186 u78 78),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2184 u108 108),Z6088,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3235 63),Z6818,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4749 u76 76),Z7683,(R u15 Z518 15)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5450,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2377,Z6220,Z2377,Z2377⟩,⟨Z3462,Z6972,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z764 15),Z4888,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1797 100),Z5704,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2606 49),Z6495,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3729,(R Z7106 u122 122),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R Z4116 u76 76),Z7265,Z88⟩,⟨(R u86 Z1121 86),(R Z5056 u76 76),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2065,Z5978,Z2065,Z2065⟩,⟨Z3068,Z6714,Z3068,Z3068⟩⟩,⟨⟨Z349,Z4634,Z7588,Z349⟩,⟨(R u26 Z1311 26),Z5245,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u44 Z2246 44),Z6123,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3258 127),(R Z6847 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4773 u96 96),Z7714,(R u15 Z621 15)⟩,⟨Z1495,Z5487,Z1495,Z1495⟩,⟨Z2454,Z6280,Z2454,Z2454⟩,⟨Z3521,Z6994,Z3521,Z3521⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z4910 u76 76) u78 78) u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z5740 u96 96) u120 120),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6536,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3773,Z7126,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4238,Z7325,(R Z163 u36 36)⟩,⟨(R Z1179 u88 88),(R (R Z5099 u78 78) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2122,Z6008,Z2122,Z2122⟩,⟨(R u127 Z3162 127),Z6738,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4676,(R Z7622 u122 122),(R Z402 u88 88)⟩,⟨Z1388,Z5287,Z1388,Z1388⟩,⟨Z2326,Z6148,Z2326,Z2326⟩,⟨(R u127 Z3291 127),Z6888,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z695,(R Z4810 u120 120),Z7752,Z695⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5600 u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2515 49),Z6408,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3616,(R Z7036 u122 122),Z3616,Z3616⟩⟩,⟨⟨Z965,(R Z4935 u76 76),Z965,Z965⟩,⟨(R u38 Z1927 38),Z5824,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2753,Z6570,Z2753,Z2753⟩,⟨Z3862,Z7152,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4008 u96 96),Z7216,(R u65 Z28 65)⟩,⟨Z1010,(R Z5000 u76 76),Z1010,Z1010⟩,⟨Z1978,Z5849,Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z6622,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4428 u96 96),Z7377,(R u65 Z227 65)⟩,⟨Z1274,(R (R Z5169 u78 78) u120 120),Z1274,Z1274⟩,⟨(R u44 Z2150 44),Z6063,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3218,Z6769,Z3218,Z3218⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4733 u76 76) u78 78),(R Z7659 u122 122),(R u26 Z471 26)⟩,⟨(R u26 Z1409 26),Z5309,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2358,Z6196,Z2358,Z2358⟩,⟨Z3376,Z6920,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z751 79),(R Z4858 u96 96),(R Z7822 u122 122),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),(R (R Z5660 u96 96) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2547 49),Z6458,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3682,Z7069,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4076 u76 76),Z7240,(R u1 Z45 1)⟩,⟨Z1063,(R Z5036 u76 76),Z1063,Z1063⟩,⟨(R u38 Z2033 38),Z5890,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3018,Z6667,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),(R Z4530 u96 96),(R Z7488 u122 122),(R u15 Z315 15)⟩,⟨(R u26 Z1297 26),(R (R Z5190 u78 78) u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6098 u122 122),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3241 63),Z6827,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4755 u78 78),Z7689,(R u79 Z555 79)⟩,⟨Z1468,(R Z5456 u96 96),Z1468,Z1468⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6230 u122 122),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3488,Z6976,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z768 15),Z4892,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,(R Z5728 u96 96),Z1808,Z1808⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6507,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3737,Z7110,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4146 u78 78) u96 96),Z7272,(R u65 Z115 65)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z5066 u78 78),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2084,Z5984,Z2084,Z2084⟩,⟨(R Z3093 u52 52),Z6721,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u24 Z365 24),Z4644,Z7593,(R u24 Z365 24)⟩,⟨Z1363,Z5254,Z1363,Z1363⟩,⟨(R u44 Z2254 44),Z6130,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3263 127),Z6859,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4779,Z7728,(R u79 Z657 79)⟩,⟨Z1500,Z5493,Z1500,Z1500⟩,⟨Z2495,(R Z6292 u122 122),Z2495,Z2495⟩,⟨Z3563,Z7001,Z3563,Z3563⟩⟩,⟨⟨Z917,(R (R (R Z4918 u76 76) u78 78) u120 120),Z917,Z917⟩,⟨Z1897,(R Z5746 u96 96),Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6543,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3827,Z7131,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4326 u96 96),Z7341,(R Z167 u36 36)⟩,⟨(R u24 Z1188 24),(R Z5131 u78 78),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2131,(R Z6026 u122 122),Z2131,Z2131⟩,⟨(R u127 Z3166 127),Z6744,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z406,(R Z4684 u120 120),Z7634,Z406⟩,⟨Z1393,Z5291,Z1393,Z1393⟩,⟨Z2330,Z6163,Z2330,Z2330⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),Z4832,(R Z7758 u122 122),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5606 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6416,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3620,Z7041,Z3620,Z3620⟩⟩,⟨⟨Z970,(R (R Z4955 u76 76) u96 96),Z970,Z970⟩,⟨(R u38 Z1931 38),Z5828,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u86 Z2797 86),Z6575,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3874,Z7159,Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36253 ok36253)
