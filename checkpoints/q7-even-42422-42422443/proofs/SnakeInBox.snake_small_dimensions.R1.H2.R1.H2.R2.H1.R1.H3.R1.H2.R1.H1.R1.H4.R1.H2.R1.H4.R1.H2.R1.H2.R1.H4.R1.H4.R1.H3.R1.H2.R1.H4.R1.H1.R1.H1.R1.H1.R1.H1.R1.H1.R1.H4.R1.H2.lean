import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s27029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 6509830169) (lf 12482723880) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519691862294538) (lf 12818513940) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 1098989367538040852) (lf 1990771) (lf 1990771))) (node (node (lf 110511187370119) (lf 1671331) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384971407) (lf 13423296570) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443400389) (lf 891820484734795844) (lf 16443400389) (lf 16443400389)) (node (lf 16846315707) (lf 9002920932959310135346) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035389081661512728584) (lf 9664200720) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135801968418983) (lf 1080973873812209716) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 134155384815724) (lf 139103053766813) (lf 139103053766813)) (node (lf 3318163) (lf 1098999263142838352) (lf 3318163) (lf 3318163))) (node (node (lf 6107144219) (lf 8043591147639215128600) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 8265123247394833252438) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 7748380185467472363532) (lf 1892455) (lf 1892455)) (lf 3293509))) (node (node (node (lf 1204363) (lf 963877532305375248) (lf 1204363) (lf 1204363)) (node (lf 160535408869380) (lf 13422297128) (lf 160535408869380) (lf 160535408869380)) (node (lf 121509793849541) (lf 1004423674323501094) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 801731998506172454) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 1135006070465912884) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158069854226) (lf 14631370842) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 118211661586583) (lf 1004423676336767044) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 891813887195267128) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12013723795) (lf 1080943082922835984) (lf 12013723795) (lf 12013723795)) (node (lf 35737953443865) (lf 109963645550650) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 747672310303211528) (lf 778319) (lf 778319)) (lf 3522833)) (node (node (lf 51129237020685) (lf 1080976070956417048) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 1004411577682149384) (lf 680003) (lf 680003)) (node (lf 1974501) (lf 945832893065330700) (lf 1974501) (lf 1974501)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 89620667170844) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 981902372551442472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 1004410480989077554) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007221) (lf 909818389563260966) (lf 2007221) (lf 2007221))) (node (node (lf 112709673787531) (lf 123158725681248) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825639475) (lf 131955757547606) (lf 3825639475) (lf 3825639475)) (node (lf 104576584825608357357961242) (lf 1004418179181199434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105567) (lf 103361341423676) (lf 2105567) (lf 2105567))) (node (node (lf 5838659603) (lf 8265123208911926280208) (lf 5838659603) (lf 5838659603)) (node (lf 103916399583387) (lf 1080977167783411776) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 9002839845076273135624) (lf 843877) (lf 843877)) (lf 3227941)) (node (node (lf 990895282853224602) (lf 13423050780) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13758931077) (lf 882782499154460684) (lf 13758931077) (lf 13758931077)) (node (lf 1126030764498567338) (lf 1098971775351734292) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 117660831105064) (lf 11208417415) (lf 11208417415)) (node (lf 129205167022219) (lf 12080119860) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026216531) (lf 1004418177973239864) (lf 63228026216531) (lf 63228026216531)) (node (lf 2105589) (lf 93464394596394) (lf 2105589) (lf 2105589))) (node (node (lf 9731956875) (lf 1135026963804553306) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460787) (lf 9297978767246163886132) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810525) (lf 115461539430482) (lf 1810525) (lf 1810525)) (node (lf 8657969249) (lf 108857557385286) (lf 8657969249) (lf 8657969249))) (node (node (lf 31337759285257) (lf 10201071640) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860085) (lf 1135026966287581274) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 990866690986868744) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 1269911) (lf 9297996768450533867548) (lf 1269911) (lf 1269911)) (node (lf 8486466157489772093634) (lf 105015306240020) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194319) (lf 103359999082516) (lf 16175194319) (lf 16175194319)) (lf 3539297)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 10805813401) (lf 13825065000) (lf 10805813401) (lf 10805813401)) (node (lf 113813212455051) (lf 14966161428) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986896947) (lf 7248412692) (lf 7986896947) (lf 7986896947))) (node (node (lf 110511187435657) (lf 14362632278) (lf 110511187435657) (lf 110511187435657)) (node (lf 1966254) (lf 138550948364346) (lf 1966254) (lf 1966254)) (node (lf 16376365266) (lf 1004413780731969604) (lf 16376365266) (lf 16376365266)) (node (lf 9298289549712696230074) (lf 9003001997752602951730) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956873) (lf 119856431841296) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 981896881033134132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218701) (lf 630578719991365640) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260681) (lf 1098999263142969436) (lf 3260681) (lf 3260681))) (node (node (lf 10537361547) (lf 819738699360550936) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 12818571352) (lf 1564859) (lf 1564859)) (node (lf 1958119) (lf 828739302619283468) (lf 1958119) (lf 1958119)) (lf 3227975))) (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 117661166649384) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027460) (lf 1004403883382341674) (lf 120960038027460) (lf 120960038027460)) (node (lf 13724936101522781798452) (lf 828753596807315494) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11476885643) (lf 102265520652346) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 13826097230) (lf 100617462112403) (lf 100617462112403)) (node (lf 1108007568553951382) (lf 1098986074036666436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606975676) (lf 1098979471933440056) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161436819) (lf 981894679593959440) (lf 14161436819) (lf 14161436819)) (node (lf 12416639157) (lf 1135017069743407162) (lf 12416639157) (lf 12416639157)) (node (lf 1827023) (lf 765686708812726280) (lf 1827023) (lf 1827023)) (lf 3293461)) (node (node (lf 85837127663781805736280076) (lf 10469310492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 945860934235734024) (lf 1728707) (lf 1728707)) (node (lf 131956832239816) (lf 1098955282677628940) (lf 131956832239816) (lf 131956832239816)) (lf 3162451))) (node (node (node (lf 1105927) (lf 1080953531236483100) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 1135026961187029032) (lf 2751782921) (lf 2751782921)) (node (lf 999912930287337614) (lf 122607492595762) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023667) (lf 91266713518118) (lf 2023667) (lf 2023667))) (node (node (lf 112710479126669) (lf 123158994116704) (lf 112710479126669) (lf 112710479126669)) (node (lf 7852171315) (lf 138553095848026) (lf 7852171315) (lf 7852171315)) (node (lf 138003542139091) (lf 1098989367538212938) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 909834882237677636) (lf 2056415) (lf 2056415))) (node (node (lf 10268893319) (lf 8043483061248158040088) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 119860459274330) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 7748479262460251439112) (lf 942183) (lf 942183)) (lf 3162407)) (node (node (lf 270363) (lf 119857237147676) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 76972189941772) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639378441600868458) (lf 97862440861716) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3195229))) (node (node (node (lf 1122313) (lf 11677491246) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 117659824472116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470404365078690807826) (lf 1098983324787834936) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140753999134904) (lf 6936804531906789441586) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 11745222795) (lf 900803498021683216) (lf 11745222795) (lf 11745222795)) (node (lf 134153036538034) (lf 109963242897460) (lf 134153036538034) (lf 134153036538034)) (node (lf 68725987057693) (lf 1099000918718709842) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050865) (lf 945866977925791818) (lf 17249050865) (lf 17249050865))) (node (node (lf 84626873552489231146975240) (lf 117657945423896) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 963883583645859918) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 9003001974662858768392) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 1237135) (lf 927851484870721564) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 103358321360916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 107757508788244) (lf 16040911055) (lf 16040911055)) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 15100813465) (lf 16107044904) (lf 15100813465) (lf 15100813465)) (node (lf 129207314800843) (lf 860285396503117862) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662547) (lf 134148203937812) (lf 16443662547) (lf 16443662547))) (node (node (lf 900803498022609030) (lf 15033983072) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1966224) (lf 14362001472) (lf 1966224) (lf 1966224)) (node (lf 1761367) (lf 945863686705791044) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 7453331383668640809016) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805715081) (lf 900818891184701456) (lf 10805715081) (lf 10805715081)) (node (lf 31339772813353) (lf 7896134304032744914996) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832738461) (lf 828737101985120264) (lf 14832738461) (lf 14832738461)) (lf 3195149)) (node (node (lf 14698111123) (lf 963853888912883736) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 1004393985495842824) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 846753701665669132) (lf 16040911047) (lf 16040911047)) (lf 3162443))) (node (node (node (lf 73733) (lf 963859940656201752) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 138551887888424) (lf 56628540203047) (lf 56628540203047)) (node (lf 990904631520952460) (lf 93464864358442) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662517) (lf 846767995316830246) (lf 16443662517) (lf 16443662517))) (node (node (lf 1155085) (lf 13423370304) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 16107798640) (lf 102816619585683) (lf 102816619585683)) (node (lf 189122443157590) (lf 108858027147334) (lf 189122443157590) (lf 189122443157590)) (node (lf 1153060609204125884) (lf 1098979471933505592) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 83417800140907063963435012) (lf 927853683088670736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 123158724870208) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537184) (lf 7231925392399170682888) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3391773)) (node (node (lf 121506572230797) (lf 981870486713860124) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221259480481796) (lf 1098983321566609416) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960523) (lf 846767993437601812) (lf 7449960523) (lf 7449960523)) (lf 3342675))) (node (node (node (lf 2617434119) (lf 98966985670696) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 100067235512366) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 1099000916571226162) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880279) (lf 9002812842170206535722) (lf 16577880279) (lf 16577880279))) (node (node (lf 918813498284261508) (lf 981902379597906006) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852204085) (lf 9297969756748374245422) (lf 7852204085) (lf 7852204085)) (node (lf 120410684874907) (lf 6376063056) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 990899676335702084) (lf 2023615) (lf 2023615))) (node (node (lf 14429642899) (lf 810731499300388888) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 981897981886939214) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 9002857859474782650376) (lf 1925349) (lf 1925349)) (lf 3309867)) (node (node (lf 778267) (lf 918829991964557340) (lf 778267) (lf 778267)) (node (lf 12027736546106338197510) (lf 105012756414476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211051) (lf 101160438923284) (lf 7584211051) (lf 7584211051)) (lf 3342685))) (node (node (node (lf 79790579942186610048679940) (lf 12215148598) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026049810471) (lf 138550545711156) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 909832140706365500) (lf 14430134419) (lf 14430134419)) (node (lf 8389615675) (lf 9002839868166017318962) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 8264843985735028801552) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 1008905279020466228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 14966161496) (lf 15101305051) (lf 15101305051)) (node (lf 17248952545) (lf 1098989367538155594) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715631349897) (lf 138548666662936) (lf 101715631349897) (lf 101715631349897)) (node (lf 139100906021021) (lf 981902380201885782) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 891789696731086860) (lf 7315693637) (lf 7315693637)) (lf 3473729)) (node (node (lf 1826959) (lf 1080973872201596956) (lf 1826959) (lf 1826959)) (node (lf 13490495625) (lf 107764957872148) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 108857020432404) (lf 1974385) (lf 1974385)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 1135006070465789992) (lf 1466531) (lf 1466531)) (node (lf 8043708269824413548682) (lf 1004410480183771174) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 765703201487142950) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 112163273736244) (lf 5033271307) (lf 5033271307)) (node (lf 63225878454323) (lf 16912449600) (lf 63225878454323) (lf 63225878454323)) (node (lf 103367511432038939215151174) (lf 107758515585092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852675792889672658288700) (lf 9002857885863061717048) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570207763) (lf 900822189719633936) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 8855446060660679245876) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826911) (lf 990866690986377224) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 8043618171440365453450) (lf 963880281621315608) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 860290892048072712) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 7748524300655548481548) (lf 15503777959) (lf 15503777959)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 10940022812) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192706764806) (lf 131955086458920) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535523139599) (lf 860288695843356722) (lf 44535523139599) (lf 44535523139599)) (node (lf 2072821) (lf 882796791798988838) (lf 2072821) (lf 2072821))) (node (node (lf 1206980094371930122) (lf 117661167542358) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8929043885775664726162) (lf 131955220676686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 122608834936902) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 882808888305942588) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182836931263069331460) (lf 7896134284241535614992) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 94905178124558541550600218) (lf 117661435084864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709958095008) (lf 7231952413996934955016) (lf 123709958095008) (lf 123709958095008)) (lf 3490079)) (node (node (lf 121508719763613) (lf 98966515908636) (lf 121508719763613) (lf 121508719763613)) (node (lf 112713432342661) (lf 860288693293219852) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943787) (lf 1098969576328445972) (lf 16040943787) (lf 16040943787)) (lf 3227993))) (node (node (node (lf 11208302727) (lf 13423370280) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380318601226) (lf 117659421818926) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1513271053890756686) (lf 1004410481391730744) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577650871) (lf 846770195682263082) (lf 16577650871) (lf 16577650871))) (node (node (lf 1171471) (lf 1135024766928781398) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 8264961095818015064110) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191345281055680184474) (lf 7248535632) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 990899676335767620) (lf 2105473) (lf 2105473))) (node (node (lf 7896026202252887867526) (lf 95667712540696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738222026805) (lf 981902379933450326) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925351) (lf 909801896888844296) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 1319063) (lf 9297969746852769595420) (lf 1319063) (lf 1319063)) (node (lf 113812943986823) (lf 1098955282677751820) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449927727) (lf 891816085010481172) (lf 7449927727) (lf 7449927727)) (lf 3440993))) (node (node (node (lf 9740061028098951421958) (lf 1335360) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11745452175) (lf 117659958689846) (lf 11745452175) (lf 11745452175)) (node (lf 133605361344659) (lf 990896933999181884) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599019) (lf 882803388868755506) (lf 16980599019) (lf 16980599019))) (node (node (lf 44531361882121) (lf 1008885487810969616) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669491) (lf 927851486481334324) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353243) (lf 122610311331932) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 1098993765584617552) (lf 3219847) (lf 3219847))) (node (node (lf 101165338640520) (lf 900818891721572376) (lf 101165338640520) (lf 101165338640520)) (node (lf 1135011022429913244) (lf 1080987069562355808) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 827461) (lf 1098955282677137420) (lf 827461) (lf 827461)) (lf 3178821)) (node (node (lf 2214830097) (lf 8855401011470265925660) (lf 2214830097) (lf 2214830097)) (node (lf 50033081278475) (lf 122609103093780) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242064) (lf 111056043720724) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 4362346513) (lf 524328) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 14965997588) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986913395) (lf 115454224498708) (lf 7986913395) (lf 7986913395))) (node (node (lf 84122371432581) (lf 1671363) (lf 84122371432581) (lf 84122371432581)) (node (lf 8781505959233624260750) (lf 13691732026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482309) (lf 1004411581708681284) (lf 16443482309) (lf 16443482309)) (node (lf 16846250203) (lf 1098976173398556722) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035389081661512712200) (lf 13422952464) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7010591510958326464662) (lf 1135017069340753972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 630578715964833800) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 134148204101712) (lf 3326211) (lf 3326211))) (node (node (lf 3959644179) (lf 8264952076524132401176) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 8855446079352376918102) (lf 516155) (lf 516155)) (node (lf 7449927751) (lf 747674509863337996) (lf 7449927751) (lf 7449927751)) (lf 3342661))) (node (node (node (lf 1335435) (lf 878287699444989976) (lf 1335435) (lf 1335435)) (node (lf 1315106070263562244) (lf 13690732584) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 112713566560397) (lf 105014501408806) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329415221) (lf 9002812839971183280166) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476770955) (lf 1135014320561684532) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357093109778) (lf 15034024032) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 135804116066455) (lf 107764958199876) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224522429) (lf 909828285704781880) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14161207443) (lf 112163608985616) (lf 14161207443) (lf 14161207443)) (node (lf 11511056563710617616424) (lf 927851486883987514) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1843423) (lf 747672310840082440) (lf 1843423) (lf 1843423)) (lf 3424531)) (node (node (lf 51131384569877) (lf 8265123213309972791320) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 1004413776705437704) (lf 1614019) (lf 1614019)) (node (lf 16175112393) (lf 76971720179724) (lf 16175112393) (lf 16175112393)) (lf 3260753))) (node (node (node (lf 13221568645) (lf 109964250284060) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1008923970718318632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 97862910869554) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549813) (lf 909818391442309158) (lf 16980549813) (lf 16980549813))) (node (node (lf 112710479093899) (lf 117661435715670) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638579221) (lf 138552827412566) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 111063492919370) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 1098981670956695612) (lf 2105535) (lf 2105535))) (node (node (lf 3691175943) (lf 85772107743256) (lf 3691175943) (lf 3691175943)) (node (lf 138001394393259) (lf 1080987063388209216) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 7231970428395444469768) (lf 876645) (lf 876645)) (lf 3260709)) (node (node (lf 8117414157133615939724) (lf 13691486236) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311429) (lf 1004410478438940684) (lf 125907840311429) (lf 125907840311429)) (node (lf 68727060930661) (lf 846774590507466772) (lf 68727060930661) (lf 68727060930661)) (lf 3440987))) (node (node (node (lf 13355901063) (lf 123156241842216) (lf 13355901063) (lf 13355901063)) (node (lf 837765199679471754) (lf 13423247412) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618214931) (lf 105015709204536) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248985273) (lf 93465736773674) (lf 17248985273) (lf 17248985273))) (node (node (lf 9731956871) (lf 1135039058432458864) (lf 9731956871) (lf 9731956871)) (node (lf 134702859493557) (lf 900822192135553076) (lf 134702859493557) (lf 134702859493557)) (node (lf 68725987057755) (lf 122609640079442) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969217) (lf 1098987168514834502) (lf 8657969217) (lf 8657969217))) (node (node (lf 48929945329673) (lf 13423018008) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570860061) (lf 1080987069293920352) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 74774039101448) (lf 1925315) (lf 1925315)) (lf 3440955)) (node (node (lf 1269903) (lf 109961632284700) (lf 1269903) (lf 1269903)) (node (lf 7896134315035445444742) (lf 122607492284436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194287) (lf 990895278289027092) (lf 16175194287) (lf 16175194287)) (lf 3162467)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 14362001448) (lf 10805813393) (lf 10805813393)) (node (lf 129207314784459) (lf 134153237331988) (lf 129207314784459) (lf 129207314784459)) (node (lf 7718199347) (lf 134148203872276) (lf 7718199347) (lf 7718199347))) (node (node (lf 684626317392527492) (lf 14631067738) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16107552912) (lf 1638464) (lf 16107552912) (lf 16107552912)) (node (lf 16376283332) (lf 107757508788287) (lf 16376283332) (lf 16376283332)) (node (lf 2072701) (lf 1098976173398786098) (lf 2072701) (lf 2072701))) (node (node (lf 88520417976457) (lf 123154966773776) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 1008918478797406260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890863261) (lf 630578720528236552) (lf 123709890863261) (lf 123709890863261)) (lf 3293449)) (node (node (lf 12550643867) (lf 900819991233216536) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 122610311200831) (lf 1564855) (lf 1564855)) (node (lf 2023655) (lf 828739303156154380) (lf 2023655) (lf 2023655)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 112161126023192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841275035655) (lf 119860189937704) (lf 25841275035655) (lf 25841275035655)) (node (lf 990904631520952460) (lf 882810541734133802) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1675407238955302964) (lf 8117396146029278461990) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 13624369291) (lf 963877535123947578) (lf 13624369291) (lf 13624369291)) (node (lf 133602945179827) (lf 14362968150) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108007568553853078) (lf 1098986069003329604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445872513900345000124) (lf 945857082723811384) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 945853788618670227) (lf 1008916277358231568) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416639129) (lf 13691846720) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 765686709349597192) (lf 1843297) (lf 1843297)) (lf 3326229)) (node (node (lf 85837127663780156267462668) (lf 109961632088092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 1004418174752014344) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 1098955282677694476) (lf 1925227) (lf 1925227)) (lf 3195219))) (node (node (node (lf 2617319431) (lf 1134996726765027356) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1080987063388209192) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998050958) (lf 1004423675128807474) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023655) (lf 1098969576328790054) (lf 2023655) (lf 2023655))) (node (node (lf 112710479093893) (lf 963883583041880142) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412501) (lf 131956428636256) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 1099000918181838922) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 909834882774548548) (lf 2056383) (lf 2056383))) (node (node (lf 12282175639) (lf 8264843990133075312664) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109979) (lf 123158994157664) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 846751502642413576) (lf 942187) (lf 942187)) (lf 3424553)) (node (node (lf 270351) (lf 123155772080156) (lf 270351) (lf 270351)) (node (lf 56630151012359) (lf 122604942393356) (lf 56630151012359) (lf 56630151012359)) (node (lf 1639378441399517284) (lf 97863783038996) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244381))) (node (node (node (lf 13745036271621) (lf 12080930868) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 119858847760436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512451469747699730) (lf 1098979471933562936) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2056315) (lf 7231952437086679138354) (lf 2056315) (lf 2056315))) (node (node (lf 13892706443) (lf 85771570872336) (lf 13892706443) (lf 13892706443)) (node (lf 134153036562613) (lf 112162266153012) (lf 134153036562613) (lf 134153036562613)) (node (lf 1567320846489067610) (lf 120959097602136) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17249050849) (lf 1098989367538090058) (lf 17249050849) (lf 17249050849))) (node (node (lf 84628054252200188107210772) (lf 119856968712216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570810909) (lf 981897982155374670) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 1098953083654602760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375425)) (node (node (lf 1564823) (lf 963880281889751068) (lf 1564823) (lf 1564823)) (node (lf 13490512069) (lf 105015977410580) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 107758045659156) (lf 16040911023) (lf 16040911023)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 16912449576) (lf 15100813457) (lf 15100813457)) (node (lf 120410416439435) (lf 1004400584578973734) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662515) (lf 134148204101652) (lf 16443662515) (lf 16443662515))) (node (node (lf 900803498022609028) (lf 16107462768) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1466419) (lf 14630469696) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 945863680263340100) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366077) (lf 846777890384609336) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 720655664502898824) (lf 7600869285471334072336) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813337) (lf 8265069185507607035956) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353181) (lf 846751500763037704) (lf 16980353181) (lf 16980353181)) (lf 3244301)) (node (node (lf 12550627467) (lf 1008889885857677336) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 1004400582565707784) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 846753703007846412) (lf 16040911015) (lf 16040911015)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 963877532842246168) (lf 4630585349) (lf 4630585349)) (node (lf 56628003266567) (lf 113263388508200) (lf 56628003266567) (lf 56628003266567)) (node (lf 120960037978252) (lf 105014769680426) (lf 120960037978252) (lf 120960037978252)) (node (lf 139104664576181) (lf 8117414160427787976742) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15944059559941) (lf 138549404860480) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 16913105020) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549291054346977304) (lf 122608834707526) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1056879) (lf 1098979471933669432) (lf 1056879) (lf 1056879))) (node (node (lf 10182836931263069331474) (lf 963882480107700240) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 33539064487979) (lf 131954818023488) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095471648) (lf 801715505831755784) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490077)) (node (node (lf 121508719730843) (lf 1008892084880736284) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459221259480481796) (lf 1098953083654496264) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266891) (lf 882796790993436692) (lf 8255266891) (lf 8255266891)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 100066497314856) (lf 4765048839) (lf 4765048839)) (node (lf 1342130966965370923) (lf 102266258800686) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 53331750412305) (lf 860290895269298232) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 6936804527508742930474) (lf 16577880247) (lf 16577880247))) (node (node (lf 918820095555379338) (lf 1008923975214694486) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325255864341) (lf 6863008546213539004462) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855771) (lf 14965997648) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 107759387934788) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 109961363652632) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 1008919579651211342) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 882780299124572168) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 188431) (lf 6862999529118679597084) (lf 188431) (lf 188431)) (node (lf 12027736550504384708614) (lf 122604942458892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 101160975794196) (lf 7584211047) (lf 7584211047)) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 12214362166) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 102266795671606) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 105015977574460) (lf 16309248211) (lf 16309248211)) (node (lf 8255332443) (lf 846774591849726002) (lf 8255332443) (lf 8255332443))) (node (node (lf 7600842263877932630150) (lf 9664004112) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 1080962874132135988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890977997) (lf 134153237332056) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162371) (lf 9003002010946742485066) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278472) (lf 900815593186639896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139100905971869) (lf 1008923977966157910) (lf 139100905971869) (lf 139100905971869)) (node (lf 893029) (lf 909804095509004300) (lf 893029) (lf 893029)) (lf 3506497)) (node (node (lf 8191210140627507527822) (lf 1135017067730141212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 110514207752328) (lf 107758515421204) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856946257) (lf 108857557303316) (lf 62129856946257) (lf 62129856946257)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 6778429481) (lf 100059853537320) (lf 6778429481) (lf 6778429481)) (node (lf 8634004080183119200394) (lf 945860936248999974) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 765703202024013862) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 963877534721294388) (lf 2885902347) (lf 2885902347)) (node (lf 32439284424723) (lf 1671368) (lf 32439284424723) (lf 32439284424723)) (node (lf 103366625961301253300994070) (lf 122608700555332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792889672121417788) (lf 882806687403638840) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570224147) (lf 109960826978320) (lf 5570224147) (lf 5570224147)) (node (lf 35737953542185) (lf 109963377115190) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 1098953083653881864) (lf 794719) (lf 794719)) (lf 3408145)) (node (node (lf 1286173) (lf 1008916277895102488) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 882810539452432392) (lf 565315) (lf 565315)) (node (lf 1974503) (lf 891789699281633292) (lf 1974503) (lf 1974503)) (lf 3490127))) (node (node (node (lf 172037) (lf 13087506460) (lf 172037) (lf 172037)) (node (lf 127005875364007) (lf 138552156323880) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806791) (lf 1004403883919212594) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980549813) (lf 9002893904764476096550) (lf 16980549813) (lf 16980549813))) (node (node (lf 1206980094170578948) (lf 119860190535770) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929061900174174208146) (lf 138552290541646) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398278219) (lf 1098987168514957382) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 7453376421863937851452) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 8043744265628499492880) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 123158993305664) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 828737104132898824) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522847)) (node (node (lf 121508719730829) (lf 100066027552796) (lf 121508719730829) (lf 121508719730829)) (node (lf 15369576645) (lf 1004403881369075724) (lf 15369576645) (lf 15369576645)) (node (lf 16846250187) (lf 801734195516096532) (lf 16846250187) (lf 16846250187)) (lf 3277145))) (node (node (node (lf 13355786375) (lf 13691543592) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 123156980039726) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513262256791076880) (lf 1004411580903374904) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2023669) (lf 882798990822244394) (lf 2023669) (lf 2023669))) (node (node (lf 3154255887) (lf 1008926174237950042) (lf 3154255887) (lf 3154255887)) (node (lf 7852171285) (lf 9297978763947629002798) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956933029675162) (lf 14966161488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 1098986069003436100) (lf 8658067569) (lf 8658067569))) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 1008923977697722454) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 9002920909869565952008) (lf 1990887) (lf 1990887)) (lf 3424567)) (node (node (lf 1319055) (lf 918834390011133980) (lf 1319055) (lf 1319055)) (node (lf 127008023060679) (lf 105014500835348) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 909830483788398612) (lf 7449731119) (lf 7449731119)) (lf 3473761))) (node (node (node (lf 9740061028098951421956) (lf 1597504) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16040452267) (lf 123157516910646) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 105015977803836) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 9002893911361545863218) (lf 16980599003) (lf 16980599003))) (node (node (lf 44532435656717) (lf 1080943082922639376) (lf 44532435656717) (lf 44532435656717)) (node (lf 101717107859607) (lf 963880283500363828) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 1099000919389798492) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 7248478288) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635278472) (lf 918833290231054360) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138551150198940) (lf 8265105228598277226574) (lf 138551150198940) (lf 138551150198940)) (node (lf 2007269) (lf 6567788564747913576460) (lf 2007269) (lf 2007269)) (lf 3195205)) (node (node (lf 4362346525) (lf 11677319208) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694914) (lf 6375997460) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657395039200723024) (lf 945866977925742612) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 155653) (lf 155653)) (node (lf 6509830161) (lf 1638440) (lf 6509830161) (lf 6509830161)) (node (lf 120410416455883) (lf 122610311200788) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679251) (lf 5906235412) (lf 7852679251) (lf 7852679251))) (node (node (lf 110510650499205) (lf 13825761358) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174669969) (lf 123157785346106) (lf 16174669969) (lf 16174669969)) (node (lf 134155184259268) (lf 909834889686761540) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846250171) (lf 9002956961756329164850) (lf 16846250171) (lf 16846250171))) (node (node (lf 79724190736521) (lf 13691387920) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 927853685504589876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 6567671468958578475016) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 1098999263142838360) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 8855247886883911794712) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 122608700391487) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 9002758782482003574796) (lf 7986798663) (lf 7986798663)) (lf 3162439))) (node (node (node (lf 1597579) (lf 89620398538776) (lf 1597579) (lf 1597579)) (node (lf 160535408967684) (lf 13691846696) (lf 160535408967684) (lf 160535408967684)) (node (lf 121509793849485) (lf 1098983323579875366) (lf 121509793849485) (lf 121509793849485)) (node (lf 1675407238955417652) (lf 6936804525309719674918) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 13624254603) (lf 963877534855512118) (lf 13624254603) (lf 13624254603)) (node (lf 11289920815357227327506) (lf 16107765872) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1108007568553951430) (lf 107759388057668) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664395965) (lf 101160975990840) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013756563) (lf 927851484065415184) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 981894682412531770) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1827035) (lf 747672312182259720) (lf 1827035) (lf 1827035)) (lf 3178773)) (node (node (lf 51131384569869) (lf 9298140881439586730008) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 74773166686216) (lf 1630403) (lf 1630403)) (node (lf 1876169) (lf 990868890010124300) (lf 1876169) (lf 1876169)) (lf 3293521))) (node (node (node (lf 13221601413) (lf 963877533110681628) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1135024762163740712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 1004418177570586674) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 945847186716491814) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720901) (lf 117661435977814) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094074931) (lf 123159932829786) (lf 4094074931) (lf 4094074931)) (node (lf 104576584825607806998102042) (lf 122609103208522) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056439) (lf 1098981670956761148) (lf 2056439) (lf 2056439))) (node (node (lf 5838921751) (lf 702645109048705048) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393243) (lf 113263389507662) (lf 138001394393243) (lf 138001394393243)) (node (lf 942181) (lf 7453331357280361742344) (lf 942181) (lf 942181)) (lf 3309861)) (node (node (lf 990895282651873420) (lf 113260167282716) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412634141899923931268) (lf 1004411577950584844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429788193594314408036) (lf 891810587452260372) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 131952334995496) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422562) (lf 13691682868) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63227757748243) (lf 122607895248952) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007225) (lf 1098971775352045610) (lf 2007225) (lf 2007225))) (node (node (lf 11745239183) (lf 684626310882066448) (lf 11745239183) (lf 11745239183)) (node (lf 1098981675520925874) (lf 918836590645035060) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332555816989) (lf 1004423677276291154) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657838145) (lf 945864780647383110) (lf 8657838145) (lf 8657838145))) (node (node (lf 48932092846101) (lf 13691453464) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738221977629) (lf 1135030264822464608) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925283) (lf 1098953083654373384) (lf 1925283) (lf 1925283)) (lf 3506491)) (node (node (lf 1564827) (lf 1008892084880932892) (lf 1564827) (lf 1564827)) (node (lf 8486430125394151096454) (lf 105015708942356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 103361341259796) (lf 16040943823) (lf 16040943823)) (lf 3309923)))) (node (node (node (node (lf 9518817189505810874372) (lf 3219847) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 15100813469) (lf 14630469672) (lf 15100813469) (lf 15100813469)) (node (lf 120410282221707) (lf 134148203995156) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577896691) (lf 115454627168276) (lf 16577896691) (lf 16577896691))) (node (node (lf 900799099506311300) (lf 14631329882) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107552912) (lf 1671232) (lf 16107552912) (lf 16107552912)) (node (lf 134155184259268) (lf 107758515519556) (lf 134155184259268) (lf 134155184259268)) (node (lf 68727732084845) (lf 7231970454783723536440) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731940489) (lf 131951059927056) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 1080976072835465268) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 8117197971152999383048) (lf 139103322218653) (lf 139103322218653)) (lf 3326217)) (node (node (lf 14698127515) (lf 109961363849240) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 105012487421960) (lf 1564847) (lf 1564847)) (node (lf 1892551) (lf 9002839847275296391180) (lf 1892551) (lf 1892551)) (lf 3293511))) (node (node (node (lf 872488965) (lf 112163273506840) (lf 872488965) (lf 872488965)) (node (lf 30239321546759) (lf 123158724870184) (lf 30239321546759) (lf 30239321546759)) (node (lf 112713499443340) (lf 882798991828877354) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980549875) (lf 828753598149492774) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624500363) (lf 1135009371618508858) (lf 13624500363) (lf 13624500363)) (node (lf 102816485367955) (lf 14631403610) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798001593970114710) (lf 1099000917779185732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606779068) (lf 990893079266000952) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 29138736029715) (lf 1080973871396290576) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416622745) (lf 113263120072768) (lf 12416622745) (lf 12416622745)) (node (lf 53332555800657) (lf 9002776794681489833992) (lf 53332555800657) (lf 53332555800657)) (lf 3424537)) (node (node (lf 85837127663781805736230924) (lf 112160655343644) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178127595151426) (lf 122604674023432) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742795) (lf 765703198936973332) (lf 7315742795) (lf 7315742795)) (lf 3227987))) (node (node (node (lf 4764803079) (lf 1335336) (lf 4764803079) (lf 4764803079)) (node (lf 3825541129) (lf 1135030259721961512) (lf 3825541129) (lf 3825541129)) (node (lf 1071978770998018190) (lf 122607492759602) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023639) (lf 1098969576328855590) (lf 2023639) (lf 2023639))) (node (node (lf 702640716170477700) (lf 1008919577168183374) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094107701) (lf 138553498501216) (lf 4094107701) (lf 4094107701)) (node (lf 138003542139083) (lf 115455096930384) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 945863679390908484) (lf 2023663) (lf 2023663))) (node (node (lf 14429659287) (lf 9297861658262689251352) (lf 14429659287) (lf 14429659287)) (node (lf 7010609527555859234970) (lf 131955087179888) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13060808272824844976194) (lf 8117414143935113560072) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3506473)) (node (node (lf 221207) (lf 131951865233436) (lf 221207) (lf 221207)) (node (lf 12027736550504854511682) (lf 945860934504169484) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868452) (lf 1098976173398310932) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3277149))) (node (node (node (lf 22541666164741) (lf 12080144436) (lf 22541666164741) (lf 22541666164741)) (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1099000916973879352) (lf 14698602707) (lf 14698602707)) (node (lf 8389615731) (lf 828760193340211250) (lf 8389615731) (lf 8389615731))) (node (node (lf 11745222791) (lf 702640711002193936) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 927840484519837748) (lf 1499191) (lf 1499191)) (node (lf 1567305453124927516) (lf 122610311200856) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105585) (lf 945866979670638666) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210760) (lf 123155503644696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399665309) (lf 1008919579919646798) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 801717702841499660) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 1826967) (lf 981894680399265820) (lf 1826967) (lf 1826967)) (node (lf 110514274869385) (lf 103360468844564) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040714415) (lf 1098986069003108372) (lf 16040714415) (lf 16040714415)) (lf 3260781)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 98960341893160) (lf 1368227) (lf 1368227)) (node (lf 129207314768011) (lf 860288695038050342) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880275) (lf 6567806593440074252326) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 15033172032) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426915254343) (lf 1004418178778546244) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329235005) (lf 846777890921480248) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 8264952072126085890064) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 8855364995867386429492) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053652125) (lf 882780298318872584) (lf 139103053652125) (lf 139103053652125)) (lf 3260685)) (node (node (lf 14698111115) (lf 112163609051160) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 860288693024784392) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 882782498147827724) (lf 16577781959) (lf 16577781959)) (lf 3244363))) (node (node (node (lf 1409392645) (lf 1008895936929988632) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137479) (lf 117661435084840) (lf 56628540137479) (lf 56628540137479)) (node (lf 1695823) (lf 1004423674591936554) (lf 1695823) (lf 1695823)) (node (lf 16443662517) (lf 846767996659007526) (lf 16443662517) (lf 16443662517))) (node (node (lf 9887580933094851559428) (lf 13691846851) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 117661569302606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 189121973370904) (lf 122608834773062) (lf 189121973370904) (lf 189121973370904)) (node (lf 1056863) (lf 882808886426894396) (lf 1056863) (lf 1056863))) (node (node (lf 10182836929063844724740) (lf 1008918476381487120) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 67623924949035) (lf 138551887888448) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471083827036192) (lf 9002812823478508863496) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3522845)) (node (node (lf 103914654638221) (lf 1134992876326158364) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459221259480481796) (lf 1099000913752653832) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 91264834125844) (lf 7181262891) (lf 7181262891)) (lf 3178841))) (node (node (node (lf 9597689991) (lf 10939269160) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966160039946) (lf 11677466670) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 62127843434513) (lf 1004406083345154104) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781975) (lf 828755795830571050) (lf 16577781975) (lf 16577781975))) (node (node (lf 918820095354028164) (lf 1008923977362178134) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4094074901) (lf 819750793988456494) (lf 4094074901) (lf 4094074901)) (node (lf 138003407790235) (lf 120952655151184) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958079) (lf 1098986069003206724) (lf 1958079) (lf 1958079))) (node (node (lf 14429642887) (lf 112160386908184) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 1080977173689270350) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 882780299661443080) (lf 1876163) (lf 1876163)) (lf 3506479)) (node (node (lf 86441664369572614215221262) (lf 810733699129049116) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393167559) (lf 1004423672578670604) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 1098979471933243412) (lf 7584211023) (lf 7584211023)) (lf 3375457))) (node (node (node (lf 9740061023700435124228) (lf 12483584058) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 12214337590) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 103360469008444) (lf 14698569875) (lf 14698569875)) (node (lf 8255135803) (lf 846774592386596914) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187857) (lf 109960826781712) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1135006070465888308) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 134148203995224) (lf 139103322218715) (lf 139103322218715)) (node (lf 3187075) (lf 1098989367538319434) (lf 3187075) (lf 3187075))) (node (node (lf 87971199107208) (lf 6715425574329711493144) (lf 87971199107208) (lf 87971199107208)) (node (lf 103916332548252) (lf 1080981572004216918) (lf 103916332548252) (lf 103916332548252)) (node (lf 7852564549) (lf 76971182817292) (lf 7852564549) (lf 7852564549)) (lf 3522881)) (node (node (lf 1318945) (lf 981896879422521372) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 122608700391444) (lf 1663051) (lf 1663051)) (node (lf 70926084186193) (lf 108858899480596) (lf 70926084186193) (lf 70926084186193)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (node (lf 160532187643908) (lf 109963377033256) (lf 160532187643908) (lf 160532187643908)) (node (lf 8634058123378647646346) (lf 1004418176765280294) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16309182643) (lf 6936777503711955402790) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 981891933230809140) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 13826064462) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215151126) (lf 990899682979577924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067245757) (lf 882806687940509752) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5570453523) (lf 927820693310537744) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542169) (lf 963880283634581558) (lf 35737953542169) (lf 35737953542169)) (node (lf 778331) (lf 6789149491433807593480) (lf 778331) (lf 778331)) (lf 3457297)) (node (node (lf 51129505521685) (lf 927853683625541656) (lf 51129505521685) (lf 51129505521685)) (node (lf 581699) (lf 882780300131205128) (lf 581699) (lf 581699)) (node (lf 16175128777) (lf 9002902897670079692812) (lf 16175128777) (lf 16175128777)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 878300893853155356) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 1008919572671741992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523106831) (lf 860290894866645042) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007269) (lf 891803991053746214) (lf 2007269) (lf 2007269))) (node (node (lf 1206980094371930116) (lf 119860190797914) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8929061901273685835922) (lf 119861129461846) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 1099000917913403462) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 103359999246396) (lf 2105591) (lf 2105591))) (node (node (lf 3691192343) (lf 8265105194513416765456) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 131955086458944) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 8117396129536604045320) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178789)) (node (node (lf 846764701413228684) (lf 102265050841116) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495621) (lf 860290892316508172) (lf 13490495621) (lf 13490495621)) (node (lf 16846250155) (lf 846770192460890132) (lf 16846250155) (lf 16846250155)) (lf 3293529))) (node (node (node (lf 11208351879) (lf 113260637044776) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 100067638165556) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271052884099088) (lf 122607895183416) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577896633) (lf 7453376411968333201450) (lf 16577896633) (lf 16577896633))) (node (node (lf 5301739535) (lf 1008926176385433690) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447603) (lf 963880283097710638) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956933029609626) (lf 134148203995216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 909835983628353606) (lf 8658067553) (lf 8658067553))) (node (node (lf 48929945346069) (lf 100065759117336) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723839311931) (lf 1080981571735781462) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 945830694042075144) (lf 1892547) (lf 1892547)) (lf 3277113)) (node (node (lf 1564833) (lf 837755296893321244) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 122606686879764) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 103359462211604) (lf 16175194347) (lf 16175194347)) (lf 3490145))) (node (node (node (lf 84122371432583) (lf 1638563) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419407) (lf 131953610063926) (lf 11745419407) (lf 11745419407)) (node (lf 14832787653) (lf 1098983325056270396) (lf 14832787653) (lf 14832787653)) (node (lf 16980598971) (lf 9002902918560800620594) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389073414974177288) (lf 98965710602256) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669479) (lf 981894682009878580) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766861) (lf 134153237332076) (lf 139103053766861) (lf 139103053766861)) (node (lf 3285391) (lf 134148203937872) (lf 3285391) (lf 3285391))) (node (node (lf 101165808427144) (lf 7600869289869380583448) (lf 101165808427144) (lf 101165808427144)) (node (lf 138551150149788) (lf 8855401038958056620110) (lf 138551150149788) (lf 138551150149788)) (node (lf 1876165) (lf 7453232280287582666764) (lf 1876165) (lf 1876165)) (lf 3227973)) (node (node (lf 6509830173) (lf 12080021544) (lf 6509830173) (lf 6509830173)) (node (lf 12175256455500754599946) (lf 14965932052) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974511) (lf 111056580591636) (lf 1974511) (lf 1974511)) (lf 3539313))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 6510092321) (lf 1671208) (lf 6510092321) (lf 6510092321)) (node (lf 129206509478091) (lf 12818677780) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679219) (lf 120952453726228) (lf 7852679219) (lf 7852679219))) (node (node (lf 110511187370117) (lf 13826023502) (lf 110511187370117) (lf 110511187370117)) (node (lf 1425552) (lf 131953878499386) (lf 1425552) (lf 1425552)) (node (lf 14765670596) (lf 909834883244310596) (lf 14765670596) (lf 14765670596)) (node (lf 16846119099) (lf 1098976173398622258) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956877) (lf 113259361976336) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 963882482523619380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 6936606350433440595976) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 134148204101720) (lf 3211529) (lf 3211529))) (node (node (lf 10537361555) (lf 9297969744653746339864) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 107764958093380) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 9002812825677532119052) (lf 6912794663) (lf 6912794663)) (lf 3211591))) (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 113263120072744) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 1099000915765919782) (lf 121509793800333) (lf 121509793800333)) (node (lf 1675403390463279156) (lf 7231952430489609371686) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 11476787339) (lf 1008906383028650038) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 16913072252) (lf 102816619602099) (lf 102816619602099)) (node (lf 999917328870719638) (lf 122608700719172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606975708) (lf 101162318168120) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161240211) (lf 963880281084444688) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974297) (lf 1008916280176803898) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827031) (lf 6936741458422261956616) (lf 1827031) (lf 1827031)) (lf 3277077)) (node (node (lf 85837127663781805736280084) (lf 9298167903037351002136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 122604673957896) (lf 1663171) (lf 1663171)) (node (lf 1974473) (lf 76973062357004) (lf 1974473) (lf 1974473)) (lf 3342673))) (node (node (node (lf 107761535877253) (lf 1008913529384468508) (lf 107761535877253) (lf 107761535877253)) (node (lf 3825541159) (lf 1008926169741606952) (lf 3825541159) (lf 3825541159)) (node (lf 1071978770998051014) (lf 105015306551346) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 91265371340838) (lf 7986667575) (lf 7986667575))) (node (node (lf 112709673787525) (lf 119860459233370) (lf 112709673787525) (lf 112709673787525)) (node (lf 3557187605) (lf 131956025983066) (lf 3557187605) (lf 3557187605)) (node (lf 121510733439179) (lf 1004423676739420234) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 891820484265033796) (lf 2056431) (lf 2056431))) (node (node (lf 10268893331) (lf 900805697581842456) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 117661436018774) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 846751502105542664) (lf 876647) (lf 876647)) (lf 3326245)) (node (node (lf 990895282853224588) (lf 117658213859356) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1630279) (lf 1004413776973873164) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 97861903990804) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3178845))) (node (node (node (lf 7305658333200028598407) (lf 11678277678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 113261777895476) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470512453668972421186) (lf 1004423675531460664) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105529) (lf 1098971775352111146) (lf 2105529) (lf 2105529))) (node (node (lf 13892722831) (lf 83572547584016) (lf 13892722831) (lf 13892722831)) (node (lf 134152768102578) (lf 9297996781644673400884) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718605853) (lf 122609640243282) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105597) (lf 1098987168515063878) (lf 2105597) (lf 2105597))) (node (node (lf 48932092846089) (lf 113259898847256) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723839311925) (lf 1135039060915486832) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 74774039166984) (lf 1990851) (lf 1990851)) (lf 3522875)) (node (node (lf 1826971) (lf 1134992876326354972) (lf 1826971) (lf 1826971)) (node (lf 8486466154191170060422) (lf 122607894986772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 1098981670956531732) (lf 16040943791) (lf 16040943791)) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 10805780625) (lf 15033172008) (lf 10805780625) (lf 10805780625)) (node (lf 129206375243915) (lf 134155384815636) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846332147) (lf 120952453791764) (lf 16846332147) (lf 16846332147))) (node (node (lf 900803497552822404) (lf 15033720928) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16107552912) (lf 13825065024) (lf 16107552912) (lf 16107552912)) (node (lf 16376365252) (lf 122608700489796) (lf 16376365252) (lf 16376365252)) (node (lf 70926889558125) (lf 7305757431078695960632) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10805715085) (lf 138548129792016) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558581) (lf 1135019268364009524) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353229) (lf 9002641686692668473352) (lf 16980353229) (lf 16980353229)) (lf 3178765)) (node (node (lf 12550627475) (lf 112160387104792) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 122604673466376) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892519) (lf 846753701128798220) (lf 1892519) (lf 1892519)) (lf 3342663))) (node (node (node (lf 1409359877) (lf 927848735823216664) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199943) (lf 131954818023464) (lf 30239724199943) (lf 30239724199943)) (node (lf 120960038027404) (lf 1004410480452206634) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007283) (lf 846767994779959334) (lf 2007283) (lf 2007283))) (node (node (lf 7453250302387237781643) (lf 13423108160) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213615283) (lf 15034056800) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287348761) (lf 1004413780866187334) (lf 53332287348761) (lf 53332287348761)) (node (lf 1139548161054572732) (lf 101162318233656) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 29139004497941) (lf 1135017066924834832) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717040857240) (lf 117661166649408) (lf 101717040857240) (lf 101717040857240)) (node (lf 70925010280529) (lf 6789203534629336137736) (lf 70925010280529) (lf 70925010280529)) (lf 3490073)) (node (node (lf 103914386186381) (lf 963856087935942684) (lf 103914386186381) (lf 103914386186381)) (node (lf 178125514752004) (lf 1004423672310235144) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315742763) (lf 801731996492808212) (lf 7315742763) (lf 7315742763)) (lf 3277139))) (node (node (node (lf 2617368583) (lf 548904) (lf 2617368583) (lf 2617368583)) (node (lf 1333096278779019272) (lf 98967723868206) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8781650092016033906830) (lf 1098983324385181746) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023607) (lf 1098969576329019430) (lf 2023607) (lf 2023607))) (node (node (lf 7526974222789667537028) (lf 1008919579315667022) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3825639445) (lf 138554572243056) (lf 3825639445) (lf 3825639445)) (node (lf 138003407855819) (lf 122609640030288) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 107758045757508) (lf 2023647) (lf 2023647))) (node (node (lf 12282159251) (lf 10200875032) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 963883583377424462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 846751503984590856) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 221199) (lf 138548935098396) (lf 221199) (lf 221199)) (node (lf 12027664488512300269574) (lf 1004418175020449804) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 846777889042399252) (lf 1957999) (lf 1957999)) (lf 3293533))) (node (node (node (lf 22541666230281) (lf 13087703092) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841409253391) (lf 131953475846196) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 882810542942093372) (lf 16309215443) (lf 16309215443)) (node (lf 8389615707) (lf 828760193877082162) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 900805697044971536) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 963869282075672628) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861148) (lf 12818677848) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105569) (lf 9002956974950468698186) (lf 2105569) (lf 2105569))) (node (node (lf 101715094462601) (lf 131951596797976) (lf 101715094462601) (lf 101715094462601)) (node (lf 139100906021045) (lf 1080977173957705806) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852630117) (lf 846753699786293260) (lf 7852630117) (lf 7852630117)) (lf 3440961)) (node (node (lf 1564815) (lf 1008916278163537948) (lf 1564815) (lf 1564815)) (node (lf 13490512009) (lf 122608163454996) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 909835981346619412) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 109963242799144) (lf 1400995) (lf 1400995)) (node (lf 8634058124478226456770) (lf 1004403883113906214) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 6936741474914936373286) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 109964250480692) (lf 2885787659) (lf 2885787659)) (node (lf 32439150206995) (lf 16107044928) (lf 32439150206995) (lf 32439150206995)) (node (lf 48934106488855) (lf 107764958036036) (lf 48934106488855) (lf 48934106488855)) (node (lf 68726792364093) (lf 846777892263657528) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 8855247882485865283600) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 8855401024664405458996) (lf 35737953558553) (lf 35737953558553)) (node (lf 9298167940976811278492) (lf 74772159561736) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3293453)) (node (node (lf 14698373275) (lf 927851484602286104) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 1004403881100640264) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 7453376395475658784780) (lf 16577781927) (lf 16577781927)) (lf 3260747))) (node (node (node (lf 106501) (lf 1080971123154092056) (lf 106501) (lf 106501)) (node (lf 10847144907794660253702) (lf 123158993305640) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535523139655) (lf 1098983323848310826) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549861) (lf 9002857875967457067046) (lf 16980549861) (lf 16980549861))) (node (node (lf 1206973497100812292) (lf 113263120769102) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929061901273753084066) (lf 123159127523406) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549291054346977304) (lf 1004423676470984774) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1007735) (lf 882808886963765308) (lf 1007735) (lf 1007735))) (node (node (lf 10182836931262867980292) (lf 1080976070419546128) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665754) (lf 113263388508224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668572) (lf 6936804508817045258248) (lf 140752589668572) (lf 140752589668572)) (lf 3359007)) (node (node (lf 121506840682637) (lf 95667980976156) (lf 121506840682637) (lf 121506840682637)) (node (lf 13758963909) (lf 105012755857420) (lf 13758963909) (lf 13758963909)) (node (lf 16040943819) (lf 91265370996756) (lf 16040943819) (lf 16040943819)) (lf 3211609))) (node (node (node (lf 10134560903) (lf 13423108136) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966965346314) (lf 13423198254) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 62128917192721) (lf 882810542673657912) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 846770193803214890) (lf 16577781943) (lf 16577781943))) (node (node (lf 918820095555379332) (lf 1080981571400237142) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7852236853) (lf 918834391219093550) (lf 7852236853) (lf 7852236853)) (node (lf 9224371956933029675210) (lf 122610311200848) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 945863679793578052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429905047) (lf 963853888912687128) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 1135020369217814606) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 9002893888271801679880) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 1319067) (lf 900818891990007836) (lf 1319067) (lf 1319067)) (node (lf 127007486189767) (lf 1098983321835044876) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584210991) (lf 882808885621522452) (lf 7584210991) (lf 7584210991)) (lf 3408225))) (node (node (node (lf 9740061028098481635332) (lf 12482797626) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745452199) (lf 13423263798) (lf 11745452199) (lf 11745452199)) (node (lf 16309182611) (lf 105015977639996) (lf 16309182611) (lf 16309182611)) (node (lf 16980599027) (lf 9002857882564526833714) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361898509) (lf 927820693310341136) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957911) (lf 112163609280564) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853197) (lf 134155384815704) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 115455969345616) (lf 3195139) (lf 3195139))) (node (node (lf 101165808427158) (lf 810731500105793560) (lf 101165808427158) (lf 101165808427158)) (node (lf 138551150198964) (lf 1008926176989413466) (lf 138551150198964) (lf 138551150198964)) (node (lf 958565) (lf 945832893064839180) (lf 958565) (lf 958565)) (lf 3547567)) (node (node (lf 2214830105) (lf 7896134290838605381660) (lf 2214830105) (lf 2214830105)) (node (lf 58829979639883) (lf 122608834625556) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200723052) (lf 1098987168514752532) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 109962102702096) (lf 1597575) (lf 1597575)) (node (lf 160535408967720) (lf 109963645501480) (lf 160535408967720) (lf 160535408967720)) (node (lf 8634058124478159274122) (lf 122606687289382) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 7231925408891845099558) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 1008913530995081268) (lf 9597722763) (lf 9597722763)) (node (lf 11289668611578937106450) (lf 14362935382) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 135804116164807) (lf 990899676537126980) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067049149) (lf 9002893914660080746552) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 82814444134824463330082835) (lf 1008885487811166224) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638497305) (lf 1008916279908368438) (lf 31339638497305) (lf 31339638497305)) (node (lf 778327) (lf 6936723444023752441864) (lf 778327) (lf 778327)) (lf 3490065)) (node (node (lf 33537050976269) (lf 1008918476918358040) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 1004410478170505224) (lf 614467) (lf 614467)) (node (lf 1892553) (lf 7748542315054057996300) (lf 1892553) (lf 1892553)) (lf 3211601))) (node (node (node (lf 565253) (lf 837759151358033948) (lf 565253) (lf 565253)) (node (lf 1035927981531652258) (lf 1080977167783411752) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100949364644900102929465358) (lf 882810542271004722) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443547829) (lf 9002902911963730853926) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321394720907) (lf 123158725419104) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961290) (lf 111057050402890) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105583) (lf 990895278289190972) (lf 2105583) (lf 2105583))) (node (node (lf 5838675991) (lf 8855401004873196158992) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393267) (lf 1008919572671742016) (lf 138001394393267) (lf 138001394393267)) (node (lf 140752589668512) (lf 828737105475076104) (lf 140752589668512) (lf 140752589668512)) (lf 3195173)) (node (node (lf 990879889489084556) (lf 10469507100) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369609413) (lf 882810539720867852) (lf 15369609413) (lf 15369609413)) (node (lf 15772246187) (lf 93464394285076) (lf 15772246187) (lf 15772246187)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 117658683621416) (lf 13355835527) (lf 13355835527)) (node (lf 129204361715851) (lf 102266661453876) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 945860937456959544) (lf 1728595) (lf 1728595)) (node (lf 2023609) (lf 7748542331546732412970) (lf 2023609) (lf 2023609))) (node (node (lf 5301985295) (lf 1080983768276009050) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025331) (lf 1008916279371497518) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956382669815962) (lf 134155384815696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 9002920943954426413126) (lf 8658067521) (lf 8658067521))) (node (node (lf 31338296188949) (lf 102264782405656) (lf 31338296188949) (lf 31338296188949)) (node (lf 33539064504349) (lf 1008926176720978010) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 74772696924168) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 1826977) (lf 900822190524940316) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 105014769303572) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194343) (lf 945859281344233492) (lf 16175194343) (lf 16175194343)) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 1638595) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452263) (lf 12482773050) (lf 16040452263) (lf 16040452263)) (node (lf 16443482323) (lf 1099000917242314812) (lf 16443482323) (lf 16443482323)) (node (lf 16846315739) (lf 7748542335944778924082) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035389081661512728588) (lf 102264245534736) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 100617327796375) (lf 1008916279774150708) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733389981) (lf 134148204101727) (lf 121510733389981) (lf 121510733389981)) (node (lf 3293443) (lf 120953527566416) (lf 3293443) (lf 3293443))) (node (node (lf 3959660571) (lf 7896017195049270280216) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 8265123242996786741326) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 747674509326467084) (lf 16443547845) (lf 16443547845)) (lf 3260741)) (node (node (lf 4362346521) (lf 12214255656) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 122609640030228) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105585) (lf 111057922768916) (lf 2105585) (lf 2105585)) (lf 3178869))))))
set_option maxRecDepth 524288 in
private def p27029 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe34141444f8a52113a131c21704c5099e10b826684cb085c13243c587460f1226bc52509ad107e1d3841e88330e9c20c4417874e105a224c5290891111e2948446889b14a4226430587160c12184c38b06110c2e1c5830a86ab0e241aa434f87120d3a1a6c3890699090e10a8242847f085411f4245842a0912134c21704d10ad610c82b48573086415c447b875211ea11ec21504790f9e1d283e6895b149c25644ab8a4e12aa254c52709510c0e1c58302860f0e2c18342bd84320af215bc219056d0aee10c82ba84d7085c13543e9874a0fa21f2c3a507c90f861d283e087c70e941f1441b874e106a20ec3a70839129629384a4894f149c253502d8bc23c7226fc52509bd136e29284da89b3149426c44dd8a4a137278cc3a71e3114e629185388a6f148c29b453d8a4614f280dc3a52035406619590189fdf085c7f74f4f8a4e3d3a0e3c219038d3d661c58f588b9b08542e6502b8fb21cb6404872ca05304641d947578eae202c813c7ff0c4d1d2e404874aa023053480881748eb720243ad502580ba07ca811c62720430ed43c08802a03f045c1d9501d8e52200a80dc0650b320fa233bc2190cfa19dc15e40ed81da03a401550198716193c0a583069ff3146c37285308a77141429d4b1b96363fe44a9831714393fe61908ff89637263458d8319144140360fd835b02fe069a68cc19501c207ca39ac7770e693436103900c8bbf19f41a745358a3614d22eec5df0bba15aa683c38b02960c0a0d2cd071a1a068c0d28d029a1b34640cf8d0c9a0f344c68381a11a99405e13f85fd0511405635e86c50d4d0ece1cd803d026a3f541d9501387520e8c24550118a4e3c7c80086550955403e3748f911ffe15aa806c51b0dca14c47cc8394a0170e9c2df856a86a30e241a85009842214ea803c017003e022a802cfff2001400e35f86aca00301641214fff8b2e164c36b4ffd841205ca7fdc67d06a13e463748f909ff3262c18a898c8e171f4c3854ff7841e05ea7fac3090296054c04747f5842a163c11f47538bf61fd43a94ff381b609d27f8c20b06e214547f8435387120d4a7f8c18b03853fbe2df80ad04d13fb67f18fe69fd717ac2f3856a9fd3124c25a4fe7812e095a29fc6f10a7d3f962d780971f96095c7f1cf310e1d3f860a684a8876300e41d84fdf83ae07840ba4fdd813a095a3c0c7d30f013f6e0eb81e102f53f667a581348e531f4c3944fd78bfe17f436b4fd58f061cae3b4872a9fa715642ad86889e3f166478f4fd18dbe0e4a7e7c51b0dc2115c2994fcd87360ec62b883b09f97025c0164fc98ae616bc04b8f6d04aa3f1e798873c9f8b035c37386d69f87197c33386d69f83027412a4fbf90161d5a7dec20f1db7039c0894e27849a0924713417d8aee15cc76d417982f207640be4fbb825211ea178c38505e13ee6383877a9f2f0e047cb4fb780660ec27dac2f51e3d3ece05284189f6306340c484189f5f149c792802b030e07ca7d6c45708a224c27d5c76b1f53205c3a94fa783ba07bc0894fa590221cc206bc6790cee15aa069c0d30022035a120c21504813e8e052841a9e3f085478f41cf839e03fa7d0c1810985112e29480f108953e7e052841c9f3b19fc23984da9f37146c1038f970a663e663b987dd8fbe1f727cbc207072d074e1c282290bae09d40e982f29f2b19d40c283369f270e243428f918bba1b5a7c7c5230a0e14ea7c6c52507121a1c36b4f8b8c721aaa0e3c61d02520ae20e2c1c503ae071a7c4c58700a60f4a7c3c0a90abe15742ac826b031e00aa7c2c2491f0708847c0c0751eb71cfc383c80d0e0d1c062be857b1d3a3ac401f87011eb53d5e16b82248e031d1438087810afa3d5a7bfc0f505153df633e86d69ef706ec06a4f798dd21a9a7bbc7eb0e813dd633d86a69ee71a442e5402d805a03e405b4f718dea1de21d6c39b07593dbe34886289edb00dc1124f6b8b5a171a7b4c041021a03421dac39b07693d9e2d785c69ecb08240bb4f63868207ca7b0c3b10b963d7e3be87eb900e1faa7aec5f10515042e0da810b01993d5634986288e9f3d543a74f579d3a00fc1cd8f568dfb1bf440086289eb73d446e94f598cb2055c1834f578ada0ed23c8c7911eab202c3bc4f538aea00f41da4f518aee0b6c1124f4f8cb2055c2544f4d826e3d2e3a187278fe61c9a7a4c79110161c3a7a3c65b0cc21b5a7a2c04507893d0e33d84da8127028c06640918126003c0484f418a4614fa79ec3a71e7917362c782fb00c2090a2e4c5cd0a86172279fc5ad0b953cf62df80ad08353cee0028f36889717b422546b18a5217b422746af8d5e1aec3584f3980c600aa79bc60705413cd6294844a8f1b1f4c3c64f338d7217ec40a87f5902e1fd23c2c80b0f211bd637a87849e63202c3a74f2f8df21e4a796c5af04a91ebe0a681f28f0f1bf43d746f98df21e1a795c795100e1eb23ccc7010f311d2640587489e53040c793c7db0e3b1fe438e4f2582a205540154f2382a6053c0154f218292051c0154f1f80ca090a78ec525080a112a1cac38107293c6e0a5817a9e3306240c6841c9e2b3c5c78c8f149e233c4416682c11ce53c6616882c11ced3c5e1668f169e2b3c5478bc2d7058a39c278ace6905923a62789cb4b08ae248a788ce6d058a3a4a787c05d00c207ca1d7c39b075d3c36018803b006e340a785c2070725) (q (ReplayFast.packedGroup 6 0x29e288fc55904d14476093812303e5446e23684a4a233062c1b681bca22f07fc1b386df063a0e4a88ac389031607ca889c18b06a544460c6840b09b93e461048f9102e9443e28890a721fe00aa886c5ed01e21132878c14521e1442e3b0876ca0ab081c82a510983163fea0e7c1f90e3e1ccc0e7510781ba07e422990ad1e4f3c9c07f510580820332881c46d095144062de8268a1ff061c0df50fd827e075287dc2951f2943e60ab84aaa1ef0534255500f8a62403c34c50f588da1b1426d50f387520e9c26c4f918a2207840a4814720de429c7c850f18c8e0bc2877c40d032a1372876c40521d143ae0c881f2a1d31aec35f84dd21cf078c79a50e58e6a06a2398c4e90e61438e0a68f8aa1c3078c26e50df88da3d3a86ec0b70e321e0a86dd049076942a637f8750841b083485450d98192071285bc389216d38ce6a682491c65435e109853ea1ab117c24550d38de214da868c4050a7214dc0eb86bb09b9433e1db842a9c6b353c1248e34a163084c85850cd842614e23ebc7c10fad3e3e10686f11f1d432e1ca81a921931ccc3b950c781ba03fa862c50f0865430e85283b4a183062c0e0433982fe0ce285fc187031200aa19cc363067142f635e86c50d5942ee05d90b98b961c643f850b78d020d4430bc6170dad09ce2ed8272a16b1a141a944f58cf613d435650b38de61cf411250b18dd614ea857c17f06b606a2842c369210942b627490ab8dba14ca19cc671067142a6378853c8f5f149c3d7469b872a1a6c829c7e70ed941063759040a087081c82945f9a08617e2815c535205605b2853c0cb037d42963a38782a1473c9c29a50a19e460c2284fc68709bd427622b9052a137052c1834813872a415c07f47358e6a204a84cc3b707e5425e1058fd0a12b144482c5093876e10b2848c1db03d205d2847c14b061142362c79088a1171014214508980b209020e7c1cf035141163789044a10f163c12050858dbe0e52841c18d09b942061db848ea0ff16641f3507d8a16083429c507b83c6044a83cc18109ce41de33784c2a0eb08342838538a0e73db4838cf770b9514262848536a0df08240df506d880a112a835c3c707e541a610990678a0614f2832c1970d0e1372831c3d5089141861ea844d0d9a12aa82fc1fb20bb1b8c1ca505b84263d0282cc3b70865415e38f8772a083143482050558dca0e52829c6e5072a41467cc8532a09f1c74080504d8fe617ea825c0a501a91ff63ba87fca0931bcc3bc5047842614f2822c2130a75410e81d8534a083083429e472f8e5e1dca81fcff3011940f62ea85faa0771f743fd50398bb609d281bc58f200140d608087218e4217ea819c7870efd408e33784c0a02317c4148500f8fce1f5a802c2111e813fd60a581769fe7015402b81f29fa3063406481be9e53115c7948fce8fc707543f147218e421ff27e0c5e108993ede00c808a9f4315d48114f9b841205d27c8c0c300553e2e1ea84aa9f0b03740804f7382ae19647a7846f061604a415d4f6f8dba13a429847678ece1f827b0c1290c3a0aea7a8c215201d3c2e1cd8f609a330854808481b87163fd240cc2152009205e0188f84902b15bc7b748118ade3dca407c3811f3514ee291853a901b149468c480b8cf23e42404c3871fe5201e1c08fd090030e6c7db47f98b6a3f023fbc51d1f411f7e01d8f508217010408547d38dce3e2a1cbc381072d09ce1c3827288070e7c20145338a3614ca1e6c39d07990f4e1ce83d285e70e141794275870e09d21ffc39f07fd1f161c08f0a87270e041c9439187020e421c7c381071d1dde01e83ae88d70e8423543cf873a0f3a1e8c39d07a1119e1d0846688d30e8423444c38a3a130a21fc521087d12fe28e84be8e471ddc39147758eee1dd23b3c7770ecd1c863bb872083ab1f7c0ea47338fbe1cca3cdc7df0f351da63ef87c48e3f1f7c38f472f8fbe1cba006c76900191d1e3b487468e331da438c470d8ed21c3237fc7d30dfd1f3e3e987ce8f7b1f4c3de47a58fa61e9238bc7d30e2d1fce3fc87f6823f202408f47b390121eca3f3c811101d1f0640887c08ec320443b0473b902e1cea381c8170e051efe40b87be8ebf205c3af4759902e1d623f2c7f310011f363f987cc8f771fcc3dd475d8fe61d723e5c8070f951e8640387a08f2b201c3ca4713900e1c4a3dbc80d0f6d1e7e406879e8a9b202c2a646f390161bca3d4c80b0f511ae640c86b88fc7206c35c473b902a1ae22a6c7e30a991ce63f3854c8e6f1f942a641d58e720752391c73b03a91c0e39b81d4823f1c8c08f400d8e06003237fc6ff00191bee37d800c8def1bdc00646f38de60032398c1fd0a3614cc3eb88110e6205fc0d3880f0ce21a643ea88170ebe0b2c19b50318ade3d5a19bc383066d0ce61c18338898b147426244c18a3a130224cc51f0931127628f849c8937147c24d43fd873e0ff2200c39f08010fee1cf83fa8a63146c2984ff9840e3fe22efc3890bbd3d0e2928f428a7f148c29f50098a464022801c6c72005400610a90009fc3149c7f0500b842e402a7fdc3891ff53fc60648ff09f6b16647da4fcf840a3f3a7cbc6e51f2d3f762da8fdc9f630e9c7d84fb3874e3eca7ddc61d1f753e7e1d38f9e9ea70e6c7a94f6d8ae63db2817c20d1f1d3e561c18f949f470e9c7d14f89873a3e227a2c3a31e893e762928f9c8507) (ReplayFast.packedGroup 6 0x8da8dec58f1fb11d8613b8240866f1ae43b08336a2eb02642d69174a37716341f251b98d8e135a8dbc2d5033e3d3411251b58b7e10728d9c099016d457e04c85ad07fd449602683d09fb30bd41214c9d8e5604d261ccfd91ed92f8632c9124976f047416282a3236e0892150c2a1171a2f845db916e97cb15e401f822497c345bc8d98be105b6313a5dbc579007e0ed43c18747176e2f945f04bb7858e30e2150cb8d12a20e2461f8bbf17e200ec163811705420bbc62b8c9d176e08943a28729026e066c8af8ca905c618e41bc515f80762e3461f8117058e089430391b4993b30fc4a88bf105420bbc62b82c7007632745db8224993b30fc5f88117058e00ec3a28729026a056c1c5832f1737190417442a192a20e34150824922be2e6a150c117058e00ec8dc8ca9192e46ec637821d022e1cf43a28fbf0e520a8409b860b0346324423f8c9ca37700ec1638117237232a41c58bb704461d14394813502ca29741718c56a37315dc3038223054246de7df873ca19707ec86551b5871230463a287430e521f9409b8c110c5146ce16482c718152f962bc803f044a0b043328be4987315e401f83b50f061d1c11282cf0cca30e239cc95107120e34118822f0e721bcc2d5809504d546c61c491af94be29841ad89b8a35b058c03b51a586ba29828c5c7e50fd930962128c24a1530da45444c6983360dd262fc09d21521fe25ebc749046d2f361f783e6971b2e342bc8bb78ae6328a5c6cb8d23252ea61da8f5f0b8d2e368d289511752091c5e68b8d176d2f365d491a512a200fc12382cf23152ee6009802101a92ea68d2803f22da2ea462f8bcd176e2ee48d68bb117ad317e5c6803f22da0e241c591af18be46b46348613056e0afc8c551afa2da2ec424551ad85b646b41114b8d81ea25440868b8d2353012c7dc4ba992a209245d48bb7021a2e325d4d16d17522f345dc8bb117ae469e16d91ad0fbd2ec61c4838b234d2ea64a8824917620b6c5d44bb1821a2ec28d3c61305be0ada5d8cb950cca2ec25d4c951049200fc8b68225021a46b45d451a5a2da0a4c4a88bbf19222fc401d91a52326469c8d68223049246a28d6c605229946ae3f28626a34f03d414991a5007625448ae8ca905be315c12382230e8a1c2c8d391a9821a2e6a8d3c04b02c201c28d2c2bf23470b6c8ae4f558c0a3d528d0c5af0b8920462d788109eef3ddc2e34753813a16d421b83fe8baf025c39e87450e823cc438b87eb04aa02dc01685c70b96175c36d875310113cbe79783fea33f046409a51958b5a46528cec69722f1466e3028626a333025c04c8c2b230632127dcc033076a3ee403a51978dea1de41da51958be2171a8c9c38d050d46460268076a31f00ec0b0824d2281463601f918ba186088a8c4c04d02c201da8c3c2b7056a156c00d8244a2bb0e241c58ca922ba30fa8c2c097016d460e1c4838d22f716fc056826a92a345ec4a85181801e0f128bfc5b507fd45f623587870f151bfe37f8744a2f70e2c1c687f4a2f315cc1128f771e7d45de00c80cea2eb1cf43a287410f0a1c5c3f583ff016e11542e35173857e45be2bc916ea2e3059c03b516f807e45968618224984b131c7cf4c1b80b60f9a608c19b22c92f6e1b18a7e942b1bf43a14951942a2f6c612864112a12f6e4a882bf17b600ec11287430fca45bc3038c1b182145be4a882bf0c4d45b61c4838b22d704a430e82bca2d30fc48b3c04307894596345837a98370e241c586010c0a0af40948c1aa2c708748b0c9d5016d457e0868286a2a70e241c691528eaf181c08b915f0eae0a828afc319203b04d480e8626a2bb184c15b515b86b62b9a8acc38906e9455604b80ba9fcf0ccc4ecc5af1fcd2756389874093a727544e9835d13b1454e05182629e9700ec09a8f4b0445305601f83ae96c7182c08e846a930f059409a498193062604271898692a330546088b6312a14546112914d8c4e308e3f28742982b45444a8c38b12a2297250ac573184525464a88a150aee453250ac38b12a20cbc5ed8a150076056c8a981350e52200c60a8c1122aa30948abc6070c4d45563328950982b0e241c582b70c02184c3138c24942b0e241c58115022e0ad46084951a2a630544a881eb03ba05da4a8c951062a0c644bb495192a20c5c50a515396c630448a8c2c717b52d8e1c4838b16c5453e0f581dd02e945363328c2496c70adc3098bdb05b630923acc32d02ed08f61c5838d00b208f239dc367100d0e0e1c186710e750bc61ae81450c8e0a5418782f1100e1d643b548138406204a496c92d15c72b8c5a9845512552b8e22b8451124924b64968b5508a62d8a4ebc9d716060d8c57150a5807e0eb485282208c2f186c30b514b9ba20b6c7545149807608728a3c6f1208d45160f084dea28705340ba41c38192082c0e1514180ee3d6c111513f809600cc03b8fb9075d3ce60f9911d1e7144f60cb868709b544ee37386390cd1403e36e900ea2731bbc334418981c2038c01541878312061c89bc08300fa00aa82bd057072d44d60bf8671066d44ce36e84e30a6544c63778f40a18f081422990c6a25f191c0a282f28ec71d6c3b1512d8e8e1ce2895c45112cd0aa6791802b05520c1a4f8c45113e144a68938ac909ca273a893c4e309d22722892c157095940ae100902a929b138c4a65123840205b2890c13d027e))) (q (q (ReplayFast.packedGroup 6 0x18c41948668a5a7187424552d19e4a12aa967c46f1fc14b3623784a4a59711bc7a7453f842214fa964c18d037d23b60fe88eca58f029c13352c589be078425647358cde060434c8735034d4b0e2888432a58304647a652bf86d2272a95ec33b04c94aee0ab830a893b051424e52b988ae241e2288906a56f075c26d52b589d20da47fc45f988a208042fc52b38a0614da4f8c2a713e141460f0830a8def1c1c37b47c58dca41443e242f38eb60bca2fcc6e10bf117be1ea85eea56304940f952af89c210a2956c15706112f5e5eb873ca37f161c8df52ab83b212aa6d7cdaf059236e294ac12525294aa60fd8369100d4a9e3e0876ca54b114450752a1806e4a848c252a3806e000c950c9d504412c66097816883930cec17341ab835607240d64b1585b645ba398c6dd0e61245e5a180650bda495a47dcb15122e114c58c48f791f623dc47cc45111f14a7e0308242a53b0284945529b9ec20c2a94cc4fd0d4d4a5e0cb8354968701941204b419682114c5a15295867a0aea949c4f708da1212948c47f09494a3e0088019011d44fe007913ea51b0c74501528b835e0332944cf5f1f994a1e0b784aaa50b1dbc3ad912ea50706ec06952818a1e144c0694ff99ff23e643e240bda23a11ea05cca0f129e12bc5054003817a000c05c51bb87de016c8dd527f88a62ae293ec18b06a149ee54a8451151d2a2693d836706b22a2293dca7f06c22a6293cca0314260d7450052778146034293acab315060d74546520fa41e01d2939c20b037949c602d83e4a31f181c08b82a29873284c4d4836914052ede00c82668c17182c5db4757806e30e2169c2d30ead436628a90d89e1715c47854f5585b23d5240cc2cf231d1cc61b08730847b08f440c524b824a492a419c1fd106548de2729236a4df0434882526d806e0882912c03b24493df61c48f7ca26b00e41da51118ae23cfa853c511214d4276102909ca15b0d8c89a50858a0614e27e0c4ff222122ce0fd9084915b07f485643b187360ec23e2c6e50f8921060738fc0907f210441f88ad06b6212a41fc35d06d220fa420c8a911660d8c420526b8432085c934c37706fa062c1aa504b808a108c82552679466114c51b4f2d812e3cb2932c4c70839498e20480eb089143e632c90f8a4c316242c586d68ec3163c3b051698afa45a292fc57d1e89497627d846d24b524a65af892908a62d4292dc18d09b549662db841ea4af16441f2525580be07ca929c2d5058a3722928c20b01c607ca927c329047d175e2d785d69a1334a46848fc91ac5493692682c705b63a0a926ce0b0592371a6e2cdc505920b1c6fb4dc59b8a0b6c73e50259ffe090c0a49024a497079c0f292498c2e0aea923c52901ce07ca419c4e50a6120c641888330ad549162f2856aa1a313cc86852438d8e3cd2407c6e5101d49060518268a47f1afc36386a6a47b083c406913721d71494875523b8416032476d49f98baa473a4fbc9f708a227e291bc181246d48e60fe81a6a46f07f40d450af83f642ba91ac7e10eea3e5a919c43716dd48c6291852516be27b42748b60a45f0edc5ac4b6389262d8a916c451153948ae308847aa45313842434f4d80763d341115227859e27f2912c2cf0445488e02080592419488601080130199487e00083b4a43b1f7c7e387f8a31300bc8c451f78a4e14a48fb51b7807646da4c3c119130d486e020810d0119486623d848aa42f0bd415c801b1fb1485600d8242a42718e41be52118a4e14a462d901b182d483e3a48704a41b0434045514180964502905c5250a52029420f520984ee0a1a903c5250a52108c7d9520597fe3eec5f14f29840a3ca20b5c31d02d61cbc1c951278336449a40bc04b102d480e3c187192309449e291852509ce449c5625201886e0f428ffd1ef076947f62a48626a3f7280c8fcc2070dca0e5c7cc8ff896ab0edc5aa4caf88fa2ffa5d1cba307c632ba851c45301ba08148518100a3ef306480d8c82a3eb149c2948c1f203632d28f9c059011d47c6610901b196d47be3c1871901752d76291852716b611445ae51ed884a3eca1e8c0530b0e0f428f5c3b7126147a60dd86a8a3cf16b425d83fa87c7149c294805b07da0f8a8f2c77f075d478e2b0847a993b32743c151e1858e04d28efc5250a52477605685bf083d476e15f868b06f1474e30982baa39b1084245513f803203324d0c45113412e0e171837696fb0cec1bb49818a4614944c049a78a4e14947dd49a5849244fa4d1c6ad05c61a9a4a4c949134e268c27489a4934f139427389a684e7037c139493f8a4e14a45c191cd16fa474c229893ea3b307f48ebd03b0a651dee25987b70ef5475629185290a4e249c5ad8453169d24ce29389330a4e14a48ea845316d14756291852716e5474e29381f103be044c0448b5ca3a341341cb51cf8dc2115c7e7903ba07617ea8e6c1f10a4e077c294845108ae2d3c8e68938970707c4291852703be14a45bd8b8308aa2d6c49e91cd8112044a826d04d0ee11cee10386e50cde138c1b3873b20a7414c34c51cb85ea0cba8e4c72b026d3eee1d48fbaa38f0b6c11151c580b60f8a8e1c687032e0d4a79dc5750ffe200c7df87811e760ed234dc6df0cde1a6a83fc57117513fee032907e93e30dbc7fd494d93e227a24a4c949129a252a7bec6e91ef941ee0eb907aa383084c89851bf80a6) (ReplayFast.packedGroup 6 0x47662c683ef0b511bfe37f821c949b1b848ec49b3949a139c4d953119e4248f297cc14d02ed4bb601783b49eab15bc7aa52d78ca24be2966c65325ad4ab632892cc8a77084429d526d8ae649b284dc6532135496e33f925aa4fb1a0493e51098cb24ab25a1c59916853f063418fc086e30dc48844f39874a3ce2952c5ed0bc20a2248bc3211519164e2c989168bef17dc9a44f5f9ebe0eb2901d2030769495e0c681c28da7105c05745f78da617da916c0130036023a82fc5890afa16a22fbc5f726b5413626581988bef4d942fb4d0f8ad620a444884af1111268e01b90b88bef17dc1f886bf20b617dc04489a309c20c3434582bf0d8e173c366866507de1aa497683570b4a0a2482f8d0f26ae413443d8a9512c221e42578feb259a2a42826c80f209a272a82fd05f231b2aa45578451156145fe3a5876ea04316dc20b4e31951a4d0c4e14e2da6223d3a70dc015003a023a70ac05b24ad36b60b781f29b570f5487c4d0f9c0a3b3c6878efc9b0b05b4397838e9b07164422092709af701649b34d4b83c2136a696c0ab09a20662695c579231934969528a109a1f15d401e90210c5517de2fe85f69a1738c41248d4a9a0b1bf4681caa5245a2a8a37eca8b101e2a8a319c633049a091c69246339a7e092471645f7a69218cc34582bf01ea1b1c35f934f20b618ec19686a905120b7413685ed04f63c348bf85f71a1635ec68185731f923db48398d2d0e86152c37e4d039a1e340c6828d2b0fbd35ee15f8d7b04923f246d68e1502c6045c3ab4d7b857e09242b982251b0a35ec695c7430c0e1f943124d0b9b06342c7e48d2a9b07360c6d5856f21724d2c70d4d83a696360a2fbc6c70d7e1aa41ab92ed128a173c82f85f71c9339241248d628bef2cf42fb8ab0a2ff268c270830d22fe280c4078a0ea60f288c4078a36a2ff17b482f8a39a2fe28e2952d2a5141145fe51b845114653f8e7e58fe31e59458e5138a2d08a228ba82ed05d1699399e04e917e9b5739346d58e670492458a543ca87152d255651a84af12a93d6e412885f095e218a319c6330da71b5436386d30d9a3f5a31ac03100e63d6c11246338d8e1afc31a86330d52120c35646338c8618d41b983a326c21b1c35f86cd0d4e109c9a0847d0cd20b7431993688c6b1afc36393070c760dcc9b0935b0d7e1b3433482dd20be4d0498a92e307e60a242f68feb0c6a4c929b4cfeb05114d9e2c98240a6cb17b414453638b2609fc12053618b4a4d6a9a6c24926994d7e3038628a6bb181431443ff8f220ffa9a5c24926954d6e82f8a9aa6b334ec1248e2893270d6c4c95357952e203c56551d78dc2475a9aacd5f0492391a9a8c24d26a14d4e2f28f9f26254d461238d20a69f09fc144534d80963e029a5c04b268d4d2635f86cd0ff94d1e2b98f8180623e041115163812e458a9a2c573044542e62d78097217202da97dc57102f938f6026804b1c79417e36386bf0c864bea4a5d345151525164a5894493471b1c35f89a2a09b1b8c826905e82e7083c99c8172a68b27041ad8a80932705fc8654945928a264a9a1c35b15052a1e54389cca683005401180d4966706042729238965b2cc45968b328c671b1c3668632a67f1b8c1cb533d8af2429282ec45116892cb62288b2c8ffb18ec33445f78dc617dc3fe905c950f0d6c543533b8182031c791533983b207a40895337874a0e8c1f9494b928a07fc0fd894aa66b04a424553238cde060427384c08ecf22b43b38338a5cb064499145ef8b2217ba967d2cf25c94cce0f081e9015e3c82998c4f90d4d279e2298b2c8473014c11c435f86be0d844f341ad825e06b2997c2d51c1539a66e782c71cd14cb61038534a5574aac7a0532b89ee4862974c6cd25d249128bbc00f22ed038e6af80e31d494b1636386cd25890e4e3718392a6530b1474153279ce60b2476149df86ba277a992c59107d14c8e23a84dea643184c15c531381ce11227c1c0311f054bfe23884a8928b081c0fe820112892c0e5818aff09c62bf2951c1a12545038e0b08e0480cf038c0a98066a5a34b7496849e186b20d941b389e09327264c0fb89e4a193184c98941ad86ca4bfc86481ac967b2cf459d8451166d4c7e2b88fb8916322c44218365112d4c26050809f03e53d8e36a86d326124b1c7b1531d80be0f9298dc5b904cd4c6614a90f0a50f49c4943531787520e8c2425315801e006406a5313a5b6122a988c15725b60c2a987c1e306a94c3627b84d6a617141c8a3450d8a1a451a584c4e316114c262dc8264a4fb0db4157927ca4b713ec92d46338c66187a983c6430d514c1643f887d0ad54c0e114912ea60316242d452ff83f60d941c9509b864e426a4dec9bd13720d6c52f4f518daa1b1c36986cd0bba3d4410b821925ed26f61b2835913794bf6183830502a6090297dc50f0d4d4bde97b830aa5f311bc2544f4383c23d0a97bc1e106a94bd6239840509ad4bce1538350a5e314440e252ef842a086418252ed8d8e1afc1b986a8a5d71f0435c52e987aa4b32922c5e924894b9e4e68369159d4b9696e856aa5c7005c01280d4a5c30dac4df525b88e6496a96fc19706f518d636386cd08de18d430f4155895212940aa83e4a5bb0ea41d284a4a5b708641d4861d0ad520a641388290ad5224644788910ad54b660d880d4a5af0aac183509b8556426a96ac6bf0d9a)) (q (ReplayFast.packedGroup 6 0x1f2633f86830ad51ee62f08f348f6f15dc34a82d726b91e9e073844c8f47147c28d8b5a8f3f1b3422084ac8f2f162c328856a8f2709dc5a1478981de00aa2b6c5210a3e146c9b98b7a8807148428e809d0b6a100a2a3c5210a3a147c28d8b8107aa2dfa277c79f0f25116e02d83ed011d116602183ed269d04b6221931c80f315f4277812d00f2329422c845b0e7a15b222dc5510f0a1ea41fd8c87184a1e2222cc12d194a13bc03c8bc10a8e10b42a885210a362fcc3ef82db0e8a1e9422d845901ea17c43cb8c2d17663f223cbc5210a361ee420284f3156d151e09680790a42146c2a3845b0f4e1d1c2b647898f42324a2a3c12d194a13bc03c80f9173a03d428d87970a8e15b63ef8bf28a8f03e45ce8c9907de320401b80f50aa215b4290851f0a361cf43a291750dea1ea43de8c87079e1e8425980491926056c9328011011513be0968079193e32942778bc108662aec65286910ada148428d85cb0a8e1e243d1845a8f13148428f851b01ea03e45ce879707de32041e684eb0f961e223cbcb4b262a0242277c12d00f2329464f86910a42147428d87b7190e10a41fd87970f261f343cf84ef08b6066c07a80d28f6f029409680790f6e1f245ce4abb95761fba3e4c10d0082327c6528691170e155c2aa851d0a32146c7b487c9220a4a2c085819b1fe613bc5f9802b0fa200ec16d811523912aee3e784ea8f93148428e851b0d5e2b3455d90d115911ede03c812d193e329428f851b193213ac3e487b70966058c5f94bd9814a03423d1c7a30f9a13aa5d9c26d05151ee628e851f015a099c20f8aa113462af2096c7b9202204b23dcc0f50ada148428d845b21b20eb23d0c6050a3a147c233479d80b21d82275c51d0a3613aa386c0a5005512de28e851f0c0a12dc7e644eb8d2213aa25bd03308cd0ff628f851b02c612cc9c387a90f6901e69c68cab00f22ecc25b8c6b181a148428f851b0afa0fc467a816509661ed43dc86f50f4211642f89385271232ea03cc4b718d64e346558c0d0a42146c017807908b217c4167824d26fa1e3c1fe87070e7e33fa1fec57d231232ec1f5937e80f312dc635824d0f4e1c343ce8785096e31ac6068161005e4e3465585210a3a462403c8077197603e400383eb17b20ff492f842319914df63a3802f059e093467fd34519fd027e04f80a51e690fee290851d0b5a0fea25bcc0d26fa2ecc9c184b70f154e0e9be8bb3271a32ac290851f27064e34655857d26fa2ecc60685210a364dfc2f884590f4612de3dd851f0a3633d40b184b6a6ff4e242d4858d19754df69c68cab0a3e146c021938f0f3a1e8c37a87bb26fa0fc49bf808ea723010c1f8808ca71f4e3465580430a42147c28d845908b617c407a857d07e202442d4905f23b205bc98a918326b62dea9c6cc0d0a3e146c67a87770efe1eec258538b8f7612ca9c4c5210a3e0f342c085a89e573cac9c3c51d0a3e0464234538387d64e0a7f0c64d1fc14e162f891d8a70732ec9c0c04d079d4dfe0ad84b319e94df6290851f0092016c1e78cba825b148428d812c830709248d4409b9e62026c12b81830de54dee03e8ff6a6db16b420052fb88ae115458947c5840e1f125a2c9231696114c5a252f58716193c36b51b5815a46d21f2c06507c94b3e1088538a3d30dcc3574f0f8b42166c2b542459e1e09121f2c59907c946867e38224a30719542555101868644028a8c617056d448e2bb91508c2b186430a86d6825b305486c845880e301c40969148a1ff163c12150d98f421df2307c60f0c1a1b5a847c67f25e940e633e835498cb037c81c4c6398ca318c0f9464b8c9619242b5472f86421cba81ac20301ba1b8c2ea84552069415e195908e8a0b141429b4ff18c9a3d261ea8f8b1b9707a42264dbba3663d248af4101840601bc82b81008e5f01bc891872f1f2d35b62f6936d089530de2cf8c3690171b844054c378b4a035a5efc6e70d4d268e1ea910c9017081422b853489471a2c10580f50bc221040738f350b4e47a402d937b050a128c7f88515080e43648bd843306e61634021857d1836023c87f864d0c724b3c94d82b510d6202c5ef82c71af2384c4d18dc097bf361c7288e8b134700dc2b990b8901715dc16482db1b9635b44d18dba8947039c9bd884123d2169c1d285e11e6a14a437485f101ea163460d8bdf094615ec3268f4710163f1433d8c0780461072251c20b186e128c0df8c070d4d30de93986a9180f19e478c44a38d3e06cc36b84a303e52f7e8b4868b03361b2c8c186390d520dcc6038c3717be33f616d8a64980f0a8401b8097016a1c6438b87f10e8a301c97d91a0980f301c3ef8cfca6f704348f4c5a701ce178479a820b022648ec8f485290bc24df492f937aa3d31b14374865b23d21a9a9bec6e910161b5c33d8f9ea6f702c415053799cde0b2475853778942018c1f344798c9a12aa03dc47909bd01e603d800100f14dd61b69112a6e71bbc29b53718b2a1b5a9b7c21505054db67f78282a457123c9158486a6d7080c1ca5369a6ae111a9b2ca6315160d9c55353618752121a9adc08d00aa016c226535787ce017c79a51a594be4694538534f80b602329a4c3670dbe414c88b53438a261aba9a0c59d0b46035a94dc15721f23d3c5a1929a8c87190c35753258b42166c06b5315842244c209cc20f02ed04ce09c80050265) (ReplayFast.packedGroup 6 0x11968ef8c3519f216bc2b98bd5012e0cdc5d7803719ae15f41f88529237632dc1ce85230a4e14942d4892d0ab2156c2c0858f01ea107c61080b700424a3c029870f08f624fc379854d08ca3392306c0970a4614a43a287410e2e1fac05b8f6701ea2b8a2ecc4571479175e21b8493169d0cde5ea871319f615dc3cf8cc7066e00dc11087450e2e477c61a8fcb19ad0cde8ef8c35012e18342bb8789006e2e2c29385190a520924610901b196e0e7438686fb016e33e466b870f0b5e42e42eb8fe51fc6026c2a686930d1e1a347b682970bb2161419b47cba1ba20023cfc71319f615dc5ea80370a4e14a404c87cb0492308480d8cb711761e7c65048bb87ea01a45ea81f103be14a438688bb19ae044c21b91ea917707c40ef8113085e248a3e5c789006e08843a2870b0e1a01d2389c7130f13149c294804b009a47c2389cbd50f12331c8ef8c35012e1f2c650848119ca0e84389478997aa0e7c04c87138df615b460246fb806e1bec38987888f9700dc2bc879f90021e0c38c8789816e1c3607c8cd68c2310dc60a87790dea1e141e88c210b1e01641208e6704ee30d21ffc3ff182915b608c81170ad9183630386050adb312c4d38ce489bf2f5c11044db89d207f480744d790163e6499f44ad8c9a1292222c63d0c5e15aa209c58d07c101e620980790a42147422284ad0a062daa256d37308251116209844508da104c03c84f10ad9111626f81d709e2136c35d8536832b0654640444180821c32209c0790a42146c55b4411a1ca1a6203cc079088a234c20884130a3611042028b4a8883104403c844511a6146c209844121d111162098079088a147c28d841116e5111627b90ec882701e4209851d0a3e146c3778b808827104403c86bf0a3a146c7f88b5e88231bbc03cc07916d21e2420886110c1a104c5ce83d517822dfc254441180f215ec208444189ee2d2a209c44508261e245b484c7080a110445d44118f1211142568b690a32146c208846d11760f5445f44ad87520e9c1d287ca882349144618c250f9215ac2088f3503de12b436b444588261e245b480790a3a146c23f84451175104e3c48b690a3a146c20984450f1201e426b86111175135e5b484130a3a146c5af851d16d2146c20988dd11b61e2426b924516ed135e2bd8078888b0f545af44138f12104c23684d688271e245b484050f3e078c22290f508251e7e202878916d21e7c363844108991e7e202878916d2146c23684db03c21e7c22683d516951e263c48b690a36147c28e8b8100f22ecc20284d7090210a25d9cb690a3e146c5b9478996d2146c28f851d0f122e025b4c53716d213c45d94b698a6e3d040ec81db20c213c46064b49832e1a1c1a841ad863a06b22a3c58d183512b6362849f1691104e0f781e90a321b5c209844187aa2fca209c4ad099e111a1eec5e907ba113203cc5470826110403c84130a8e1af4278910303b214e2469c6bf0d7a3d22461c55b0abe0f7461244df89e214e203cc4130a8e148428f807909e22d3c8408b6880f3137c209854700f2147c86884f1262e14dc29c90e903ae076c2088f9d089a230c2b583d7168d137e20985470d7e1106278853688271104209848a8883104c26f854700f2147c28d83a9088211b44698473248a111c5bdc4c7091d11061d484df0882151c03c851f0a360f541eb88d30f9211cc922856b08223cd40f184dd0f1313dc5b9441389be11042a380790a3e146c1d18b7b0f120f541ec88d308ea11cc1de802b248a104c0758f348f130e8c28f851b08da234c23a8473077a11f49228b87089a104c3c44b7b8a3e146c26f844107d622ec1db8b72919b0f5487186cd088d137e61685210a36233c466851f16f611042a38079077a0fac26f4c81832200aa616cc2d0a8d31ae1968668985b146c290851f16f611b424544df88da4ab488d84a70d8a19540f08f250ad6105426f44418a42146c2208b528f47102c98644418a8e110423687a2984b4914223844d082207a48c1856a980f178498044418a3e146c2208b5a96ff07840f4924309bd11062a388bb16fe1b343638441228a12a25bfcb7f0a8e07a479a840517e7146c5a54b7f91760f741d2854700f2146c25486c50ca22d2479a8411117e15aa5a4c1e30886137a45dc4a7094a07a4366844c8a8f146c28e8b4911b614845bf851f1702237445d807917e6151c9748dcb094d2fce5a48bc18a3a146c5af4b7184163b6a5a4c51f0a3a2d2445d8b710a0648bc2424b718a3e14745b84b498a4214745e08bf316d62f045f988bb094a14745a44bf3917612a40ec9084978322ec35e8f4103b2129c29b851d0a062f045a4c3d516912f06290851d16d52d66603856a917722ec5e086ef16b12ece28f851d0a062dc25acc51d0a3e4acc5b845058dd6141245dc52111762f045d983d50a3a2d645b54bb3a262148428e81d903b612ac35e86cd256611345b54b598a06420245dcbc100f230945f985030a6e14e435e86bf03b20ea4290851d0a3e2d645a888bb08de12ac79a83dd176530960ed8539181b140c5f9c51d16912f0628e851b16be146c28e88db0a422dfc28f8b81075201e42a392e916ef11340f48b7723063e2c3668651088e2ece203856a973b111c22486cd03d212b25c3c44708921b1c87044d789ae136436390e6959345d47b64abb832e427a3e5d2c5088d)))) (q (q (ReplayFast.packedGroup 6 0x15dc60840bb85261904173404f99de0e241c5878919e6013c623861322e60ada027c04f01620eac150404f809e30cc2d78571073625445e88039012e02ec0cd91550e1e1c5c798874513b23cb40af82248177013c6198bd1017631dc04b80390b5e15c41cd895102623cc44ec8f2d02be430c7b6415f85320a5c2a682330de504c61c4873d0fd208948ed825681773f9c1628f310e7a3db2028c68b06ed013e027803922a62f42027c04f18ee0e341c4917b198630048a9857117a202640cf91fe809f0e341c4917b19861e24679857107560e6c4a8838b22a62f4401c80991802045c027879f0d4a10c467581a113a2276c89a822f2091013e3c48cf3071a0e248bd8cc312a2454c5e88c0104620d5c5c481eb03de0dfc0ee81e5033606fc352823518c60bbc28582c305de045c04c80390b5a15c41cd80bb0e1e1c5438c8fbf0f0a153437987270eba1fc414f840122be19cc3048051009e08ac0989111030a176c0af822d0fc508d63528389170508c61c6838922f6300408b915317a20d5c3c48cf30756254411886a50f3e1e9411a82330a151e961c6838922f6330c04c80390ae20e6c86d450b89c20e241c5838d15ae2b4c56d8ad50a1619c456c8207201d1e7e1c4837a846330045e8895103ba07941c5838d086206fc67581a113a208c44ed47898ae20e6c1c4838b071a1e24619917b1986454c5e88039076202643bc877f0fca30043cf82bf05960b646238c77056e158495e479f8b5a25443cf8c4722da466c670479f9f7e181c08b854d0de608d479b47898ae230043d283b10f3e1e2462347a5980215c41d58b8d188e3d4c3cfc2cb0c0e46ac3bf47898b5e15c41d5839b12a245b45c68c0119c200e404b83b1023218143bc86f31e6215341198f2c8e470b6c60047138c2e0af2386c48f24ca122a37fc6050232407226cc19108ea136237dc27d048118462bb8f568397082c0e0410381ce41841ea933907e6108c98940fd81fa072c081460d870a04f439145f3933e26844ce45cb8dbe060427390ca898714cc3eb84c28adb15cc2b645b38ab2158415d92fc8b6320b4415802a8b030d74541456d806e2b2225fc21726dd118e87c8b4322110c8e1c5814f25620a763278306853742fc0de422d8dbe0c8a10ec38b08c608b41509199006e2fc414d8c3f22ba0b6c10e8a5c853725441c582c7053a297414d8295045208bc43686fe853b0e2c1c68a4f052a2942116c2a1057e08b47b68ca2845b12fc61f822d022e2fc2116c73d006e46641c5822d10e60e3452889510de608ac4ff422d897e30fc15f846312a20e3414d82ef18ae0a7463782e317e20a84654803b23321f7c39e822d10d208a4427422d92a20e34379822f045a27ea14ec463053a0a6c1c4838d066630ac7f7915304ca32146518bbf0b560e7c2b98f6d006e41cc39e874706ba1ce452a44bf97e20afc10e838b071245ac6488119171a07ac368838d050e0a2464b90d7095229ec25f8a78843b0e2c1c4916b192204645c6895103d61b441c6821d04520a1c1448c9721ae12a452d8a59097f328c2578756843b0e2c1c4916b19220e844a88b8d006e466408c838d043a1cf4379822f13f5118e4a8838907160e342318bf1054200ec8cc8a5310ee08a411784bf057e087439e86f3022e046461f916b192112fe5f8838914be0b1c8d1446584522802231c389071629ca215c5731eee49b212bc5af0b95050604b86f281f7189c8c585c681ef050407b80fb1942148c2948cd7066e32dc12b8baf07e2043449643378a4e14a41f5841284af03dc07d8ca1240e331c66b8437028214a412b8b552465095e07b80fb1942481c6638cd7086e148c294833704ae0edc5a94257866e03ec6508cd704ae15f40a08457102e30842c783ff876e16a219bccd70282148c294918c8283050412bc57319f105062f880f701f632849038cc70282095c5d7803104421d043f58f6b19f1095e07d8ca101ee050466b9207198e14a41f183f1196e10dc513414181f6328407b8cd70be2481c663804519f216b42e387e90fde1bd43c287a502822ebc1f183f1021a32dc046843700b20f44610414181f6328407b8cd7240e331c29385290492308480d8cb7086e117473380f5241230d207dc0fb175e15e440090a50f0609343a38c6717ca199467d82db180903ee07b810d19ae14a48dd8cb700d215e401f80f71716148c29385190a4a03ec66391df241630d42d58cf91e160ed43bc877d0dea1fac7b385f50be633b40a0825708a224f44a08493092a19bc97584be84af14a48dd8cb70a4e0f4449c8c21092640dc9118ce5134e40620a0c0f70162148c2948f29023f115455b40fb99ae14a48dd8611196d03de5c585230a3214942948bd5006e0cdc5d791bb196e047c6508579076a335c67687830e32050407a80fb01ee095c663842b013210dc49980bb07fe2dac5b68495092e16c42d981810a5e1f8a12bcbd5006e047c6508579076a1e0c38c81410efa1fac8ef8c3501ea335c291852919f210cc7b38fad08aa2db20a0c0b7230a026461a91df198d047e19b8baf22d210bc19b8baf17aa00dc1f880430a5246ec65b839d0a4614941fa91df186a33e466b80970ae616bc3068f6d08ca17c47b387e90fde3cc438b8257016e02ec07a817f23aa023449480490cea1bcc261856d052e0504231811f0f85) (q (ReplayFast.packedGroup 6 0x141c2818823004a005c8e080ce835b0da42e5402990f600a40d6835909c2226427d90131136188443f43598a2606b60d688d91046143c97141ad908a158c2ae85550ace00a441881ff104602c427083a307521b7c0d683a7113500a698a88d51132226c41184e10ace00a41d28763057222942d8835906ca22ac1b888448ec70cac3b143a591aa226c05884e111b20d9c2d888a5104221141d288b8904306dc46145b18b6222e21d2c369074a4cdc4658089220e2082430c209037a211e0f081769047292c44145b1874a232c99b80891042218422983150f89007e014801f004a005c4118511119212bc2d848239046211a44cc64120250e9e320848a874b0e941d388992626208244cd09d13a6235a446c089266d221e33786df0d3121fe2b385550ac6157441888d111b219bc9a4486fa21642b21d9c165076520f67ea83ae9077079c36b4791861a1cde327830489b710dc89a879122bd12f601b8099216511862b985ad225a0892227c2d705aa38421fbc8bb11410e6644184610732113c43f802507460e9c1fb850f24de10c21fbc3a30752121c28184f706ae0e8c1d383a907ee3b2c76b90130c4237ac25e82cf0cca3a7225ec83d1146227444f84bd09b50fde1d183a9182a45bc3bc8f3109160fdc39b82c1058e19946e947379b920b3c3328e6e87ef159c01483a705760cc419d866507ee0b3c6fe8fdd1b7d0fde7518fdd1ca90e661d183991d6e30543c1874717ca0fdc6f082cf0cca3a52230c3a90746144424343f79d8a1f7c6f04399889e21bc1cc883b06ca21ea1ccc3a3074e0fdc1cc8ecb182a1e0c3a38be505aa37f21fbc3a307523b5c60a87830e8e2f9416a8e0c8733113c44383990a2222621ccc56700520e641d183a5074e0ea416682d50a2237ac9298dd31be615e460a82bb05721de43c08abb17c20bd437a88c7118a36dc230858707a20fdc39b488791ba221c25d888c910f0e8c76c8c150f061d1c5f282d51c1d113e8b983a3074e3b2c1d28ec71d9e10dc443844f13ba274c1454a4f806215cc7bb822089bf161c26f4a4b87460e9c2164a3f89161a9424348598636216243fd33710fd286e2b8880093c31b1435d86688ffb1b9c3fe42398b0e08e24eec3a5074e4c4a4edc2051e4e14ca4e9c3a5074e248a098c1a90261274617e8242935b0b1c69749a1895e24f44654977895e40aa4a0d007266d24fe1d19360904712bc411493d8c9a4b7229dc6eb0a75113e2f683a5074e03c4227493983c207640e049238bc2111a46ec18d21e51ac607886b091b708240e0429d854e0a72461c32b1fe920ae4158a368393072417548bf8412445245dc3690455228611589e122b521de8b78e9a90e73aa41668ec28ecf278c59a8767164121b688592a890d33f847b09018905b436422e482b935a4ad451d47f388a2289a3e1c4fd083d1ede04193108b2b16543268c1a8f63133c24647a5863a0c4c50d479f8cb238b21afc35f14fd1e2670882c91b911d8e327913a8eaf243493f8aca8e7328fc2298a4a8e4704a47a747158c9a4bfa339c62d0c6e15aa074c38d01d202ac0f946098a2e131c24545c5a5ca145a2a1c3a507b64b2c2b545098dd6142229ac039012e02dc38787191e621e0c12a85430769142e07387b888cb193425444018b1e0b121bfc24d174d0d861268d4685b30a1457991c115e20b641428af3011225dc81b91c115e20d8437082010a6a1f6c3f983ef221a40f45764361895e2bbc1f790f885b3114457683ef22190b160a5929e853f2814481806f12c50a6632c92ba852b0f543d3426586c20a5487d876321e1092e0b39190846b012c1259170846716843254231815a16fc133422fa7161e2a116c6052245003600687b108d507be16d875683530b2416b82db1b8504c609882c705aa39da098cde7058a373205dc64f20ad01460bf83630351013e0278c7700a202ec1c483770d961b0c05ac6390d4d01460288bd1009e31dc0dd813080a30e341198c33012e00dc677823103de1d1438b80b501ea0e2405d804f18ee08b42b987410fd60a342f880510b8907be677895103d607bc0ee81e5045e49b467982470cca318a119ccef006e15cc1168231009e31dc05d8389071a45ec661837701321a2c85d4231809e31dc05d838918d108be3918f6c845b0e241c685af0b5a30cc8bd8cc2826302ec1c4804f06ea31da027c04f043a07740f28357026208b424181c0845b08b405d91b0845b0b54600422b93a627841af89dc8263300405d838907160e3467982d9007615dc11582250e7a1d0c3a387e519de1a4c7aa8ae711422b845688ce122da311c08b8607066604c2115cc0119e60b641ab804f043a1b2c361868b0d5608ac23e8ce082631ce461940bb980202ec623916d19c204c4675822d18ee068c08c82bf12a207ac0f781dd03ca00ec09b87270e521d0c40187b719e62ec46318247229108b605d8c4722da04c41708488826302ec62386c30da204c41168c7705ba19a2116c13119e602ec623916d19c20afc6778693180208ae30285770076067e314815f98460892098c04f0906087205dc0bb18ee0afc027821d07120e340988c3322f609948a98cef198616ac5e88573006e41cc8ce869319d6120c6794131817631dc4a8838907160e341998a5308ca29ca05dcc01022e00ec15f838901760b8c67986070fbe) (ReplayFast.packedGroup 6 0x86e70c82491a5105160a28f8f111d05160b68357028a086c82a88788437036410c8215053221c411485690aae15942af876b1f52319444285e1052a4c120a2c21b02da0d5c06c888910e208a40a2864710f2415418a82f30edd086e43c852b09ea086c0b683571a1a1384105889509c6222c7e8888089eb05b41ab80d904e214342518879111e22142ed80df04de08a4438821b1a1a138443e88810192416210dc0170432085414c85690aae15942af80bb1a1d05b610d827102da0324440416d843607140b6851304350e1e0738f34866b086410a813d027e214c14c885e843720e410d816d066a41144334335903a086410b816d0bbe21d427a8879066a086c0c0851d01b207e406d816d070e14ec38181d50b961dac3aa876510e24dac1c78f950d660bbc404453b8432085434c88710532222409f853a8d3304f429dc53b104d13d610d816d09ea222a2e5c0d901b60e1c10c82150e061dac3c8838e89eb1bac27a4335866a0d6c43c43358432085c0b685df114a22a213ac079188509be82a8fab04e9086e10d8219042e05b42ef88aa8437223c41c81fd0432085c0b685df10ea05fc10d821504e209bc70e83351072036443c90550ee61dac3b48fa918ca221407388670a160fd42e5888b205a22022e5c4e50fed09be43c884d20aa09bc3b94391806e09ce16486072245086e10c821702da177c06c826d042a21e4447884d050e0a2445286e51c2e0e4441482290ed6349c4388fa9053209cc10d884111090e0e03c8c7484e30364136828682db05b434c80d904da20e414380d904da4c2c144416d8d32172c06c826d0ad2155c2b2855f10f22254426883910ea223c36f835d040e41543b7876b0e5a3ea4433828702da3194442884104e20f549824271843648ec440421b803a157c5e6416d81ea3ea406c8219003a08542af8217045221c414c816d105209cc6938885179a21020b6c0170432085406c822910e20a64447851b0ad2155c2b2855f04e20e0c322830b060a04ec0a5830d0652209c687886b02da086c40b4391843208541ca839120aa07fc1868863103e20d234cc5cb033620fc44a889f043221e443a888f0dbe22cc338817f09d21dcc3b5876d0e661d7c3f392390d3242b244fc8950b96066c41f80d904da086443c88750dbe22cc33887730ed61db4399875f0fce42b44338287228e138480686998d320b2c31082e910d509be06c838704320854114826f10e20a6405d8889104e147c87e486781b209b4144484b8de24aca2e5c8950432085c1a6818b1072172c1b488788b97036442585cb04522132425c84b10e1172e10a82191c3a085c70b834d03160d3c3358555066221e4426888b10720c5427381fb0b961bdc34d8037059215dc8d089d89097086410a8217069e0d3436290509053085410b82491c2d207e18a8d07114d204e19487c38432085439b4721829a11e21ffc6e10baa1c8486340d981b22132080c0f505210366425888f103e227c10a821710ce0ffc2f1828301b2081445786e50202203c29993510fb601a48274101850a22742b48557004615942af80150202033441c84e91102225498283b70f8504062708215042e178c14186e501b204040f185690aae15942af88291162204c058906e91630d5c46d48af87fe169c457481f90ce0ffc142881e913f219c1ff8285113e207e2d3881e8f87008c2b2842d0f8610ca44fc86707fe212c44e889f111d228e81c8374913f114c2d388b687ff220414883ff113e224c43388a310962274458888510f220e444a888f08a213a482148a386ae228c27f92569163032410584ff2591227e1ff84fd10ce039425f85f70aaa1b1c35f86ad212e0dd2424c569004e12ac23d848887ff219c44f80c9114602c40118565113a107c1ff842909c2143c42443ff8aae157c1ff489f90ce008c2b2889d083e155c2af83ff0859212e4338881113e039425f86bf20d1212643c884b1092238c2e588de90971b8c458884b11c2060486548b19072172c44548a386ae228c455c879114b20e41ad88749143086410b81d703b622841aa489f90ce220444f82909147086410b834d069e078c450c6c7097d227e10a82170bc61bc414181db20cd04061908100913b03c42f684be9137143c31c90809133144484048978aaa0dea443c4e7110d224610c82e6911b38dc1248d509107140c2444555832e155243fc5e7050521ee00b93251fad216631c851323d10ac61588354908b15e49a648438c0e3cec3134837802e30da418c20708a217541d4482f84ee0a22411cb6513de139c5af482188ae241239ac04301191bde36f9053072116c600b86810d0a3c3a2b3c4230ac71094242435f94fe0d7c1b18af48abb07f40fd81f9123d155610c82170d0e0d52283c0f101ce0a1a1d4c6e323a10e6638e8771071d033e37280ce802f005c1cc43a78dda0a321d2c64f06110e8e36e853086e31bdc03b4359825e2cca067d235265900a61b690c0804b0c44981401f89ca07f436e8734802f24fc06780171182005c411887b113202c410386e5003e0e5c3b98733116a144427b8843116248dc45e401f90b2225a00bc01f10462234012801701a2009400b85110199007e2d3893d00520dc42578837019e25044ee83590baa11442708a4d003d0dc606785670aaa158c2ae889086b3233c4d0882e819f))) (q (q (ReplayFast.packedGroup 6 0x57c29381ed02ee44ec2928949037e2bc436086690c82260416782c117ee2f8c7dd8487084612ec5fe417b82f626c465a8c1f19e2300c167803b048e014c1ce815f0a4e14942b993450e7a1d143a4872904720bbc6248fbb19c604647a681350de6066c0d085db012a49bc5e941a782be1b0436781a696e72dcc5bbc31f063626325b9c953063a28822edc1f103da077c0f385da82f71b3c0af86c10cd2190489d8af103e207b429181df03ce14945a78b03214e05dc8f9817b18c60dfe1678c0282f7057c0f681df02f61b0429186cf0a4a19a489d864116060dfc296899b145a09bc18f8be686ff31745d3816706fe254a5b5c0c921292da62c785a896bf478c20f4b5983da077c0ba49b18a4e14a4209483d89c626c209bc03d107a04da0afc66502bd2d565d68b9117562d462498f88969f148c29288232462139427189f28f9703e43e54b098a4614a447d4aef8a4a149c5768fbb15de2ffa25dc5230a4e12ec21b8cc5198214b42498b5a8977148c292852916a62d4429684ba95eb15dc164935e90e332248ef8c2e82bf057c43884e1091d21c660486c10d9213843538c0f0d22300c5788523159214b45fe415f82be15cc2bb8d0082bf1b0436484e10d4e057c57a89a715da269c628811700762bc48b78225195a1d141db8729026e449c553415f89c2057c22f848882bf0b6c43886910c560b6c01d815e90e300ec6738b09134e181c4384b098a4e14946268fbb19cd2bd627084888c8f191c4f945db98c62eb40b08c0284df058c0b28b9682d707fc0b540df81be176c13744c5892610dc24a843b25d6131225dccc50976338a579c01901192ade55b8b0e95e3138436486c1016a148c2928aaf155a138c5594aef85b633a2576caed181e0b245f14aed85b60b1c6284ae783da148c0ef852902c605d42f94ae38c0a181c570cc95134e310256dc50f0c7240523d8c4cd0f61277e36686bf0bd21794318c6310cd1191e4ef89e2893b191c24e4ad98c761b9c7ba463f80220064054808b02e236b2318c63f0c6215aa56bc79f168643e2569cad30b4e2b565a784af132d2b4e2d38b5295a306d40494ac9876e2d92328c65102a2129a55dc42525052ade5848b0a94f31b7c4c94a738cf64a6252cc64d0cd105ae09f816a94ab0824423906e91b3139c46c4a5383b63d02528c01510b5293600a884c949722140ba49dd80c649524e9c5a51343167c2b549778c721b9c43a49418cf611d4877802a927f082c0648511127b233c0df48f981de00aa471c50f0d5d2386062927291bf08240f081bd11bb02fc062888491b711b488184f91e851f063e0913a91b3060481192a725511f0631c923f1f850f965a1844b07c9130e0c081fd09851ae622a88f88ca3129487c86510571160e33783d3079e160c21b86b90f8241da46bc4231f660294022904b01a23ec427d81ca80030004004813491ab13c429e81d922051ede01791ac8b2316449b84017802e1eda339c0170ce508ce00b8232888b005c2224441802e1102468c01716b11f2600b87c88f2f005c3cb4195802e065214dc0170535233e00b90be9197005c992464b802e192a464c0172141231e00b9340918b005c78748c1802e4cea45ec017266522ee00b92e89173005c92248b7802e48f245ac017226d061e00b81868313005c0c442a9802e0aa2458c0171f2122be00b910e9157005c7f545dd802e1772454c0171f89225600b8fae81af005c06b488b802e3c8a442c0171e4121e600b8f248057005c015456b802e15aa438d12304e60b6c5f14867827e1b944bb44c98c32132423d481d802e3d1c2de8444902700ec139469b8432085416d82c71c45051610c82151b5d005606c826d050e00540a2831510f115a62028386860719340d3c6410cd10516454830301ea069c00a816d06ae0364136828910f2051445788390bee07ec1c7876f0ed61d6c7d4912f18ca2224442829510f9069e0b6835701b20db41b7855510722254445887903f622cc27381ad0d3606043b9876b0e661da47d481a720f2319401a8dba86070054454816d06ae0364136886b06220a241438879028a20e40fd838f0ede1dac3ad8fa9004a3194444888510820f5443e40159152086400e8215002a21c4409886b0ad20c0c6838827063e219c455881d011601bc68e4813902621c2457c16d028a0dea455c14506ea05b2454c0d9045221c445487c30ad30cac2b448a9842a086406c822910e21cdc06c8229065221c2181c0d904da086410a855f042e0c0a2b4c0d904da0a1c06c826d0ad205141444569802e0364136816d051215a410c8557042a0cbc1ba837d0c9e3d4418581ed1ef9229e0ff8d8486070c0c97e81e10d8a0d52452c641091d227e086843285e70bcc216483b83ca20ea443d3391f35177e2a985de91030da444344db8ae2136a43ac67b2661135e10384d68a7709ec29d46efa4d605b2308c6ef25650ac60c782b0853b0ca414e4191806e18420a4c14926f501ee0c8807a90bf13dc847483f8146440203cc07917f520d603c8c8c905301e45d2481f80f23352404c07918611fde03c8bc88f2301e466c476580f232fa3aac07919991bae03c8cdc8d6701e4658469980f23342076c01704da036407645f9a656123a2efc55b2191172e9a987a68a7716e47b1450d8baa17e227ad33902e90bce21984ff083d) (ReplayFast.packedGroup 6 0xed46788c9b0eee10845e9856d198901ce03b8073034e05ee31082c3173e00fc245845f02f6181c1bf42c38aee04dc07b847d171e2eac302811903ce11ac24983371741079e302801f0f52409a0d3c665176901ce03b81a7003e1b240f38073065223a449985450c02181c302859f1256058c25d8957188a307410c82dd1fb2493c4e9801b05860af24abc5270a4a269c23d9215182524ae2938525240923a64ab86650b4e24ac4748cde92af19946074933803e00c48914073803e19942d3803100e624ac2bb86a515c6189c40287470446092483591f69257007c8b78cac80e70cdc0398cdf181e23a61db8ae680e704dc07b80730c0a11f41db8ccf15ce2ffa039c5770062007c09b80f703da077c31387ff10061bd4394870b0f7a05d44748caf003e04dc291852902c600044be8983130a27e403948e9803e23a437fc1630dfd23a600f852717ee2ff40268493079e12c42288b168bb7176c4bc41a780ee07c40ef81a7016223a4089801f0a4624cc57f892b065a266c0378a2c9267007c09b8527101e2ba4493c32d165e12bc4c648e98162007c0f885230a4e077c07c81131256249c48884af065a23a20d3c0770f1e069c09b80f703e2148c0ef85290d4a255c21b893317862f1c08984211689255e09b80f717961ddc6474933826e03dc29285290eee47b4644478f803e148c293852915f22d4c1968ad48eef109c92f46a5803e45ba2edc01f0a46149c57d84af15fd069e4d881a7190615e4018801f22c9152e3a38be4834f26c409b80f70afa069c137c4271e89069e65981f103da148c29381df178a044c07c892b124e12bc0ba88e880ef077c0f68be7172e07c40f3807704de318a03bc031003e069c62c80770e121c9c2a4919f18c1152609b847d01ed01de018813701ee07c40f681df03ce01dc908804d00e603d46318c5d01f22eec213893308fa124c63041a7803e04dc07b85792052318423f89a718da069c61d44bb806209248a041a78aea069a243c56f194d0dfe00f8b9f1f422ed212cc39b073a320a0bdc5270a4a2e4c7dd8baa803f007c0bd837f04b20cdc245425986fe2fdc16d8cbc803f0dfc00f8aee847331048de8c18803f15242438b5102f609642ed849306fe007c57686a5097608e421b83cf009201342a54239803e04dc07b85250a5208e416d8bdd17f21ddc8de423986fe04dc07b85250a5208e466587778032108420c46a586fe32b416d8bf4897712ec5fe45db86fe0eac245454ba37a2d5211cc37f003e08e462891bd184d15263c587bb090e152412c837f15da152c6078bb502c63fa22a5c01f057e0b6c2bb8b8f0a96472c5ee454b80621e3c3a382490441152612c8b58890f1524601425982f60dfc2458259057e04dc07b91690a1e121a25dc37f097515261bf82db19ed12ee16d8cde890f14441be43b3826e120c07b425984b20dfe332801e861304dc07b84831935096612c8c7f05aa303a12cc2d704b101de018804b049201da12cc2db17dd05ee09b80f708be11fc577401f803e05ec12c8c6c85df0084134425985b62f9a0bdc01f0a4a149c11c8c3b1f7631845f381e703e207b40ef8c6302ee046415f813701ee14a42418c59007a05ec17791bb18b6124c1d787790efe3cc437a87a90f762d442358fe90962305c2a58549025e163c1e983cd2112001c136825923a648b42d38c5d13ee11442888b7484b30cc419d825918510bbe2bc8b9704de4bb43bf87bb1fd226949084239858e0a4c00f8be70cca2bb200fc37f026e03dc11c847f0612007c12382cf0a4e14a4177901b17fe124c5fb4309803e0c6c18f830d03da149c0ef817713210b0e12e8352803f08e416785270a520c3436781ed05860c2480d813701ee11fc31085230a4a0b341d98c0317fe2fdc2498a43148a290400f89af0a2228d21d9c13701ee1a940bd42c3858604dc07b847f061a07b429381df0a5205dc177901b206e0b3c6018bff17ee2e3c249816712ad0bbe1678bdc85870c3415f813701ee07b43678227061208e423f82cf0582300c5ff8be30c260ae4241801b17ea057c2bc803f17ee465c5a84239859e0b4460741a78596407a0bdc17b17ce0b345f7417b859e0b5462a415f8a4e14a4243413784722bc40bd83b702be13840f6852703be1b3c29284bb134e0c1c0bb922b003604dc1d98bf51882059416181a705de43fc60c43b3826e149c578817b076e1384292922b022a12ec4d3823907662f8c16785da876708e416083b2834f069c4ba45db82ca00f464e8776876704dc2938af102f60edc2708525245604540f6815f0d9e12ec4d38307047215e46958247049a0ecc5ee9037171d04de2938af102f60edc27085252456006c08a801302be077c0f681770976269c11c8c9b1892300c161803d026e0ebc0d0878317a61cac09a920d0bb525261db92ae89772bc40bd83b72451121e2c683e8847305ec0af8af1076e31640f681df17ce1ddc3c1872b09c2121c4d38c3b0a4e1494915801b022a004c01e817704724834219423982be079c0f881ed03be318c13791e082f71b3c0af86c10a4e148c0f381df02f619a4320913b17ce26c462d8af109c214945a78b03037e0b1c61d8fbb090e108c25d8c5c82f705ec0af84e103da077c0f386cf02ee44ec11c816502ce2e3c048810d037e2d3a11cc9b109c2079c0ef85230d9e)) (q (ReplayFast.packedGroup 6 0x83c3769169050a423405d810d237610bc241878b08fa13dc28881ef03d605bc0a386690c921e3c1738891098a192c442826111791e3e0a3837d0572099678a8a6283df1c840ad875902ee0df4186865f02da07bc18485b1153e298c5538a771542099454041ef86fa0e240f78561056e252c0d4cc7d177a31cc63d8c71035215b20f7c6cb07120df40b688c50c3e0ad408ac115129631f45de8beb03de31ea0cbc57d07e2301c02181968f17143c8b441659d3605946f4472b829e04aa393c38b029604da392c20b04791c4e10780e5026d1c2632082ea8daf093c8bf8f96832f1e9c9ad40178222042405691dd002e023c0f981971fdd1b3e51788f5145a1e9c3f946c98b7e085c32546c18f2e4b42352d00b085919d623687a28c7f11b427b913c8c5311ec0768195026d189e19d8f608c2f22ac30ac0ed0505183e030805d026d078e0f18fb11e32179422645db80661f2a2c8cc7d059230f22c2c1fb063a2c62169c577058e00ec8ab82d3100a1d1c91245838ae6087a001c00313b9152600185908a5f000c31f452980061f02293c00310391496001887a8a47000c8a840e9800603a228cc003117d131600187128647000c191448780064922235c00326110f8e00186148797000c3074245800609121e4c003207d0ece00192f4875f000c812437f8006494219bc00324c10c260018fd68587000c7be42598006185a125c0031e7108f600191148473000c88e4235800642da0f9c0031fe507c60018ffe83db000c11e41e780063f0a0efc003115106160018f4682ff000c7c9415f80061b5a09bc00303e502f60018615017903ee325866881ef010490640b7800616e440e40738016001405b4035886e0f3a00fcf2d0e9e0ec2001c6a5000604dc07b815f084e108411a80730006057c09b80f707e205fc01a8421084e149c54f845f00e60f8c00f849301f632e42b68bc482ff000c09b80f708fa00d4001813701ee057c2108427003e339c660856d179d00d6001803519be336c669856f02fe1524667417f806a000c66f860500e60f8c659849317fa04640f3846a82bf000c8b4807281f701cc0348ba309263302001c003193501de7b6803722c1000e01a80730d82149c36785250a52000c8e28c8300ee19a4048922d01f60ca481b8c19030a057c4cc898b12a6124c1148c9502fe25ca0c2c6c1006a1b3c2938523000601dc039866901f60ca481b8c19245a024429491c5190614945ad8b1f145a124c1148c9515be05fe23d828502f7156c2a985a882bf0ca4186878f026e149c49384af14522c741148add050a2d7440740fb803e176a03bc1ed03be05dc01a800300ee056c294852700e647146418cad15c62e1400f8525061a122c5fa845f15c2057c57e8afb15f203ec574415f83da077c3ac40fb82f61b9408b801f026e14643ff88031f7e1ca41518133030a0d6c33a84c50f8901de00f86c10a461b3c6358afe8007000c01a8cad15c601cc00f86c10a461b3c2948077162619a419491bb206e05fc6414077991e01cc03b8c8300b6057a03bc003086e32248ef8c2f194e007c01a8cad15c615bc2d7839d0c4e1ffc401854d0f7a0f242584003806a32b45718073003e1b0436785290cd2169c8dd82591906323c297800300ee114421b8c8923be30bc653856f0b5e03ea03bc52900e61b0401a86cf2376320c3348cad15c6007c03b8329206e05fe60c83d10f161f940bdc4870c4d01de00f85270a5225f42578b10800701cc00f85230a520cb4044800316124bec4894003806a32b45718b85003e04dc29385190a4a114422984371912477c03b8c2f194e2f0c2b785af0b8e1fa43f787ed1e621bd42a687170fca27642c283cb0792000c314817f0b0624ea01ac3090c820ecc01a8bc300ee322409b80f708fe3254039801f0a4e14a48dd8c8309262c4421b8c8e806b04dc07b847f07663254039801f0a4e14a41848bf5006a19048dd866519063164249816512fd00d609b80f708fe0ecc64a8bf5023200d40bd83a1003e07b40ef815b02ee04d439287a90de60124184813701ee11fc1d98c9500e614a48dd8c8316c6014c11c417b8132025c4384073826e03dc0f8807304962e7a039c1f1175a01cc0bd8bb480e700fc0f88073175a007c09b80f708fe2eac1d787830e56261c5c7424b890607c45d682c3176907c63678073061a1b040f88668846b007c11a41f1826e03dc24181f0846b33c46628bd30ada334a0f8c073049a007c6958c9b026e03dc23f8073049a00c400f84831a56007c64a81f117ea1c24393898683e308d412591f6834f29847fc8a6c80ef04dc07b85250a5247b2039c077003e04dc07b81f103be01cc5d681a719a60dfc64d833701ea044c21392070906331467b8577269a47d421b81370a4614a45b691f9166d0cde0d3837f1936334c5d68031003e04dc07b85250a520cdc5e980f90d923314210841919e2025405b89d51ed91b2600f856d19e10cde0d3837f19361b2419b8cb48d9307b40ef81a706fe326c09b80f702ea481c6628427175a334c2918529086e2674498806f24cd0dfe5d6801f07560fcc1e391f5049234aa0d3c01f026e03dc0d3874506fe326c3bb8bd31eda33c21bfc01f17c9069e6698bad006204dc07b81f103be1e043328cf70aee069c0898777075e326a0d3c01f026e03dc2918529168a) (ReplayFast.packedGroup 6 0x36d46ba8e0b0b0e00dc30284608adb15b46b985d71ae115b62b687211bdd08b67018d770ada37ea08ac1d7045a045401d85730662089439e8f310dea1b5c7778d9f1026276473f83471cbd1b5e2b68d992402360208acee91b42045453180f50eb20242116c03b023208b42b98119074200ec112873d0dea1b5c8db81410e423aec1a08e5c8e43124c54f46d79afa2d446cb422d8dae15b42eb822d1b391b5e2b983a1097a08b46d44345868a113c3c4833d0857378416d8ec4868b1b24531842b067a0d14324c1e705cd10ae36482eb05d20d2c0f342658afa0fc400b805903ca07cc088809102e202ec0ee91690a221e2c24186c900aa006c14882870bfe0a0c215826509a7096415c426586fa0992215c2e705d60964169c33b0579079600b81dd22d2108428884270f16120c1f891930d860e2c36880f500fa19a419782bf07120dec4a58c71177a045463d41dd83ba044400b81e503e61b0c3658389021a0fc48b482d30d4e0cfc0e1894b0d961b0c3538c7d18f231ec205c691154d0cfe0df837a85a746ec00b81dd022207940f986c3208e0e241c5810d01ea15f41f886c90036007433286410c5e18e40df82b906f20b4c269833f18e50b4e1c483790be223142d5894b12a2314c63d8bbd048e10aa0f2c1dd021a005c2be83f10d92007400c916903ca102c0c2862f05a610bc2dd88c4867f11cc19f8e6885a716a42ac82d3085d134e1ab83f7165a3c4457443919d8a36441c88e7488170774086857d07e21b2400b8057003600748dd916909a611e4324864b085e1224205847a8d9317f498044d383ba043400b8057003646ec1f891690afa134c2ff85a908f2156c244847b09a210ba269c1e503ba043400b801922d2057c269842f0c5316ec20f44d383ca057c26a842e83bb005c02b805523760fc404882910bfe17f40ee817108f218a4244865f0d92079426980bc8d930fc404881dd02e2010c20a44d389a620ea314c66503b9162e48c8b2308a62c9a20ad19307910b4e26a841e83bb0a441f88091002e016402b8055003a00648b4857d02ee077410482d3050d103656d81de85a7166c2fe85ff05064414293842f0d9219a2161c31504521b5a135c9e7123507be4978b5708a62b220d4c3890b62057a091c3771e29045604c8076820b124c08c860522fa2d4200bc1ef0b360b0c0d4804307e2023c0f7858b002e46ec39091690e6a157c49f81150ab615641078123227605bc244894108f60084093841f04d6456409b8105085d09ae00b804307e2023c0f7858b227612242ad91bb0e42157c8b4894108f6049c0b787350fa61b2c38982888247023c2c5858f017646ec39085890abe156c10782d3024605bc244878f04d60e3407282390c5109ae57490cd15fe023c2af893f02de46ec390855b0ab2083c2068f8704d60624015847b026e1b2c877426b80421f04135440d8b12157c2ad840d024e11d41a68fd307ee079c0278c790a5a31ca206c189005611ec0608195081a02ba091c08f041e048a169c08f127e0de41c491bb0e42083c24481230cce10520d4c04307e2023c0f7858f01760b0c8b487350abe24fc00b81150b12156c107878b084e140c27b842105a605bc0d4837907121fbc0f341a9811e05bc2c780bb0ab6083c0d482b9056e063c3e0c389100906a62af810903520e242678136835316247e981e713ae06a2169c20f02ee27840f0814705720df41a8847313ae39cc7498ec305a63772161c04322d20fc439a808f03de157c49f8017022a162c2c785890ab6083c3e0878b0a0613dc3f9881b02ee051c44282b90586340c92647f3811e05bc2c5858f0b12156c05d86670fe6057c1c482b706f204c23f9c55b041e1b2c7e987f305720494402c109026d1fce36581310fdf04243e5c345026d1f0602183f1011e4b3c00b811503de163c02183f1011e1f04244924d0176071a3e0c1ef07e2166c68144159f1a10523c4c78905b60b1c74342c380420ae478a837505860df2091c9e1091205dc091847b03c2221420684dc802f07bc2c7855f07e21cd4021808f041e45a42be84830b3619940bb81eb028e005c44247a38f460b3c1608dc68f4737441638e6c867f1b3c18d8b2c802f03042af855b085e005c19f447396022be42288afe822b19041f88735008645a40f7855f011e24fc2c5858f0ab6083c2be8115065a1d6489d81470e120b9c1bd833b067f185c144411587e21cd4021808f067e07bc2c591bb21ee0c9c0b791690abe24fc2c4855b041e056c08a84730f451ef627484e313d91e8e2c5855f041e04241848137116e3f4c267c193031e00aa239d1690dd21e2c5398489082b042405e411587e21b0c365810d022a1e2c353411587120dec174811505790cfe1f88735008607bc047858b0b1e156c107881b02ee07ac0a3830905ce0bac19f82bc83df0fc42be85a90bfa010c1f8808f0e6a15f42d491690dda46ec390820f02120434142908d017607bc210841508e6199431c865b02ee29541be81eb02da0c242dd844488e7083c39086ed082a1e3c3d1865f02de12243de847314e6102c26786ef11891ef624480bd10920e2449f8375129631f45f5881318791e8e4f086690d4e1bbc368864b081602f4244478f838e122220ac641065a1d641738891091219a47dd864b082a22120f7c04307e2023c2be85a90e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x169c2d085fd0dda2934142922d03ba193c32981a90b65077608687b116360e241bb83750a2a128c0ee84329637169c91681090222166c2d085fd149a1034376837d06ee062c0d4864d0f5d2b4e2b98f770449279e2b88f5f0b8d26c64a882491729262e7138d3886ff262c956802b081e15aa0b9c1bf050a1bb42fe859b02e60ecc32792fd05c227820b9c37f037e18ec526836f0b4e17f437687fd020a19344f38ad302e6083c04189dd004226c24f3d0d7050a1fd458d437fa1ae166c2d381bf0f622d4c5a7814907ce21041bf837b071205e4006820f0bfa1bb4526810d0106279a1bfc20f0bfa1bb452680c906fe05dc041800d03d6279e4f3842c96a71bb41814b4f850a1fd42d381bf16352c7e501894f062e27fa58dca0514ae2a8c53b8a9f12c62c6c11484af1c512c768b78e9c85872a2c5028a5715460b0c53b4a6b849a091c69141f192a207c20d3ca6d14d626e427281a6837f2c7452681bf065a2c641ba4b1d963a293458f832f05c6169c4658bdf0a1e2a6a1b9ca6d019e29820dfcb1d06e6293458f832f0416293446e810d030e144c0df4b1f8716193c2924b1d963a2c7c196837c968f06bc24c4b1f963a29341968377163e23767cd88dd26712c7e107810902de08f258ecb1f16392cbe54591f915452c7e3d88b1f165b29340704b1d949a2c7258fcb1f1647116c420800c963f1ec40868a4d0866144458ec37b16331bb42fe865f03511ec62d38a9a8d13057c1f187b10d112c5e4b28aab095e2aba589c965155604fc4f94b11815600aa4f9c965114e2a32411caaf1a1a2a32159c2af05660cba3dec8230f7a27cc2728b609613090400c85d6960728c451684e91355084e109811296030784057888a95fb02ac3d74afb817e031457742a7854e0d32578c34b024a0af2577c38b111600ac09b812506152bb60b6807d01060a6a1bfc0c926723ff2070c0c904163e9c99c907b02260dfc0704ae7819241ec4994ae181562b840154ae3891e122c0d984cb0a2d1ebe0f987ae9183230499c445b8086116a4c5c15113152b86467818f06f52b7e05788cf03260dea06fc22901bd288e2f18d7a905720ac5114add8c9606a256bc389026d2b560b686730d512b4e086817880c705d4031814d07d12b2611c848a94e70dec1be82a706a929162118fa2948701349a34a4180fa061c267837a905b20b47e64a358846497a0c1c579030513be1328e0888bb10dc22e84ef1ccd27e602283b701a916d621b8ad2813b16d404e49f786fa0dec16e8686813b027421b8f2f240127b60258249263d1a262dd8688932b26542578b4693cf27742078233118a0f2c33449dd910a05da4ecc217076616f432946598cb22b5c0bf929a8ca70e2c2b5865304b24bf227ac20f09e9275e2de815e93ab09346b149d1815200aa324c3890676061432449b1898a0b9a264c4c90915130627184c0935f1ba435449a7879609641744999859e0b4470541db83d2076c0bb499186760adc2b09240848b3f6c78d824492e70df44b9837a866f0cdc2d4498b88e2129a4c3c6850d02274a4c2c3b70915260e2c7860f0fa523a61aa868111d109162c78244915f0a9c1bd40e181c222ba4c0c6cd0d7e19a2391c7231eb125fe2c6918292fb0e240af891982fe2462255c6d103d612aa4bac68106a925ce16e835492af08e423d49418242134a343c687252d11ae23580d490f7006443d440988123cd249dc00307cd24ce10581be8caf1a7c32b443186f617dc1ba434186823fbc1bd81b30861212613680d9035e0314424492d8b8a00aa495c6e70765249e0f8824292370bf40af4651838e194248cc6810ad51286250813691d31a142b548bf898e477232bc6a302bd194e32b86530ad522de13680d9071a096c1a08885026d22a62dd815e912309742b546638cba198c0af487b80420562438c61b0d1121261c688850e2520762f388ab24fa09a2402c1671009206e0c592f29027165c4e8480582c237823f9c0a125b11fbe23e8d488fb31b9c35447d38486233c44581368397233c0e547c1836e06c409b47af82b204da3c7c2090f5d1e2e74c82db1b9d045608a8ec28eb3192c0ef46b782e205bc23540d188d6034224dc8cf026d12660878107026d07363ec87d50f661efc24c849b0d6e0732260c66f07461f643ea87b30f7e126c0e6c1cd098110460c0866f082107961db81e48e6b3fb48c2472181ae1a9a36bc64124251b0e05b84448baf1f24314456d910a3d921a2c345120512f62fb81de88c304840ac43a18d2e1a547814345953a114c55142658aee00ec8e3422d8ae615dc70941e58c2224b20a0c03723650466060802a820b1b44361866880ab111407d4017a30a0504387400da2d2077427b8017003600642888265033207948dd805708f2108423e84830afa0fc402c8055003a0d1400681050e42046477c822d1ddd046608c82db045a380a08cc2db1bf5045616d8ddc820b1b246e2834706960a0c2e0864b06120a22006c57d07e246ec00b804900b20774241847d22d2109c210805708f2079413284f7003600642888199068a04542308105001a366c2eb8da6820b37fc7218ef5020a3b72006c3a1001a3b9c6fa8577023212f2006c0990742175c2498e091e0600dc08c8605001911868dd83f11dda3bdc772822d886e2a7208ac115045a0e842b68df91be2) (q (ReplayFast.packedGroup 6 0xde227dc4fb12652b562578ac0953f29844ad832113f92a76245848f0e1a131c8f142b7a642184c092c12502422b5c15b44cb899611ea53bc8a90839262618f831b12c124de18f831b062226222dbc5b70b76079a49ac98114ed22a62db88a8922b24d47d6893708a62dba489cb05161a114458548fb91f64bec48984511229295e946894e91bb116c0cb48d191a22dcc46e8ae8946f24ac19749278766249a4caca570da125564ca8b4a925b255451b49178c961ff2355c6e70d5513760ca84dd015e24b2352c965122e281a0e1c1c3163d15462ac85510ac21a92544c5590aa216a2541d2d30bf12a0696689d294ef0fbc3d341c3838629d418c8960915f0bac45782e6914716f488088a304d124d649a8b6d08aa2de2539c6c70bee25ca52bc3b7162d20865588821155d29067b883d092f741745a548bf885a22fc219494d8992079a47bc94d13dd1ce61b48b208d7345bc76745d991ee1ce447b86b90bb1250645c844c8a6b3ad46c785351cad219e5758b071616219c4bd48df94da29a4257895a8e632acc5578a6513861cc454141a98dda06a2261c4e509850ffe22883fe853705b414d472587de1c920f5c1eb1281212605f884884af15cc12b471582da237a2efc5610bbd1c4e0fe8f6e8ceb1a0c33a4197832e003234dc38d0e25051634d81448cff186c578454787de151a0a8c1510e2901ee33f807a942f037c13841f1844e07c2154d2ef0551276696f8a7284773d6411d92da93630b5416b8dd48a5f00447db44618f1211821fbd1c31f750d7e4c785610bf1029e053852e84570fdc1af822a935f122c24784fb08f526664cc914a931f10b420f897d89ee10ca4bcc01115e5252e173837891bb0c844bc48d196e6285a464c5170996122a436d2ef11911d661f184a88ce71d6433981048c63049409b44db9d3a3a846c58eaf1d4a136c75142338b361bb41198630869f0acc1a7433996ca27bc598886d13de0ce459348a386920ba2422c879095121061ad8b28905b08044c7481b919626ba264c4c9091d1c9684691090a8d1c2646581e68ac729c42b18a608d5b2a248d2417382e64b8454c446188c229b232cc9c1154e2a8c95a8a8a8ca738bc1248d468a17142c54a44198156106230cc97d0579175e3498d648b2302fc062802a85870b0c4b0439186fa1c941bb41c386420c544ae40df83ba037c0e1417f86b642a206fc0df06ae29340bf88cb0c7226ba0bfc17f01be0e440b9859106ae14521c8c17f01be0d5c52683908b2329c42b1c36913711456196870887230e4446f8f9a8723083c0868aec848b293446e417fa1ae05fc0e1c5a7151505fe2ff80df149a169c0e1824506ae166c46589af15aa196c0bf894a848b070c2ff80df06ae169c52688cb0d5a145454d41c38b4e037c12280df06ae29340e1832106360c542b1895b12ba16c440d41c38b4e2a8c2ff85fd01be29340e186d10c9a2a9c0d4839087c3193436841c386ae47e42708a9b07c2070a2b1c97106ba257a285d2bf1599126e1ae8a8487c3082c1ab810d07c247e427081c487c30f84566445d8416042403f8085093506f683d81bc87c30d9c1b4835d14da272c88c8a8487230d7454042c392e20da44a142858416032408941c38386032483d4245954e0da44e0417386ce0d944e740df83ba037c0b9828505860e44107826108ba09141f043918b4e0e4422e43e1849a0f8222ec2c30b3616842fe86ed01be05cc52682850be203d47498d37049238943fa8b43076627644208e8f1612394c22e8e9087c3091c68f42c3850a01a42d383e121ae423405d82c287c32c8c2d3928f050a4234086859b0b4217f437680df02e629342f880f51516295c4b183211d263a3474b8e25007e20b454d8229086a10b453b85d707650e46545832112c5087668982491b61037e1c890d7065605cc52682850ac617f42d380df0b36169c107821d22860f8210ec6650b4e03d42858fbd016228d430c821d171a164230ccfbd0a16169c51a859b0cca16840f385bb0ca6231421286190909158e1c890d706560a1403480890585037e42080de8947063c45a43918dda0c3452682850bfa16842d3865f0b36435c1c8832f0cb20e2c1d985250f922a8c5538aa10da2138c5974391a1ae169c14283290722037e5458a5714ee2a8c06f8a9c8723293428581730946435c33285a70bfa158c51a8fa72672079c2dd88c50c36186423286d10721158e52688410a16166c2d08173057e128c86b86650b4e17f407a821d03ce16ec32988c50c3618642b1839126721194368c963154612bc54f421d92a22e64422821c8ca71f242dd88d1083a3e7c30c8019267211941f344a3949a166c2d385a10bfa1bb4142810d251e128c19786590766151c3e488410c5200342d9c42d1535128e14285a700d2435c19482c288c3298453892b51371103623082e882e705cc0eec5a7140906fe451837c82e706fc0ee817304c3254412389b082e7166c2d085fd149a1ec4206817303ba1ec452680e106f907760b981bf03ba128c2d9859b0b4217f4526840d04c1128e0df817303ba128c2d9c6d1071244ec1bb44a3a2d2020c088859b0b4217f43768a4d04c2232c3ac81df030a158432689dd004221d490c4261850a423405d8083021204442d085fd0dda29345208377026e16c456e89dd1282098493441dd8b36) (ReplayFast.packedGroup 6 0x262452b4299853e34dc6a082d714c50a1e28b8957091908f65bd848a8087010c0f6c38d03332c1c143407b9fde112a021c07b0122037c144810d245a4a3c02181990c721b9c544817b10ea07b487c845b23764314386844a83db151c23d819709150666021832900f6024406f8289022204240cc833503da055c2328137047a199422e423d905e0a641a38f6083db151c0ccc07b0122037c1448043021a48b4947819721f2443454d84cb085a25f41af92590cc5010e03d809102220424916928f065e190411e86e710b217dc0f6836f10ea06640f987af011e19340218aee83db01ec91680910212044406f8289047a0cbc2fb81ed173508f6197864100f602448e080df05120444084810d245a08f416c845b1e3e0cd4245828305620d0457142d9865e08f4320807b0122470406f828902220424086922d251e386c88684610c9a11e425292d103c2010c17982d9099622fc4b9446180f6024406f8289221a065c03d8091021208f4088922d065e19048e0810d251e0bcc1af8aec847b0cbc320807b0122037c1448111021248b411e845b1e3e0cd414182e9091645ac1a382b189421eba11ec07b01224704916928f1c360c3415880430056015c23c80910222042408680690da21964978823d08c10ac603d832f0122037c144910d0c8247040888109021a48b49478e1b0562193423c84a525a2078447082d9131e22fc58642b185621eba265c433085a1334314445d865e0a0c7da82fb0722106e0988a62866b4a9470a42f3865201ec04880df05120444084810d22320cd478f8d6d251e49c488f82f2866b01ec04880df0512043488682f31fde16ca179c091021204349478b0d05e62a6a0f6c6e70cee13140f6815f050619341a387ae85b3122c452851711922b5a158c2e90bbe132a03dc66500f5065616b932e831f0974987887e80f7169c03d40ed81da21fa03dc29107de0c3406f8109022201fc042818f06ae01ec19a832f23820b6427f841b051244340ca813705f60bdc141887f05621b1c810837706ea14045ef42b18d0e0ac420b86c70f4d106e06f8109022201fc042818f00f60cd4197830d06ae470416c84ff021a106c22e83f1218913fe056882f1131106e19e841a88bb043484a83788837261c158c35505622c4219ac18f00f6021403f81110212043406f83ef06520a24136910d01b20cd432684ad08f24b440f080ad161a10641dd893d098e425420b44198c9a17dc373883702bd0eee1bd898712e50cd606f828904da03648868329010a01fc0888109021a10641dd836d08ba24f427f8fef10f60cd220cc26d01b23cf40ca8b0d026e21ec20d43bb81be0a24194808500fe044408483bb06de17dc7f7903705050eee13680d9221a0ca4570837b026e1ebc43d8239239a44f48ee8335961a107a0cac195083101ee0c78357010a042408680df061a01ec19791c105b20a2419a864f010a01fc084810d07e2169441b81e7085a09ec9b188ab1612177c185433587220ddc5788b0085b301a410a8219002a21544128299066a3d6c453407b82120fbc042807f0222043406f807b051209b406c88cf05b212b444a80af04be09ec333840c85b3021403d818f00fe043408880df051247041ab826d01b224f484a84e1162e208a03dc18f010a037c1f7807b042e0a2413d82d90c9a12b4968825b04be0dec373840c80f7470408483ef0892021408680df061a16040f080af00f621e400a885510c62194418885c80f716040f08329031e042403f8111021a1ebc11c90930912470406f807b0d4617dc34f8289124e0a0a03dc0270a2e171403d868315920eec4d0458187de11e416cc3ef021a042403f80850222424c16c8a510056065c56442d987de0434084818f0222065c011832923822c142d2859f0cbe12f20c7c08500fe0444084816d031e0b64197864f13a21b4c09b888b015a0b64197808502da0444084807f031e193c4e885810da7078418582771f0e42222c0c07f031e0424088808502da0b6419789d102620fbc22491c1021a037c1868069026e055c849886688c32acc5468581162510361f189d285b30444084818f010a01fc1f780df02da2bcc01580a9026e0ca420684ad0512096c8b582e8831f021403f8111021a0a6c0b6818f034f1b9c41b86a8831f1b4c8e0810902220cbc06f810d051205b4042807f07de0c3487c818f005627cc0d3830d01d20bdc23041a782da2c04406851709123eec230418fa38205b4042807f0042048411c814f113204c439590eb05b2063c4de88df034d27ce19790f9061a0edc54184618262237c23046d387de0434084811100fe021457e80df05120ca4586816d15e600ac88689f30c9a11e488d81e10da52c362ac900110fd27ce1f7810d0212044403f808523822bf4194816d15e600ac18680690f5e064c4b291211c622c5c4f94afd82da0edc21685a50b3e0dfc57e409d9b7a36c46ec809d1bb52bf60b6832915e62bf40154b0994a22c02583c0df05110cf617b833d026d219e4898866960b00843d780ab085a2bb2579c12105d12bc612d888a95df195c24749d185ee04844e881368373101c2b541b3837206cc09b44cb891e132c2454aed891e122c571851715af11b43d748998c9e2bba318c219119d06be0da81af026d13ee320889882430484318418d831a13ea499c33d0366))) (q (q (ReplayFast.packedGroup 6 0x150e85a856a8a03144424744ff8a5a266a266c277033112c62258198894f072492040ed84ba03b2001c0190036413400144a18ec209dc5db446f83320a440728282850b06641428290851322bc87f41e38afa163c2d483eb008a412c21180a503c60a240da827d1305118e4e983cb8b7216f40c243b9a1f20e4a1b3c49905210d7e09082bc81ab028c06a43418772031c0234335965a0a42179c62b0a8a1892178c9df0f4d0a664b6806f1215098616b8e9283a7143c247418f876e43120b5c25d0331048e051811d84f64c6a05bc2c91d5100961588025053202dc503933d076e3a7205bc025129e0a644fe80b91406193489d8a13141e08042d3884d0b3e445c3b987dd140e02dc31084450e7619d450640b7941e193489d8a13140e0edc4c09293141a44cc7f88d2480ab09346af402582d601540b582990b3e169c2d28025009e34ec9ac8215044e3c7c87f87f5253e0e4c018827f04ee09f47508049003609b472a839d016e196c330818526420f2c3e484451cde11ec4548eab1d46047462f40b79d62013c14880b702461b9c269937912b629bc5308a5d14d20804942933e82470e4409140b7952a2b2c37180b682d70a6401282b10b4e4d640b5864f25de167c2d2804f202e06140ef898706ee1ab474a416b93c226044958199052220bc13e84a705e629b4091ceb105e63a545308a710d2a47e205bca6d12da2a5455f82d705b605aa02ac33506be256a012c2610532167c2d385a50562048c32d866100aa0094536886b14de29843178445106222a4533846305210156130862d149a063a012c0250246188415882610532167c2d385a500aa209c4b7896112e21cec418896b12ce1f24952818480ab0094091805505620a642cf85a70b4a098431781d3072629341488199088a02dc142c0e510fd074e25786210a022b0c54888890e7620c455e854315690096091865b04c20a642cf85a5111e0094316818f8942077a012c299056225b402a8123159a169c54a81ff14f62b2c447859f088a0d0424882f1004a261c542412385620a642d389810246237c5368a6f14c220c4148829514cd048e4c080550562098414c859f0b4e1694091882712da25bc4b0895d040e4cfc418876f0ed6259c3ad8fa9031e19cc0ef86450c9a074c4b48959263244bc078895f044e0974141418f8b4e25bc158896112da081c99f876f0eb620c44b3895d104e25947f8896905220384878837d05263c52091c1230dce19a43268adb162d009654a8a7b157e07fc99f876f0eb64c64012912f21e22a1452d82270526063a091c05505620a642d382910246140414284af09fd048e2d3859f13c21bbc14889810b4a19341c981510332039414181230ad611bc956861f07d6177a142c5a7050a2b2a091c56104ba0ae409142858b3e169c54a8a7b03fe4cfc3b7875b06820a141484341959a2afc25883930f7618cc3bf85c3155e0eb41db898a850b00948788a5b0526039478a8aaf04770a141be40558562098414c859f0b4e169432787c3099a0d043108661047618bc31c8055016e22a41b3896d12de25844b8873b106225ac4b385438f9222e40c243678f860a44280846306cd140656a8aca86cf0d9c2578a9110622ad2231c8b9070d0d9e5668a9506ce1404335866f0ce22b145428463155d140637b8949155d133646f8a6d14de29846d5883114cd0d063e18261053216942cf864f1302077c15885a7068225b44b7896112e2081c99f88310ee6259c3b48965052203841c3894307ea101483c896a88c7470c7e089d886831f0c13082990b4a167c327898103be0ac42d38291099a2b2c2578ac10682118a266c2990b4e1f0c14884cd095e140227fc4ff03311406158819904c216942cf864f1302077c1a084ff89fe2b0a1a0c0e513c216940ab8f5921f23d3c1c885431ec20974889834089ff03945488aab1f2e0d9c41882850ee62ad44e3873320da0d6455e44cd8532169c14887c304c20a642d2859f0c9e26040ef819905620394557828506fa0d02253d26905fe0e4211dc5a50f8644242318f590e463d3c11d91d30bce261c0c244a1915606621c9cf1f253e11e218fc0e503310a665028a6305320c7c06f829f16ee34ea18fc29905621c045b4935885331b440a8864d10fa0a644b1831f0726037c376829f0cd218bc23f8f4f1a220ae44d64393863e2a8c100864d2276138455284a113022a2c9b28393213a1dcc68289030e660e1c54d840501c22a841ac89c0894318f423f845b0959117622e8ffa88c3037c488445d9e9e3c7c25284a70b2e4a7a14cc299140a0984551887d11a215ec22e80df0b360a7c69e862f0c721774553818509c61f24550445d8532196c2bd8a05154623442d4858f0b1a4d64368911b0c722a8455384e31a7a0924715440b84da066214cc8d105323ac469d8ead13c22f7c75786910816037c14f440b8e0216a42c7935914610a6646889e117be0a6414f8d411a7a102c69f4347868e19a214cc0df13c22f7c46882990da20df492e8aa315422a9c2718d0524762a6a22dc58d0b510cd649b87a5129d0a6619a88d105310d7e18c8a5c868f1bb414843359536278435588d1066a0324531834182e61e2a19ac8d11536298c06f8a8902f63c5417986d102a20ae423191091e9e08ec2be843285e73a5416b8eb085b3048415d42b1953e) (ReplayFast.packedGroup 6 0x1d5e2988ff90faa1efc5498a9920f226fa39dc8d9158919460108471108906de87c865081a3034c0db80d08cb3392c16d8db48c8f191c5a084570cb119c66d482db1ae9134e138802b0ce2033215ac2b509a50abe15784788ddf2bac3e28b0a895b1bbc89a43a5895a0e92338c8cf025519562d086708ba7085c2e943db8caa0f6a140c5b905011ce613880df11251cde00c8ade8e5708543e9468184162bea0f7c1ef16890d3e340834e8ce31bb456e45d3903a4c6a208c4e7082113f627e8ad88aeb15d442145d18ba2174c2a646258bda10241ecc3d90ce1047e3ab92b9023e242a157c1e103d21892156c2af05591c8e53889b909d229b2386c11d02bd0c1e256830689af26fc4e589cd09ae23aa37bc2ef02bd0a0614092c686bb2c3c575835d15c90b3616689b10f151bbe01c91ee84c3098416888728dc745bc76a426184c221ca2f7d16f1d19113e10288ec859b0b3c16682d11bcd10ae227842a894b17bc25243db87b61292343cddd1d7a351c0b181151a8e3b0c3438e2e8da73cd422485e907cd1ae630e81290d511aae4f789eb095e251a077c44b168603ba354c0eb11723cd234ac21102e91a1e2bb84ba8d074cd45414677802a215a339c127005519c6075844c856b0e2415a4409805603ac20446478c8e248210fca15043d191e338891e86a70ad430d83528c2f0bd48c340ef8892111c077936685ef0bdc17c834b107604da1b1c6470c2e1ce419883630c8d19c62288457123919ae5b38b6508a22d5a331c8f5145e115c516465988aa2cfa075c0eb11f1191661182f28c7b3c4c5a643f787ee3d8216bc2d7264d18ce69882491c3d18ae71c82491aa518960578878833f15dc0cf434b826e0d2c16c461fa2de3ad230bc8411669172668a82491b650ab615686168b8f355c1248e3a85730ae40a381748b8b049c69645c38916071c09842d785ae4ca2092c125057106568868f1f01e104560ca811485df16f41a482ef098916ee4f7845313d1035e06b86a88b674a242e44543846a150a065c0cb018622122c0cb57125e114c5b2454b941e033c50145278dda037c13881a9090d129e2538a0e8a1b454c4eb924089bf16bc83f426b84d62cc2256c1e91601129e2298a08882703e447943e98e9e44d21c9caaf1552114c482433f89d220f219ac61107890bc64bf856b0f2e1d6202fc3e70826017c2038f3484674d5c2094025804a08cc54d428ba01608d47f740258c220092119c5a7004a470414842138332078e072821283873e3c14840b7816e39b20a9c8b706e9038e10b852680db23d45138453145900960bc802480d7163449d4055930215ec980402580aa29340a9802500da038c0e1857d0b52163c2c685b305e201ac4a741c380aa038c0a98a4d00da00940e182f10b1a16a43808963140a0c8454541c380aa054c01282bf053e45bc6aa40e382a6293402a806d009e009406f85ff0bfa0a7c6b380e30afa08cc2b08a050b66070c4a0910d00ba421a0e1c065124e16ec1f240e381be0a7c2f88a4d057e35542b882330b56171c2a587f080db258c03680df1a06038a036c29f068a357a02ac5a7149a054c01282bf03860fac14580f505e20154507894f14222824692850d1abe290c770405582a601b402a8ea480db009419a828b03860fac52682f101ea169c0a98299067e49ec19084cd149a0afc69d8eaf1d4239540368573044a1cf43a287850e2e46146c581e30ea63a8a19fc3b715610a664b6912b12dd0a2e0e183eb004a0cd426685a702a60afc145826d221a0a645078a1111e6170c5048efb1cc23f241ff429983860fac2d3828b221a054c19f829900aa169c0e183eb051644341db918c853334ec752829900de241c3ab433f92da25bc47389670dc2115c851824d1d49070e19a85a7038629340a98025057e0fcc58e901b16863c7c22582910d4a23042038a80866b169c0a985b31422253c5078a4d004a0afc19a83eb00d603d41788a091a4a143419f8d5e80d70a2c47985c304da357c77d8ee11c8e38f4035857309bd0cd60a985b30b4e16941488335140d0cfe9a58e46866b283c50886e1149a009415f83350d7226a469289df070e0fd42038405122e283450988330fae41e2144d10d0331070e0a9833f004a29340e185a70c3e0a2219fc025149a070c2d382bf0b660fcc1ea8d250d710c0e22680ef210d0466063811882a700940a9857d06061b44364864d0c821ff433486ed151216a42c7858d230611bc25681e103b2129c23e82eb03920cfa181c153149a00940e1899483c707b40f188d6850b169c14841c387d612b487c859f0772169c32092ad13a60b9c8b5819904ba0a120a9c02502a61904368864d06061ff454481c30b1e0e4c2c08a9a838700943208199052203944c0828315361904253842d03923fba0a9c3030c4a0fcc2e28303149a009432089810c56070c2cf8737074a054c15581e907d2274c79a85bf08dd18ae88481c28b8b0c0c01282bf07e618ac2e280b907aa349443b462b860618963128289804a0fcc78f864f0ffa2d0c13e80650c820a44089820b051118960128303149a187e1f98f1f0c9e1ff45a1827d00ca07b43208291021e2b242c882888b8b0afc8b7898a860700942ff85a706061b422e1c28b221a17622d9ca6b26b103c62f680f08b2f03e447a45818a0222ba078c0f10505)) (q (ReplayFast.packedGroup 6 0x1934255802314a2274c1e58184816f11e409d80ab057e06dc326806311ba062415c802314a20444898810d00d2037c0548981016e3c5c3d385f312f603b414d8b3d010a0e3c968876f012a1cb40b4858505b6099a0c7d0370312008c03188dd021a03d402181539d5e38a46c58e9d1d42136c2b88039226a1de43c186f50e320f448c2843502a502ae0118a51022244c40c4806311ba0424021818f15ee169412f80ab1269063e031804300462944088913103122374084818f04bf037c8c68876831f277c22641539e7a3952082c063004604448988b1680af1d8408281112262008c528806311ba04244aa80850b3e16940a9848b159200ac57180570f5e1af4182819904be4b6a0c4c02300c61a920c2c10d010a274c45482ae815718bc4a04057930227840828a5907661eba02ad1010e19008e03188dd021a10b416981ed00aa0b1401180ab00ae167c0c2806311ba0444084810d031e122c3418ac9099206241a8804305ca1ab416682b10bdd0616222865b0cc222a2055c2fb00aa0b4c01182c523ba0b2c03188dd0b4a167c0c2840f015611140e9868311d2010c4a541858222015416982c500fe008c04281ed00c6237408492590c5200ac0c28ac885f7015416982c500fe0bec011c5650046107a162c06301be0b1202bc16d08f2015c17dc0850b4a167c1bf42d389ee018c46e889e8597018c46e810d25850b169478a89083d099e2568d8c80ab018c46e8109021a44342269263211a16242f28055010a01fc15c89350c821b3443686bf20b6018c07a82c50056085c00a882510a62144189843304ce4a447ad42c5804e111215cc06300850a8643788b280ab018c0218109089a037c02a429b85362cec0ff899e8537081c416421f8aee087a14cc89702d9099e7578e9d1b1639542b892a0848b0244012423f89e211b446a853d0d8a4ada11cc2cb231d08ae552890308ae2a8a107c013003602320e3c0b90a9506fe17e823e837b0bec3e5807c831b16f413341878afa0f120bec20b037905ce894875682974b9c54b414980c6037c14c414797b62a62095c54907cd03b674d8e6b1d3e0b2448940779d4e01dc6c440a18156028441d40bd8abe155c2d440ad928225ea03dc07b032902a62bc817c8143135420e408986360c4453a4083813e29b43918d0d14c101f613f891a80c7028408680a1011219dc03180a9031a29542888513041e05dc050810900fa020c14d92f90112037c442814b028e066405682c505a60ddc45b80ed06a502a6050816f00c6083c08481ed026e066420b818681430914031c0a9021a018c012409f82e6158a031c0a9020e083c095814903da0fcc2c68665159202840b6914302ea018c05e8199254a112c04f8a9c8293083c0ba80a9014205b405e8a9a827318e447140bd8182031c44240a18152043401280a9020e02a408680a9017a028c0508021016204ac1079143054204e4171848f099208e42454139815202f4050812b041e028c15c81be817b0cb41078fdf025602a4058914305420ae41be81bf0dae1b9c51f811d017902a6054813903d204247fb41398152083c7fa80a9041e4be409c85150152083c0a4846b010604e40b689dd038e02240cc80ad025605dc98a802126422a6c0f0826d01be03d4862842d12fa47741a6822b1a0614d20e3c0a9041e4be4054813905d611ac04480a9029206641078083027205b40f689dd015a04ac56480df02ee170c24584c903c2071c1de91c108e6187a0a9d13b0c721b9c51f86cd017b21d405e413988d60224041807d027202a4095820f01be04240f68727026e051c0a982d38c8226040bd90ff05ce0b4c23740ad8da602b40ca41538e4e0df40a981c7147d11ae0548024827302a40f08138882f09b406c40a983da13d420b816d02de04ac06f80890cca122c23a865f065605ec107810901522b242c492a5250e11ea054c12b091611d410780df021202a456481371a321e5c45a441789ea02240b7812b041e037c196837506fa0cac332865f071228fc2478657038e14ec98081bf0aae128a19bc44509090ae60ba814b0bbe0ae2121c665129908e64b98a730d4613e405e4127824e062605584d116bd04ae06f8239025600920a9c19902a606fa095c337021a0cdc041807d02de090c09586310d3504ae19b8083041e090c03e808902de105c8b38557030e24f423e812b031207b409b4417949a24fa19bc243066e083c0ba8715109206621d7c1ed035d0d4e20b88bc866f221c12142c5910a0b144178559082e1cda18fc1ed08d5044e18f811284870cdc0b6820f048605d40a390911fbe1c9c3c583af008a292c06080a3065a0d4c0988a6486a70d4c15c43bd82620d448d743af848613d219bc32d0f16090c19b83b7077a083c8488fdf0e4e453c18680df238206641be8375116e1b9c33e9039075e071c078848909c21e948c6855b14ce29b4537883114c1156e32c82490ab51e9606f8a39260d156e6b282db1a2d0cde121914f01be0df41ba86e70cfa15f419b445b86fa0dd4287867d17bd090e06f8239811215f422d40a9810601f41078109033208e409b88b508f602a42ad82430c291a6e34d81988f2f02a42374475841e11d440688b48f17037c2bf866502f2022422dc45b032d128e0c984a28eb728ac27289aa80c7018c1f947599566270c54688d91559) (ReplayFast.packedGroup 6 0x313c11182bf015a04c2053cdcd012a3a2c73e8573026e39c406f85f100763a0c01a8e23032e39ec1da87790efa1bd43f5920107a23a0421a89e7014e16ac11e841e826f15cc01a8e231cfa014c01d8247244a1d143c088191a6a065c0b440959cfa025473d81371cfa065c69a80351c46014c6e6803b033209b414891bf01ea483a09bc0351c4609240cb8d34812b373401a8e23012a092469a80a180460a4204ac03b0af20ed43bc8749081646fa047c059243500d60cc82771ca209f41368c4f027a3a2c2b980351a6a01640119391026e39ec6c383e91e5900d60cc8277006a037c2d3829f1d06406498a8195068900d66278199027a3a2c13b8e5104da00d42db8a891d021fe43a887810f32286c73d83eb1d061d4c73e4035833204f42e68c4f04fe3a2c0478d87012a079c333865f006209dc72885af04da00d42be85a51cf6028474087f90e9e286a050c0a109aa10945508f0b0a6e3a242718aa2812b313c1b34035827a3a1c627819904fe079c333865f042a163c745808f1b0e09dc72885af0b9a09b42b587c905e20f8c74280350ea21fe412a8e81012a159c53b4035811e361c0cc827f04fa1e343c081851d023cd480d8e7d009a124c01a8e82830b313c052818514ed04f609e8d351ce209346e682e7244d0616018842302d33f3473d413d82d2361c02c8041027a02341f8916f1cf505a60cc82771ca209b40478d35206e3d642a381971cf6007c745415382c63a1a09bc059042a0104911810d02de05c409284d30ce604da09ece71059e3732053ce8b189e029c7b38e50827704c48b7408f83323a2c13682771ca23f8c741408d811a018c04741258d6e14ba088c459032d042e2118f448213010494e897902160f22082c16d034d03b62be8b6881d317841ea8447255a168c2ce81b8819f0d9402740b585ee0492057c5530a9e485a02fc0df04e217fc2be83eb0b1a0f8c2b588a9093e0f9c02f9180815b037c138865f0e1206a41bb40ab815a02d2042c36306721f143b3407f810e4c540318059042a4004120864f221a24542ec8647063623ec154909b081e274a03bc0630521013e027894300c601dc14840578c72232c7bc404f938202bc4e5804f107226a44df83211386015c03f80cf101e12bc2709129138e11b433a83b707b60cda02bc0af1396080403b89cd009e273c4d486dd137e03a43b9871f0642270405588eb09ae115c0378f85095e015c4e2407f938201dc4e6804f015e272c0558451138a02140738f1d2251013e4e080ed135202bc4e580ab10721b9c41b83b3009e26ec09e83190b4e079c4e680250dc201a4011807f205503b64d480af139602ac41c84af138e270437388370c9a0ecc0af89bb071a254411489b680ff23ac057807f139503a61908396815f27048e09011015d02de1868244816b0f544698a53089902ae4e080ab015f169c4e640ab8be2273405589cd0d7e018c47580e9138a115480280ae8157250c05580b5016e271205ac943135202ac8e088eb00de40d44df40af8156250c03188eb01ba272c4e686e10b9e02bc27085fb07fe1fec058879b087e0fd486789c2815f02ac4a189cb00c623ac2e791ce8157272c03b89cd015e23ac22b80aa815f02d44e040ab939a173c41c89c1016a23ac05789c713860edc07685eb0bce111494980ab239d03b64e689c1016a23ac05789c713861b5436386cd01da3f3c2708529225219d423684a481db1b842e7903a81d317842f680b713963dfc4758063016a250a057c4af015d02de35f80b720b623aa05bc5e10bda3dfa056c3d5015902d606f89cd107202d422889c5138617a42f283b7088a169401189d31176426442f89c7078e074c25789c90402273c86a84c0816b080401180df139a173c012830d075226fa057c6e10b9e115c81d880a815b1afc36692aa81571b1c35f84e1016a44a2042c9cb1386021420289c9080e20e40558077139a1b8422b88eb00c61e9c14a8943078e0f5c4e38201095e14c40e6845f088a122a055c3b7138502164e5838711d601fe22b89cd00ef169c4e040579fe2271a015c18d02bd008e03180430056018c01183ef2376151c06f91d90af6163446e810914b21b9c0cc8f1f01e201ec0e4805726ee122a02bc39100ad00ae031802307de46ec2a380df23b215ec544928f11ba0444086838b0e4a055c2259247005610cc7ac8a590a221b9c457893300af0b34531402b883a134423240238222042403180df004606248988a51015643e4021802b02f625547528701015900ae031804300fe0214055864f21f20e2c0118a51022244c40c4806311ba0424086806901be03d4191802b012a02bc03b80b713c2260449a86691256244c51c86d905362cf41cb876f0e96093c1138153060a0aac24782eb135e0a1c304805709b902de086807f0046294404280ab02220424191802b012a03d40c480af00ee169489880df0c5e19044a08912815f01fc0118a51010a02ac0888109064600ac2cf864f0716043415f80b70cc211141e588a9074a02bc183908d04fe064c92540b780fe008c52880850156044408483230056062403188dd021a03d405b815309b64de484682ff01d102de05590f9020902ae0118111031e02ac8988063162d02ae15c80ab057e008c52881112262042406f81b7016e15ec317894101da25ec3d140ed8cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x7b46eb802307e6009478f81410cca0bb46e180af026215d203ac0970502008c689803101ea0fac6ec804d031236c410e858700ea1c1437a912524020a1a0c4c2811bc20fac031858f23820ee44ca40979bca15cc0118d1301be03d46b79339102e36c404b8dd70502018c1f58de108f2062204bcde50ae6344c2ed8097105e36f2143c43511ae376a140c28101be008c2be8b69043a2812140cde51bae15c40118d1310021e0c38c80df01ea0a046b78fcb1b7a20bc4f68db0850307b46f285710046344c40087830e8e037c07a81831b622da42bd80af014e373c8b78141026109f62f081b91245099e2b484052371097e2b984ba802f1cd414b801684b3037c12ac0250b4e02420dbc1b707ed02163de8084848b3c7c0cc816b032a4c72120c07b033108ce15c829081a31fcc24c80d0846346d45a48fee845b15bc8d34229a31a037c1c9422381463dea000c0010c6908563a187e505b6466a074ca1701d108060098650838700740e141bd8d9606f20d7c6bb035d07ce01190988207008c081405d80ba1bea0f8c023012107ae103852b128a018c22741d3868619220e6c219055907260b685428387003c1ec41bf84321ae20dec61b069506e62c68232835f1b1c17740d782da035a0d3c94f00c623ca0c5c02301c1059e57f8af908e6114c2304101806200ec68b40af820237b4057933c820302bc0c58d1b02ce0fac6fb804d034e08b40808f8282cf06bc0c58d1b0afa069c70581bd1c2206e42d4905f12a616340b38dd50cce06fc3088662837f03d482d86ce837b069c7058063037206f46bc8777259e198a0dec18b0b2e346a0d7c18b1a3606e40d381af009603b46dc41b98316346c2be81a704922da46dc41af8316346c92f8d79035e3c3403a87070e7e49b470941af81f2382a0d3c18b1a36069c6f680331c263f343c187470ae202bc11041a7815e062c68d80df034e35e42098e0a834f037c0d78dc1008a49dc70980af084638042d681a6835f02bc70985af034f062c68d85f1149d02be0c58d1b015e09346ea40af8316346c05782491b7102be0c58d1b042a06641368277015e37047058e131fc635e401881a7163206ba057c0af066217340c58d1b181609b413b827f1b8206e401a83331bce384c1488031045a06f415f8fc9034e35e20dec0f518160dd41bb8b470d1642e46bc40af9c2606640c58d1b181609b413b827f04fa06bc6e085af037e35e4018822d04a63cc439e8225057e070c05781310522018c087832f0cce06f20e1c58f042a16a44c381e6837f062c0df8d1a835f09dc6e0827d04fe17341368c0b037206bc13b8dc11af2062c68d8e13037f3f9470541af835e0ba40988a5e835f062c68d8031181606bc1ba8e13045a0afc2d782251f8e094a0d3c5af0b9a302c198819904fe09f40dc80350666069a0dcc2f5237a006c33384c4834f15cc6058de7035e0dd41bd82bf0d1641c411241a383ce00920c5c1111bda384c0dc8071008235e40c58db9211a1e4c136801f1b81062e113802303720fbc0d181a71b06384c0888ded0af200fc13883b50efa1fac0c580f1052216fc32a8fee83170a3c2f88f67031506e60d18435022237b42bc803f1bee443484683b5148236e20d3ce130346112c70081111bda15e401f80230b5a3d745d441a3822237b42bc803f1c1646ec6fb81a31c0210dc1da87790dea1e149008e671b721e746e041a3822237b4011803f0af20ed4709877d0fd6068c6e0823d23b9068e8088f66831708c46e0411180460442030c22712a245dc02e80610f8105de376866882eb42f480181de82d70a440cc85e3050503ce104817702f2068c43040cb8412018c1c4818b019605d428c817703e6197c03b82710b4e06a42f085e312f203ca065c06304e2032c0bc8b1900ed032e0d381e901960824461818b00c605bc81b89e1130205ac1aa8283074e07aa0b5c0cb02de26040318271052205ac32a41a781960db419682ea8197062c1c4820900c609c4332817702f2069c88c8041019649dc9ba89870791069e104866502ee230c0f482b70316018c13881a70b360a420d3c57b07121b0c47441a380c609c402080cb24ed065e22382810891064e0f683e2831f008c01240b584b202d20c6c037230906268e08994830b018c0e141698d8a1af40f881be82a7037c07641418b9a126417a87f50cfe09fc0f3413d861a009209bc1a30265029e2bb803105a2093411140998b1a0fac2d4409581f2060a038c02307de4d3a01acdcd1d0600d47118095026e3a0404c8d350492012c0538e7b0afa0fac09e8f4500e2361a09ec3eb0afa00d471182491d021634741813d1b0e011433b85a90d920cd406f823300da0f7c0a88408827b00d4711804b04923a0c038c0f900e1026609b809500460fbc04c8459269e01042164137812a04dc69a802307de151c22c8091092239ec0ad8c150efe1eec25a8e86826f04dc04a8dcd1d0600d47118249014e39ec2be83eb021610846c38e8b1d1203e42b992a2826f025474180351c46026469a82490096029c73d857d07d6042c6c380f91d1615cc7c140a7806a388c6e681531349026604a83ef153501c61cf803b0132050438787110e2e1bcc383874500e1025601a8e231cfa014c6e680951d1604dc73880a71a6a092409e87450e161edc743413d9d1615cc2fe8dcd0076) (ReplayFast.packedGroup 6 0x26290851d0a3e08fc2348467000a002211fc5210a3e1eac3c386f90efe0f341e78541243d00260048545232e0f3a04ec23f0d7a02720d0c079015609d43aa847f0fee092c01c851d0a36207c0d084ed0f9a479213ac7f704964e1c3c3877f07621e42125c8350fee02ac2418079103e068428e851b09da02ac12587c6813b1aec04e422f845e20a2125c7a9270e088a117c3fd044712043aa41d18a3e146c0b1822f05010646290851f0a3612cc3da87bb0dea1dfc14340ab849606443fb87910dd602ac41a8045084e07443aa87a10f5a1ea43ca87ff00f23d541c1822303762024201904b0ec9074612580ab08fa20d2055c24b09c21bac3c8856f03221fdc28e81d10d6a00fc13a8755076a1de43c187850e8e0fec81887650706109426381bb13ea432c0554275807e12da125c81f0f221bac03c82db0d2213ac3e7880305e5064637587910536207c14b875509d61f443e687cf0e8e1fb44018f6d0322204412582bf07062024313827485371bac3c8829b106a00e42b783b50f061d1c3ef807885370a5c23e8754852f08b403c4287a43e0f3a10ac57704290a06290851f2701087617482eb06520872055c521166e146c59d851f167202ac595426f876e08a2125c69115e9090e02081b1082908d622f93228443008c1a041fb8d5e0dd433e86a683f3013c0fd81f9120107b6097800681a307b4068421d83da0d7a092c1ed0249017e0f6805e828307b40a040ad83da02b202ac1ed00a904ae0f6812a816b07b405a421183da0cf203ec1ed00f907d60f6824283df07b437b41e783da149a0d7c1ed035d077e0f682d880d707b4035400383da000a071c1ed01c507260f68a76838307b4564412183da04820d9c1ed036506f60f68418834707b42db419b83da12f20cbc1ed081906260f689a682ff07b4344417b83da195a0bac1ed0f1d05c60f6860e82d307b4395415f83da12620a6c1ed0a49051e0f68522827707b4262412783da121a084c1ed061103e60f6824a819707b40f340bb83da077a052c1ed02bd0276881846d1a9502660f6821708c50256817804e811f1d8c0f6809901764064195864f00c609c4047809d10d2025430991d3002600842c7857b0cc215ac2b68179115248848468547014a1ac42d39093023e1cc2052c1ed041e0aec2438a2302f5027605d864f00c609c480b81a90521026e06583768133145480c82e1012b193c1958063068d023e10888c280ff013c0bf814680eb07b40d140738d8a246202cc5e3046a168c2ce88910391014e4bd80df1689010e0f685fd0a4d00b62f685e713a625ea015c64d220500660f68108802f17848868302800f07b40b68de500ea00646eb857d000e01146ee80170b1e00ac016826f011e378c68980ef02ea0cd40f7806d0d22093405786651b9d00b600c8dd7076e00646eb80070056005c6ee8de51bb60fc468980ef07d6376421b80450ae601d4519893124ee09340378dbd1b9e267473385cd0d2a1e1448a87e9232900ae00c8dd7000e011403a801e802f00646eb8007008a01d400b801f88462f6200bc0191bae044410e80071bba011403a8ddb002e0fac6f08dd9013a10dc93b8093032e109c83e8de30a5a28f200bcddb0032375c2be800704de378c6ee8de50b5a36c40888d13009600c410e85730442293c39e87410f0a1fac79f8691015e12046ef91e708aa3e0a003c0191bae35bc00381111a25001e6ee81ed00d23794003926d043a09346e785cd0032375c00b8dd907d60f9404b85931ff6017c23240179bca001c936824d1b9e01a410e8f6d002e007c6de4017809a0e7407c8de5000e49b41268dcf1eda0afc034821d006e16bc7f28fe3002e0cc413686171b85007e13b87f505ea1994098400780d2379401b80191bae15f42b9873d0e8a3efc38b8ddd01f245d40168fcb00e6376c0038dbd1f06087404c858f04ee402c3fa917b0c020bb417a8331054a370a00cc0191a2600ac846826d00b237940218dd900e201043b08d6f003e36f2021c3c71bca0064689802b211a09b402c87611b7a16bc00f8d6f2446023c01f8c1520fe1de42f88f310ff2376c00c8d131bba00ac2c79037065601fc6e7402b9b6200ac6ec858700a600fc6f28571073601d45f48bed182a1de43be86f50fd60f4c1e884351bba480421d843d1bb637840218b51092a125c79e8ddf1b7a16bc7b382570a9a45bc04d85f10bea188c33687e3122a02bc0fa847f0a71010e0158dd91b6230543bc86f50b0e014c1e984910756010c341813a808700ac6ec8db10b0e014c60a87790dea0f4c24880191a2637749008ddb1bc22d446ef83d1086a049c3bf87cd075601d40b6847f1bc610cc296804302523eec22084b909da066c89f4043805637646d88c150ef21bd400c8d131bba48046ed80a5008201d46e1916f0582373c021817103820332015c03f1bca3f343c187470ef21e146d880191a2601d46f2854707de46ec048934f029a10d40208d6f267a457c7b682471bb60afc6e78d83088605c40158665027500ae0f681bd03cd006600c80750521006601980691bca15c40b685f10bfa17fc6ee80251f9a1df43f58f671b7a00646d880951ade197c0d4850c803307b43b08277003205a4015409980d201d46e78179049a201447240978afa026203acddd01ea0a040118d1300ea375c0c18db1012e)) (q (ReplayFast.packedGroup 6 0x2962cd85a1004609c4071865f02120244196820f029a2c64364816f12f204443768379026a029409b928703e904de28387b8826b10cc26585070365038e011809103b6023c81b816b0046024404785a10d92083c376813b056a4c54088859b04e2038c09b80fb0b2a16fc2a881350f462bda09dc5a10d92008c048808f02a6076c107859b0dda053c07181d302760b9a0a7c023029e02420a9c153004602440eb81110b42166c37686c901c60a2c16682eb085a29920a9c0230122076c0a7c08f206e05aa01bc03f006e36520a0c0df0032050433280248283037c55d801f091d04de0718668826b18f44918b4482672a5c06f8900823b2b1c06f890881d708ac4d1811e80c3037c03040d582f205b443080410ad9029e2bb82d1229a029a043c1c5034a013a040c081010e133a061c0f1263902f60f5855d13c9027604e80df0802173412a409d8b9a0a92049c4f1013901e606f809680cf02fc44583ae80c317849ad405b857e016c166400b801602f483a8093017e041c08783b700f20fc41f580450afa01840b682e905d64d0c0a081210b22019c0618199039a49d41148686818704740d7807480c3002c05e9075012602fc08383b700f20fc41f58045075e06ec1b6848901860b9c18681990b9a018413d82ac80c309b406c80bf00c601142be887f0d8208a403081c681870864445916a817b002c4fc83b7008a024c087831f01aa018c06f83f107d615f401285cd033211bc0d092ad25aa21ea049c285001501e600583eb221a01e400f8923051d007e022801e80f3002c1f587a70afa4c4c21185cb0d9a446c35f85f70d9a039c03186690652024c00e802702da15540ac8078812722e492d904a80e724b4415400d946a01142be8c0702660e1c79a81b904e20032005c00b1409013676086911d7d00360a880ea80170444012800d017a01142be800b253a04d436481990126002c088800d0afa02f4022929d026a0a441388f4501863e3c194865f0b360cb4026824500e504d609a8171036a44fa049d22101261852005c00d0222002c3bb86af05d204dc2be858f01da493c17a8fd90cce197c2f1801b031209e209bce490ca61a4c5534135865243fa05ec1110afa3d1402280df00c6030407680bd1512025c325861100e74b44030c99526a900362be8f45045e003406f80c101da417c06588a308dd0036117857d1e8a28d4030857d1e8a184432f8a35008a003413a834480c312c40f2404d8146228c04985d3019500362be86c88017044401280af001a0444005857d1e8a28d43bb8045061a0134333861106520cb442b8a2d143a12244a98a2108be058c7828f970d921dbc0c987b3093a28a4238846d0d521d6c070806c809b0134057800d001615f47a28a350eee01842c6809701be199c194865f0d920424039824480c30924017857d057e04cc0308edf1c7e16b407685f115a501861248611065a018421b8ef11de6058c27f4061865a265c0b1806f1c9a054c492404d801a002c51a80450afa3bd40268eb300c2092472780ed07ca03bc2e68335065a3b9c23c85b51e0d01863bb8f09001601140304133980e111a030c57d066a28b42968f06809b02bc0068111061a09340b0817912a500360888d6b146a356c2d687771ad202bc2be82bf007645e456986970be235445b4905f08de028c08e883f001a0b74012400d81960b9a005cf030ae628d477585ad0eee3c042be804501620afc057804d007601841ab822515a645e475482e70e7a1d1436d87850e52002c6b2800d086a06fc8f38ef8801715cc12681611e9604cc005819d08224db2030c03b1e0615cc15f811105ba359401a8225022e1d14394814f0269013678180af00760afc76182e905d601343bb8a351e024674775404d8ae600ec11287450e5204446b283eb1dc63bf40268163026e097c31a8f011c9603d4213858f00c23f620a7c0af02c63bf2009c33b2482028c4c8856103aa0aec94a81df0026053c0af8ad0816b197405a862d0c6e22aa032c59900ca05a2157ceff0d263c02156d10100e90aae14f8d08816f037c2d380b68553037c138881a854b063c148429b8362031405f888b02bd0a5e3738639106e1a9a143c8bb1fe1075e0eb884680e7037c13886c500e61432140c13b05d109e606f82710bba186213ac0df04e23cd413e820101d505560aa84a903d21ee20e4d0910f71029605287c90391098e6b286911ac5092e0519104847f04bc1b28006845f044401242238b7623ba0eac27904c5074600d813a834309b406c88aa801300247994191801218320adc00903a9042e0048702816b1a8434e80a481130ac405a808f0112280c18789fe816b27f453082b1062a023c52e40ab868a037c681408b9546013c2748aa680f30ebc1bd405b816a04c2004c699001220a403c80ab02c6022a004c00900b6068402080ab0116056c906400980121aca055c0090d6620d403c80ab02160fb4117410b81560684241881f0afe148408581d10f221d9479591e68117147c28d877b1829002600481a10a42147c41a86990f2215c4111804100460eb40c8877902b61bd41e780490115088e0048835105215c414086f50ef24bb403c41d1844602aa004c0ab04461a640048835047e1eb43ca81a100f20744414824b084645a2125c0ab0906207c290876523ce1e4211fd38700f1) (ReplayFast.packedGroup 6 0x22a051c0df0016042a038c2db1a52342490e801f1ab1004e04680128097345c1248db4806f0d84749403193aa3a9a009cd65049a3aa2004ced300963a6c0388e5b01e620bc71c8247011a3b5416880090062180430386051cf23b3409485830e861f9417986930d223ad4768833b002606ec15e816d016500c60468ed500963a6c1688037033e087c01882470296354c71c808f244500de0388e5b0146012c74d808d1daa1a4c3488eb51da206ec93780a6801303cc0158ed3011a3b540258e9b05a2365401b811f0d261a3c3468eb52246023476a804b1d360b447b6873d0f0a01c472d8c8b0c0e180c73c8009067617547f7915f1d91047e769808d1daa012c74d82d11b2a19147b640f3809601c472d802501c7169c06f81f100860064079824a809701c472d8217014a12840258b1924823fbc021842d0c56281a025ced300e2396c05280e3011a3b542bb84a11c7208cc6a9862b0062012c9a2873d0e861d243f2819904da47f411b40e3811a3b5416d8de880e33b4c6f480710b5e023476a87df0e7a3cc4205825280e30cc408f8d95027e02340a18e9b029a3b3430e8f6122d604a4175812f049a091c6a98e3900820c0417f92230b1e017403883af21ee17e4071412f85da3b546f487df0e861d7474d82d1025e0c920a6ced51bd208543ef414b849a091c6a990371c71050e6f4808d1daa04fc198822d1d9a3d84194916a827f023473c8de9007615cc16382250e821fac3a187e5023e36541998eb506623b5430388151da206ec1bd868b04ad047e08f808d1da9047e08f8de8814f029c6a9412f82ca3b3a08fc2db08163f2206dc06312c902860528268813309ec0f7408d8cca0264046825881331994152408d80c609c43328099014205e4020808d12f215b489f40a18cca009402180a0813319940bc8099011e40da04cc6650b4e167c0ed806304e2026406d84448187163406f8199018605aa08ed06521060dd2086c36b03d9040e14882710a26015a075c2631ac1022e04586fc81c324e47cd40db90fe0a3a067c5fd0b6201d2049c0df04e2197c0d44081821a441203bc07f054e027a015cab1152e00ac560807712de024c56584af010204fc39c818b121a1cbc508408181262b2c027808109d213945678977158d020654b802b158201dc4b784af1a1a020406d40938a122b3c83e9373009e052c54b84f3158e1b7c03b896f03ee0e543b687e70ee61da444093230c42117c441402b81c22a94015829116d62ac2015c04f019e2b3c54b802b14fa0c5c0818acb01d6024a081c4e901b503ae45987730ed206b427390790162036c1fa8acb02b22ac2015c0cf159e013c54b88b30ee61da40ab802b01d5024e0498ac681d73d3c11a8ac6819f013c0678a9714de18ec37380eb1596053452c8ac7061a139406d40eba1620a42067c5051596013c09782bf152e0c7406780db09ca2ac4563863f06ea001a06dd1f901b62b0425780e180ee25ba06dcaa5040e1b942958739072e203c3b987330b4a0a1c55c811f0452114c03181490046038406d8025009e033c15f832f06b2437c08e40db94de2a9429582070dca1ce41cb880f0ee603ac56780db06ae050c0a540eb8c9a20dc89d81bd0196169445d811e81b729bc320896f0a560e04075810301b608a2081c0230e7203841db8103009e4a4c55c8153158d03ae29580eb0519050e32084fb104208a4011817d07aa0582040ca97019e29bc543814b154a02044f88a7d062a2842040c30d0e7207840a1808112dd050e18b829d14f9046e12e85c0821709fc056829081ff22cc953907881d313dc84540b3816613dc50340dba54a0a52059c0b30a1e281a059ca0d009e283c50985170dba19bc0598a0501b603a426140db809e284c50280b3141e036c074c4570b4e284206dc3f50166283c36e81fd09c214cc3ed871d01d203fc88380db1412112c4fd40e987ea02c48498a04816702cc5058a0f03fa13840d384af02de0e8a059ca0f03fa138405988f3140a037c5088a0f0206282469285d523ad02ce05980db01ba27ec50489a3140902ce5078a05016622b47e784a701d22842059c181141e07f442787d50fb61f843df871d264641e422f83f51e9e27fc1c281910216253c08d8143119a282425383f9220e3e14059837082df1f843ba88b3140505b63278641065244e206bc0d703761c820b4c023042501360268ec282c3002c1f9415f864e0902092c2e30919008600880208087169c021410d821a0492013c0270401006e00d81c282bb1b5c22d402f805e1bfa00cc10d0031056e44e862481df1014077412b9d522c5474d401d880a136442f86a9078210a2007c15b153613840ae840521da217c2b48267170e1364363846d0256003c00e86a9077e10a20aec0df1536138429580230cd613a457388f682b713f454d408181023f6a0acc503085d054e3ee8713115a1da439981f71666060483c815d0872056a0a7c0e700460f54831906107e6412c99c414d8c9a236a09dc2b312e9008601080a30c2904d62bb85731e05038e08680d2814b16e42de80ca813318bc04c4043804602444bc820f022216842cd827101c60c3432f8665065a1b2458c8109029a010c98a80a5026204ec2658b45026904ee32f802304e2053458c866502221bb414481370a8e05fc7f041358f92132c55b835d0ddd))) (q (q (ReplayFast.packedGroup 6 0x280c4188a08802700241d58001031e199403c813501ea01140058013084e03442e6803b1c7a3e0408a81bb00d1004e0c786650012002c1d58001033209b406c804b00921abc0104009801200fc0c780230cca04d407a83b50f061c643a3801f023e0634037807d057e3db473184cd002501f6011818f0226082c0cc80e52672199403180f5065e0e441ba865f0cce07ec34f805500fa34a40c18e1880df063c332811522dd007e0c78009003e00543328135007e0ed43c1874700920892025c18f020e018c197804b00d3063c08781070cca018c0cc832f06fa193c02cc6e7020207ea024c18f021e041c3328063057e0454926832f0422012c1ba401f831e043c0838665026a018c07a801f1a563ee48d482bf009204549268145065e0bd410882f90d020dd201dc001003f008c0128d17033209b406c80e5003e351c01d8d6505c602d411d8a068077099439e82db003e351c6b18573061a014407a884f1406069c4fe81ff05ba34cc30385d10751007e02c8357140600ec00f8a130d5e144c85880b28077358c01d857305aa27f416f8d3309023574305835b2581016699e800880a3037c015404d8cf21a141bd404b818a019a01bcb15000d00be06f802e8033169c00c402f8206026a00cc04301be01040178979003203540664033885e11f4216403180a60042017c0df012100860258a1880273c0c72484ee8023037c0468011005e02c4009803104c20bac47e4013806613840268021040a42ac3ed871d0022077407e8069002600c6186803309c2008429580a0802700dc009869300610136008803309c20144010808d1532203c18682eb0111004601984e100420d5c821805101be17c40cc8a990266004436e80b11576276c22580dd151d00ce2ff808d01be09c40268069006601447bc867b118e0a7c02c8aa109ca2a6c458804e806700cc2d38aa6809b00cc046804d061a01bc357802f0162037c48780fd0e3a1dc454c82031f2e0e3c03f8acc80df0134186802f016200cc06f835700de243c54c80fd04060e62037c1dd000200bc04680df04e23de446380191aca2c5468b404d811a0774000899922dd00ce046804b006601340754033811a012c0ee80010be200cc03780811e062c5470440818d160eac34884df0dc6399415f8b7d249901be7808b151c0d013601785a70031012e025804c80b30a7c8048aa280a30664046801100a2169c08882a880a3004404686e90d16008429580df04e217c4186880f0dfa280c2ce85a3118e000406b8109010244fc409803f0b663922010c0df0042066400880512082142406940518b4e2a8a010c199002200840288059141e0c8418a896d011e29ea02cc0df00b218440694051804217fc00880b101be09c42f88a0302662a5454c8059227e013c0fc806f01fa1c6c7d2805114fe14fc0424059830a02da010c08d0022016454a80211f1e2a6402580df0a06034a010ca03000217c409985ff011a004405885e301be3e3c02781cf0e9a01bc07e824f0e36089c7d280210356441458a8d6480df01bc802896080b3016404a80a18b4e1bf204ac08d002202c406f8271012a00041d58f8f009e07e41c787730e66073c0d590af02562c6447f40958bfe004405880df11e6284c10186df072a1dcc0e7809480b301645078f8f187101661ab808d0022037c138805900fe2b3428580bb003e2c642d880e3222501fe06f82711f1e4c5489f807f010b03dc06740598bfe037c02c890b121e0da404a40598bfe01bc02c902f200a0b0a02cc3570bfe023400880df04e22b3428580bb0dfa012c0d88058805f0664008c5a70bc609b406f8271011a010c2cd86ed0b42049c1d580cf00ea000446587c924f204bc186801111e6280c5008a13141a080c40387730ed61f743af91331f2a283c1499005249a04a2008c12f061a049c2d080df04e2166c2f180430dda01d43e488cb019e023412880a5014223140088193030e00bc2448511010904be02185e300ea1b1404681768253037c1554127811a037c13880430332178c06780751196009406f8127011e0ca43568377053e351a093c6ed0bc6049c15f916f0011049e0a3837705ae298a08fc08d023e35d458a8da8823f369c6ba808d1b52000413286710e861f9410a8da11b2a0bcc348847d1b49044600c8024821708240ba806a807300e4901410186ea1a7c02a821100fa4bda079c15d0271015612d80548177126c56640a78cce02940cb4097897226cc19f84e51369022e1b78a3680e30234054404b87420aba017c611030d007e6b185d71a8d00060048111001208bc00481990002012c04681010cce197c9aa801f04f6032c01782491aca1f7c10a82731aba01c4699402f826a348472582db005e39141398e2100e307bc09483490652049a00fce4904da03c410d80710492392c00f82db243a03947e48e4110fe29146bf407181e209b46b282db00e2487468480e51ab221fc522401f9c960b6c90e8fc91c82007c6bf40018b1e09dc136808b012e0ee4000409d85ea07447ec4001811a0a4403191c1013a00044ca8e048003018c07a8001132a3bf2000c135061a0b6c0008efb1cc20dcc7e4800b1b4500063ef87450e520b6c0b18000813b26546af408b813a163c13f82770afa023413680d901be197c2d380bb01160a7c68b80711ac9022e1868f9b262a) (ReplayFast.packedGroup 6 0x2401880350046059c0d6842b02621aac0db8038807f004c33288710f3e0c2c0f081d903d201ac226805b02cd00b6012803d065200b201ec0250de23d040ec90d30eee40bc29f85fd003600f4194884b004a19945dc8280807b17f432f8665065e0c2c99a81e6807706b4004402f8b4e09f2014c5fd00bd009e01385a70009009e0028015802a08240148027008500a600a81850076141c2f0844d1fbe042a00ac185002a08240148327005b00440cc807b0155005601781c501c2010400880610155000e00a81eb000600b201cc5110911000e1018002800f00140cc80070bc6169c056809300620ca403d4007800a001c0dd820c8003000411140378002162a01ac0010b0100b600080bc8057293407d40278002090a011c00104d50086000816a803f0004036401d800225e200dca4d16310056000855c802729343e4400f949a2312004c0011251001e00080d2800b0004148400391e200060009075001e000c5b580008007014c0078a510002082c0118edb017e063c06280e700c60664952844b221a006c0328591009203c4090832f00f60db411840018012001c0c78063021e041c0cc8015000a0cbc327800106fa02d402c4001831e001c002819900120054083810f23821994007801f020a00048258079089607cc0294001800e470400080df0026123c0e0848b1ec2000c0988119122618242254005801200540038005003a003c00fc199031e008c03185a5130e01d4091834f034100760028007020e043c0c7866500160ba42ef821c800b063c1718329000e002c0098f1f0009004e01183f3001d001600285a5001d00160c78009000e0b8c0058023000a171c057803d01520ed43bc8fbf05ba00d408b858d0cbe199c15f80150332037c0cd837b06620154151846f0c020682002c58d031e002400382e30016197c16e82bf002a066401180050c6600fc0078fa10b4a18040cd89d303420dec02681a3023500162c6800f031e002400382e300160afc054915710061e043ff8fbf0c0e197c00a80230b4a066c1bd8331054608e400283b50b91002600e8009144a216c00984e1052e28ea004d1c1003e002444d804a8013001c00f80e70182031c0878199221a112c44e842501e6015c321836f0011007e509801d803e4704345801300a2138406f80010532349400e83bf01d1007e345801f1449004e0c7830d2382283c00991fa803f037c8e0818f061a00040318a39029e01ca009d1c1003d001e0c78007002647041868a03141e284c00f92b5009d001e0118015001e063c009907b000e00841dd80070042004c0cc802d06f5001e003801306fa004c011809f006d001e0078007033201e48e08001221a09ba003c00f031e06640038071002a1994013827b0055009e009802320f6063c07a83bb0042027c75c8d9300723962003c18f0cca008c00a800f004e001c02391c10002066406d814900ce15440ad848b08ee274a033c001033203c40a4402b814e122a003c0270026008c0158021013e001c0b18d0a80570664009837b06fa00ac016c27b03a500ae0c78023002641ec06f846f0d8e25ca013c00f00460fcc03191c1128a063c3328013061a000406f87931f6a00ac02785f5004e1e24041848b0042117c1ab89f70eb210b41fa8173152a1cec5664027801e008c1f98793004e3c7c0b18023002641ec0168077000d00b60c7801306520df2013c06312ca10b41fa801323820004031814912e2258402780ef01fe25aa009c6390026041400740138026063c218819901ca12fc1ba82e3004e3fbc225802d0d3e032a029c229000100b68e08001085e014c41b8bde804f063c0cc80e5002610c4141837505c612fc0c780df0cbe032c0bd883701da123a009c02320f647040c7800100c6037c33e86390332044c45087d9011609ec2f585e7027615ac2be90c50059003e06f8aa5238200040558aa3004e063c011800f0026066422583f516e20ca403d836f153641b40278a8b154e03fc55040278046003c5b88063004e019c03489e3131a2ba40868b3480d3008c0078b71004e063c0cc844b00ce4ce454d906d0f7a101c88692a50cee039c18691f900de0f741ef815125ae01a4204856b078610ca037c0630da101a6210802307be0544023840880cf018c09c89651656013c11f8af6804f008c5b8818f00c60df41ba867d254a28da007c677001e032454d400f95162a6c0c7830d15463e5c3b987dd0dc20004027802723f220cc95a84e115422a9c00784050ad219ec08e9002804f030406380630da20f840134057831e17dc321812520960e1a013c02725a20f7c08c4051812e292419f8a468097000406f91628093041c062829b00ce072a01bc0491a8604f469b8665006e3542024cd4f009202346a88007010e08b43f740499a9e02346a8800b009233f400340498ae6109c2118d4d1a8a1a4479f87f10e8e1f7c0034045808a037c940404581be09c402b403b8a2200c2010c18f00270ca40008023173600840098213015500860cc865f0cce02640ca40138002004c0b4822880272e6c0468329002608844c2916b0332197c33385a50132073200fc0df0002018c69280b9029e2812009c0131e3e0ca40c74013804606640f18199221a000405581f3045100262e280f88003063c004801302d20eac0008079061a01440cc910d141e)) (q (ReplayFast.packedGroup 4 0xa24003801b0cbe166c2f0800b1fde04b4010400b82aa06e2004c5e10012141c22640098bc21bb43d88001085a101c0078193000e006c7f7845d0185001e37687b1011a168452c802b080e00ba001c6f125661ec2000c0010b4e007493780010b4e07c400a80188003169c0128009000e212c0048003000205041f24001808a066455380250012001c001858f0b9a004433280b1002e017405183af0001002600181990bc60094332800905d2106a004c0250b1e17fc00d809c8007009400180071096000c0048025008a17f404983768013009400180070cca002c28080250cca000c003800b008a2a9c00880b1000200240cc40018046123c27b803b000100260a0844a800700440128045016200f400480270026007c553800d02be000a006ca2113562c0c53c8a1e800700940228011007a0024013801306c638d4332888d001a007c00186911c6600b40188b2a805b0094332830d01620e3c3b98733005a013a018c425026d00b60d690af164a08f40e4401f808a0d8c01286650162007c01a8023000200dc4468e350dbe1a444c9400d86c6003400f8035004600040b38037111a0b24150401380360092004c0250036009432f859b0b421bb401e8011008a17f40848013005a0cbc01f80a503463dcc00880250cca011405893690372) (ReplayFast.packedGroup 1 0x50b4e000400180ab0021000600482890002117400340018f6200040148032800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27029 : (runProg 6 (evenMask 217) (s27029,get4 s27029 0) p27029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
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
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h116 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s27029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1896 u38 38),(R (R Z6150 u74 74) u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,(R Z7151 u74 74),Z2912,Z2912⟩⟩,⟨⟨Z176,(R (R (R Z4278 u22 22) u38 38) u86 86),Z176,Z176⟩,⟨Z1171,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1171,Z1171⟩,⟨(R u106 Z2170 106),Z6535,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3163 127),Z7611,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1382,(R Z5548 u36 36),Z1382,Z1382⟩,⟨Z2384,(R Z6712 u118 118),Z2384,Z2384⟩,⟨Z3326,(R Z7829 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z622 15),Z4974,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5853,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6926,Z2594,Z2594⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4028,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R (R Z5258 u36 36) u84 84) u96 96),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1955,Z6280,Z1955,Z1955⟩,⟨Z2965,(R Z7325 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),Z4419,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u17 17),(R (R (R Z5377 u22 22) u36 36) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2230,Z6556,Z2230,Z2230⟩,⟨Z3216,(R Z7655 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z446 65),(R Z4856 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R (R Z5653 u36 36) u96 96),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6772 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3399⟩,⟨⟨Z689,(R Z5026 u38 38),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5996,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 (R u116 Z2684 116) 124),(R Z7016 u104 104),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4146 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z5298 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,Z6412,Z2015,Z2015⟩,⟨(R u124 (R u106 Z3007 106) 124),(R Z7370 u104 104),(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨Z277,(R Z4576 u36 36),Z277,Z277⟩,⟨(R u18 Z1290 18),(R (R Z5405 u22 22) u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2318,Z6608,Z2318,Z2318⟩,⟨(R u127 Z3251 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4894,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1481,(R Z5729 u96 96),Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z6828,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3491⟩,⟨⟨(R Z720 u74 74),(R (R (R Z5078 u22 22) u36 36) u86 86),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u106 Z1756 106),Z6063,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2750 u118 118),(R Z7081 u74 74),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4232 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1069,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1069,Z1069⟩,⟨Z2095,Z6472,Z2095,Z2095⟩,⟨(R u124 (R u116 Z3108 116) 124),(R (R Z7469 u104 104) u108 108),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4706,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1321,Z5520,Z1321,Z1321⟩,⟨Z2348,(R Z6654 u108 108),Z2348,Z2348⟩,⟨(R u63 Z3272 63),(R (R Z7777 u104 104) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z579,(R (R (R Z4941 u22 22) u86 86) u96 96),Z579,Z579⟩,⟨Z1507,(R Z5782 u36 36),Z1507,Z1507⟩,⟨(R u113 Z2534 113),(R Z6865 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3591⟩,⟨⟨(R u79 Z747 79),Z5137,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1812,(R Z6118 u74 74),Z1812,Z1812⟩,⟨(R u127 Z2840 127),(R (R Z7123 u74 74) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z785 79),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1901,(R (R Z6164 u74 74) u118 118),Z1901,Z1901⟩,⟨(R u49 Z2927 49),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z185,(R (R Z4290 u22 22) u86 86),Z185,Z185⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5362 u22 22) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z6540,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3175,Z7629,Z3175,Z3175⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4794 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1392,(R Z5554 u38 38),Z1392,Z1392⟩,⟨Z2388,(R Z6724 u104 104),Z2388,Z2388⟩,⟨Z3355,(R Z7851 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z646 79),(R Z4980 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5935 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6975 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4060 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R (R Z5271 u36 36) u84 84),Z922,Z922⟩,⟨(R (R Z1971 u104 104) u118 118),Z6304,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2990 u42 42),(R Z7338 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4470 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1264,(R (R (R Z5382 u22 22) u38 38) u86 86),Z1264,Z1264⟩,⟨(R Z2238 u108 108),Z6566,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3225 u118 118),(R Z7672 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4863 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 Z1424 124),(R Z5671 u36 36),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6786 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3418⟩,⟨⟨Z695,(R (R (R Z5057 u22 22) u84 84) u86 86),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6006,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z7021 u104 104),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,Z3697⟩⟩,⟨⟨⟨Z88,Z4178,Z88,Z88⟩,⟨(R u18 Z973 18),(R Z5306 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2025 u104 104),(R Z6432 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7381 u104 104) u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z288,(R Z4608 u38 38),Z288,Z288⟩,⟨(R u18 Z1297 18),(R (R Z5411 u22 22) u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2327,Z6627,Z2327,Z2327⟩,⟨(R u127 Z3255 127),(R Z7741 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4916,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1491,(R (R Z5756 u36 36) u38 38),Z1491,Z1491⟩,⟨(R u49 Z2515 49),Z6833,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3498⟩,⟨⟨(R u15 Z726 15),(R (R Z5083 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,(R Z6075 u104 104),Z1782,Z1782⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7102 u74 74) u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3743⟩⟩,⟨⟨⟨Z141,(R (R Z4255 u22 22) u86 86),Z141,Z141⟩,⟨(R Z1074 u86 86),(R (R Z5334 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2105 u42 42),Z6490,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u124 (R Z3120 u108 108) 124),Z7567,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4741 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z5532 u36 36) u96 96),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2364,Z6672,Z2364,Z2364⟩,⟨(R u127 Z3292 127),(R Z7797 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z586,(R (R Z4946 u22 22) u86 86),Z586,Z586⟩,⟨Z1516,(R Z5790 u38 38),Z1516,Z1516⟩,⟨(R u113 Z2538 113),Z6880,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3613⟩,⟨⟨(R u79 Z751 79),(R Z5149 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R Z6125 u74 74),Z1817,Z1817⟩,⟨(R u127 Z2849 127),(R (R Z7130 u74 74) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z791 79),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1911,Z6242,Z1911,Z1911⟩,⟨(R u113 Z2946 113),(R (R Z7166 u74 74) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4300 u22 22) u86 86),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5367 u22 22) u86 86) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2189,Z6546,Z2189,Z2189⟩,⟨Z3194,Z7635,Z3194,Z3194⟩⟩,⟨⟨(R u88 Z396 88),(R Z4816 u36 36),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1396,Z5560,Z1396,Z1396⟩,⟨(R u106 Z2392 106),(R Z6736 u74 74),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3373⟩,⟨⟨(R u79 Z657 79),(R Z5006 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),Z5968,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6987 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4098,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z935,(R (R Z5276 u36 36) u84 84),Z935,Z935⟩,⟨(R Z1975 u118 118),(R Z6323 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u124 Z2995 124),(R Z7348 u108 108),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z247,(R (R Z4516 u36 36) u96 96),Z247,Z247⟩,⟨Z1273,(R (R (R Z5387 u22 22) u38 38) u86 86),Z1273,Z1273⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R Z6575 u104 104),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R Z3229 u118 118),(R Z7681 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z480,(R Z4868 u38 38),Z480,Z480⟩,⟨Z1447,(R (R Z5713 u36 36) u96 96),Z1447,Z1447⟩,⟨Z2477,Z6808,Z2477,Z2477⟩,Z3452⟩,⟨⟨Z706,(R Z5068 u84 84),Z706,Z706⟩,⟨(R (R Z1735 u36 36) u38 38),Z6026,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2712 49),(R Z7057 u74 74),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4198 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1023,(R (R Z5314 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2038,Z6448,Z2038,Z2038⟩,⟨(R u127 Z3056 127),Z7422,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4676,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u18 Z1303 18),Z5430,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2339,(R (R Z6635 u104 104) u108 108),Z2339,Z2339⟩,⟨(R u127 Z3259 127),(R Z7750 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4923 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,(R Z5763 u36 36),Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6838,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3524⟩,⟨⟨(R u15 Z734 15),(R Z5093 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1788 u36 36),(R Z6082 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2808 63),(R (R Z7111 u74 74) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3749⟩⟩,⟨⟨⟨Z162,(R (R Z4262 u22 22) u86 86),Z162,Z162⟩,⟨Z1142,(R (R Z5339 u22 22) u86 86),Z1142,Z1142⟩,⟨(R u106 Z2113 106),Z6502,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3128 63),Z7577,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4764,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,(R Z5538 u96 96),Z1364,Z1364⟩,⟨(R u106 Z2375 106),(R (R Z6684 u108 108) u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3298 127),(R Z7811 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z608,(R (R Z4951 u22 22) u86 86),Z608,Z608⟩,⟨Z1536,(R Z5802 u38 38),Z1536,Z1536⟩,⟨(R u49 Z2547 49),(R Z6892 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3617⟩,⟨⟨(R u79 Z755 79),(R Z5154 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u116 Z1860 116),(R Z6130 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2859,(R (R Z7138 u74 74) u104 104),Z2859,Z2859⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5234 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1919,Z6256,Z1919,Z1919⟩,⟨(R u113 Z2955 113),(R Z7300 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4388 u38 38),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1242,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1242,Z1242⟩,⟨Z2210,(R Z6551 u108 108),Z2210,Z2210⟩,⟨Z3200,Z7642,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z415 1),(R Z4839 u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,Z5581,Z1402,Z1402⟩,⟨Z2401,(R Z6744 u74 74),Z2401,Z2401⟩,Z3380⟩,⟨⟨Z669,(R Z5015 u36 36),Z669,Z669⟩,⟨Z1659,Z5986,Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z7003,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4126 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u17 17),(R (R Z5282 u38 38) u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1981,Z6402,Z1981,Z1981⟩,⟨(R u124 (R u106 Z3003 106) 124),(R Z7355 u104 104),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4568 u36 36),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1285,(R (R Z5394 u22 22) u86 86),Z1285,Z1285⟩,⟨Z2295,(R Z6596 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R Z7695 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4877,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1471,(R (R Z5719 u38 38) u96 96),Z1471,Z1471⟩,⟨(R (R Z2502 u104 104) u108 108),Z6819,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3465⟩,⟨⟨Z713,(R (R Z5074 u22 22) u86 86),Z713,Z713⟩,⟨Z1751,Z6054,Z1751,Z1751⟩,⟨(R u113 Z2739 113),(R Z7067 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4216 u36 36) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1049 u17 17),(R (R Z5321 u22 22) u86 86),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6456,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3063 127),(R Z7442 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z300,Z4692,Z300,Z300⟩,⟨Z1307,Z5439,Z1307,Z1307⟩,⟨Z2343,(R (R Z6647 u104 104) u118 118),Z2343,Z2343⟩,⟨Z3264,(R Z7759 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z562,(R (R Z4937 u22 22) u86 86),Z562,Z562⟩,⟨Z1501,(R Z5774 u36 36),Z1501,Z1501⟩,⟨(R u113 Z2530 113),(R Z6856 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3572⟩,⟨⟨(R u79 Z743 79),Z5114,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1798,Z6099,Z1798,Z1798⟩,⟨(R u63 Z2824 63),(R Z7119 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3760⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u88 Z1158 88),(R (R Z5346 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2128,Z6518,Z2128,Z2128⟩,⟨(R u127 Z3152 127),(R Z7590 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z366,(R Z4780 u84 84),Z366,Z366⟩,⟨Z1371,(R Z5543 u36 36),Z1371,Z1371⟩,⟨(R u106 Z2380 106),(R Z6696 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3320,(R Z7822 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4969 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1549 u96 96),(R Z5811 u38 38),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6900 u74 74),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3632⟩,⟨⟨(R u15 Z760 15),Z5180,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1886,(R Z6140 u74 74),Z1886,Z1886⟩,⟨(R Z2883 u24 24),(R (R Z7145 u74 74) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,(R (R Z6152 u74 74) u108 108),Z1897,Z1897⟩,⟨(R u49 Z2914 49),(R (R Z7152 u74 74) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z178,(R (R (R Z4280 u22 22) u38 38) u86 86),Z178,Z178⟩,⟨Z1181,(R (R (R Z5354 u22 22) u38 38) u86 86),Z1181,Z1181⟩,⟨(R u106 Z2179 106),Z6536,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3164 127),(R Z7617 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4789 u22 22) u36 36) u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1388,(R Z5550 u36 36),Z1388,Z1388⟩,⟨(R u106 Z2385 106),(R Z6713 u74 74),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3327,(R (R Z7832 u104 104) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z630 15),Z4975,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5857,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2606 49),(R Z6927 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4052,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1957,(R Z6286 u118 118),Z1957,Z1957⟩,⟨Z2972,Z7331,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z226 65),Z4420,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u17 17),(R (R (R Z5378 u22 22) u36 36) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2235,(R Z6562 u118 118),Z2235,Z2235⟩,⟨Z3219,(R Z7662 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4859 u36 36) u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1416 u60 60),(R Z5664 u36 36),(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6774 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3405⟩,⟨⟨Z690,Z5047,Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6000,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2685 116),(R (R Z7017 u104 104) u108 108),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4152 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R Z5299 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2016,(R Z6423 u104 104),Z2016,Z2016⟩,⟨(R u106 Z3010 106),(R Z7375 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z282,(R Z4598 u38 38),Z282,Z282⟩,⟨Z1291,(R (R Z5407 u22 22) u86 86),Z1291,Z1291⟩,⟨Z2319,(R Z6610 u108 108),Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R Z7717 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4905 u22 22) u86 86),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1482,(R Z5747 u96 96),Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z6829,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3493⟩,⟨⟨Z721,(R (R (R Z5079 u22 22) u38 38) u86 86),Z721,Z721⟩,⟨Z1757,Z6064,Z1757,Z1757⟩,⟨Z2764,(R Z7096 u74 74),Z2764,Z2764⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4238 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5330 u22 22) u36 36) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2096,(R Z6474 u108 108),Z2096,Z2096⟩,⟨(R u124 Z3110 124),(R (R Z7472 u104 104) u118 118),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4726,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1327,(R Z5522 u36 36),Z1327,Z1327⟩,⟨Z2351,(R Z6656 u108 108),Z2351,Z2351⟩,⟨(R u63 Z3273 63),(R Z7781 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z580,(R (R (R Z4942 u22 22) u36 36) u86 86),Z580,Z580⟩,⟨Z1510,(R Z5783 u36 36),Z1510,Z1510⟩,⟨(R u113 Z2535 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3593⟩,⟨⟨(R u79 Z748 79),(R (R Z5138 u36 36) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1813,(R Z6120 u74 74),Z1813,Z1813⟩,⟨(R u127 Z2841 127),(R Z7124 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1905,(R Z6166 u74 74),Z1905,Z1905⟩,⟨(R u49 Z2932 49),(R (R Z7157 u74 74) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4294 u22 22) u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6541 u104 104),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3177,(R Z7632 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z390,(R (R Z4795 u22 22) u86 86),Z390,Z390⟩,⟨Z1393,(R Z5555 u38 38),Z1393,Z1393⟩,⟨Z2389,(R Z6726 u108 108),Z2389,Z2389⟩,Z3357⟩,⟨⟨(R u79 Z647 79),(R Z4981 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5938,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6977 u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4086 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z923,(R (R Z5272 u36 36) u84 84),Z923,Z923⟩,⟨(R Z1972 u104 104),Z6310,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2991 u42 42) u60 60),Z7339,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z238 65),Z4492,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1265,(R (R (R Z5384 u22 22) u38 38) u86 86),Z1265,Z1265⟩,⟨(R Z2240 u108 108),Z6567,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3226,(R Z7673 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R Z455 u74 74),(R Z4864 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u124 Z1430 124),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2454,(R Z6788 u108 108),Z2454,Z2454⟩,Z3420⟩,⟨⟨Z696,(R (R Z5063 u36 36) u84 84),Z696,Z696⟩,⟨Z1712,Z6008,Z1712,Z1712⟩,⟨Z2700,(R Z7030 u108 108),Z2700,Z2700⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4186,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,(R Z5307 u84 84),Z978,Z978⟩,⟨(R Z2027 u104 104),Z6436,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7382 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z291,Z4628,Z291,Z291⟩,⟨Z1298,(R (R Z5412 u22 22) u86 86),Z1298,Z1298⟩,⟨Z2328,Z6628,Z2328,Z2328⟩,⟨(R u127 Z3256 127),(R Z7743 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4917,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1492,(R (R Z5757 u36 36) u38 38),Z1492,Z1492⟩,⟨(R u49 Z2518 49),(R Z6834 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3510⟩,⟨⟨(R u15 Z728 15),(R (R Z5084 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1784,(R Z6076 u104 104),Z1784,Z1784⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7105 u74 74) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3745⟩⟩,⟨⟨⟨Z152,(R (R Z4258 u22 22) u86 86),Z152,Z152⟩,⟨Z1075,(R (R Z5335 u22 22) u86 86),Z1075,Z1075⟩,⟨(R Z2107 u42 42),Z6491,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3124,Z7568,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4752 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R Z5533 u38 38) u96 96),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6674 u108 108),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3293 127),(R Z7802 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z588,(R (R Z4947 u22 22) u86 86),Z588,Z588⟩,⟨Z1519,(R Z5791 u38 38),Z1519,Z1519⟩,⟨(R u113 Z2540 113),(R Z6883 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3614⟩,⟨⟨(R u79 Z752 79),(R Z5151 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 Z1847 116),(R Z6126 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u127 Z2850 127),(R (R Z7132 u74 74) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1912,Z6244,Z1912,Z1912⟩,⟨(R u113 Z2947 113),(R (R Z7172 u74 74) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4302 u22 22) u86 86),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1235,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1235,Z1235⟩,⟨Z2191,Z6547,Z2191,Z2191⟩,⟨Z3195,(R Z7636 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z401 u104 104),Z4818,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1397,Z5562,Z1397,Z1397⟩,⟨(R u106 Z2393 106),(R Z6737 u74 74),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3375⟩,⟨⟨(R u79 Z658 79),(R Z5008 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,Z5980,Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z6990 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R (R Z5277 u38 38) u84 84),Z936,Z936⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6330 u108 108),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2998,Z7349,Z2998,Z2998⟩⟩,⟨⟨Z258,(R Z4550 u96 96),Z258,Z258⟩,⟨Z1274,(R (R (R Z5389 u22 22) u38 38) u86 86),Z1274,Z1274⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6576 u104 104),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3234 63),(R Z7687 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4870 u38 38),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1452,(R (R Z5714 u36 36) u96 96),Z1452,Z1452⟩,⟨Z2478,(R Z6811 u104 104),Z2478,Z2478⟩,Z3456⟩,⟨⟨Z707,(R Z5069 u84 84),Z707,Z707⟩,⟨(R (R Z1736 u36 36) u42 42),Z6027,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2717 49),(R Z7058 u74 74),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4202 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5315 u22 22) u86 86),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2039,Z6450,Z2039,Z2039⟩,⟨(R u127 Z3057 127),Z7423,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4678,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1304,Z5431,Z1304,Z1304⟩,⟨Z2340,(R (R Z6636 u104 104) u108 108),Z2340,Z2340⟩,⟨(R u127 Z3260 127),(R (R Z7752 u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4927 u36 36) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,(R Z5764 u36 36),Z1497,Z1497⟩,⟨(R u113 Z2527 113),(R Z6841 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3536⟩,⟨⟨(R u15 Z735 15),Z5103,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1789 u36 36),(R Z6084 u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),(R (R Z7113 u74 74) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3756⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4263 u22 22) u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z5340 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),(R Z6506 u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3136 63),(R Z7581 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z349,(R (R (R Z4768 u22 22) u84 84) u86 86),Z349,Z349⟩,⟨Z1366,(R Z5539 u96 96),Z1366,Z1366⟩,⟨Z2376,(R Z6686 u108 108),Z2376,Z2376⟩,⟨Z3317,Z7814,Z3317,Z3317⟩⟩,⟨⟨(R Z612 u74 74),(R Z4956 u36 36),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1545,(R Z5803 u38 38),Z1545,Z1545⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6893 u74 74),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3618⟩,⟨⟨(R u79 Z757 79),(R Z5156 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6131 u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2862,(R (R Z7140 u74 74) u108 108),Z2862,Z2862⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z879 18),(R (R Z5236 u84 84) u96 96),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1920,Z6270,Z1920,Z1920⟩,⟨(R u113 Z2956 113),(R Z7302 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4400,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1247,(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),Z1247,Z1247⟩,⟨Z2211,(R Z6552 u108 108),Z2211,Z2211⟩,⟨Z3201,(R Z7645 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4849 u36 36) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1405,(R (R Z5598 u36 36) u96 96),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6747 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3393⟩,⟨⟨Z671,(R Z5017 u36 36),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5990,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z7007 u118 118),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4128 u22 22) u86 86),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z961,(R (R Z5284 u38 38) u84 84),Z961,Z961⟩,⟨Z1983,Z6404,Z1983,Z1983⟩,⟨(R u124 Z3004 124),Z7361,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4570 u36 36),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1286,(R (R Z5396 u22 22) u86 86),Z1286,Z1286⟩,⟨Z2300,Z6599,Z2300,Z2300⟩,⟨(R u127 Z3248 127),Z7697,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z512,Z4889,Z512,Z512⟩,⟨Z1478,(R (R Z5721 u38 38) u96 96),Z1478,Z1478⟩,⟨(R Z2503 u108 108),(R Z6824 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3467⟩,⟨⟨Z717,(R (R Z5075 u22 22) u86 86),Z717,Z717⟩,⟨(R u106 Z1752 106),Z6056,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2743 113),(R Z7069 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4218 u38 38) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,(R (R Z5323 u22 22) u86 86),Z1063,Z1063⟩,⟨(R (R Z2052 u36 36) u38 38),Z6460,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z7446 u104 104),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4694,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1308 18),Z5442,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2344,(R (R Z6648 u104 104) u118 118),Z2344,Z2344⟩,⟨(R u63 Z3266 63),(R Z7768 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z565,(R (R Z4938 u22 22) u86 86),Z565,Z565⟩,⟨Z1503,(R Z5775 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2531 113),Z6862,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3575⟩,⟨⟨(R u79 Z744 79),(R Z5118 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1799,(R Z6106 u74 74),Z1799,Z1799⟩,⟨(R u63 Z2826 63),(R Z7120 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 Z1159 88),(R (R Z5348 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z6526 u118 118),Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z7596,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z368,(R Z4781 u84 84),Z368,Z368⟩,⟨Z1375,(R Z5545 u36 36),Z1375,Z1375⟩,⟨(R u106 Z2381 106),Z6700,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3321,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z616 u108 108),(R Z4970 u38 38),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5824,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6919,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3633⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1892 u38 38),(R (R Z6143 u74 74) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7146 u74 74),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1899,(R Z6156 u74 74),Z1899,Z1899⟩,⟨(R u49 Z2920 49),(R (R (R Z7153 u74 74) u104 104) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z180,(R (R Z4282 u22 22) u86 86),Z180,Z180⟩,⟨(R u88 Z1218 88),(R (R Z5359 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6538,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3165 127),Z7622,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z380,(R (R (R Z4790 u22 22) u38 38) u86 86),Z380,Z380⟩,⟨Z1389,(R Z5551 u38 38),Z1389,Z1389⟩,⟨(R u106 Z2386 106),Z6718,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3351,(R Z7845 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z634 15),Z4976,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5914,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),Z6931,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4054 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R (R Z5268 u36 36) u38 38) u84 84),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1959,Z6290,Z1959,Z1959⟩,⟨(R (R Z2988 u42 42) u60 60),Z7332,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4448,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1261 u17 17),(R (R (R Z5379 u22 22) u36 36) u86 86),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2236 u108 108),(R Z6563 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3222,(R (R Z7668 u104 104) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z449 65),(R Z4860 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1418 u60 60),(R Z5667 u36 36),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6777 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3412⟩,⟨⟨Z691,Z5050,Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6003 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 (R u116 Z2687 116) 124),(R Z7018 u104 104),(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4168,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R Z5302 u84 84),Z969,Z969⟩,⟨Z2019,Z6428,Z2019,Z2019⟩,⟨Z3018,(R Z7377 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z284,(R Z4600 u38 38),Z284,Z284⟩,⟨(R u18 Z1293 18),(R (R Z5408 u22 22) u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2321,(R Z6612 u108 108),Z2321,Z2321⟩,⟨(R u127 Z3253 127),(R Z7726 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4910 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1483,(R (R Z5753 u36 36) u38 38),Z1483,Z1483⟩,⟨(R u49 Z2511 49),Z6831,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3495⟩,⟨⟨(R Z722 u74 74),(R (R Z5080 u22 22) u86 86),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1761,Z6068,Z1761,Z1761⟩,⟨(R Z2775 u22 22),(R Z7098 u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4242 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5331 u22 22) u38 38) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2099,(R Z6476 u108 108),Z2099,Z2099⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z7473 u104 104),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4734 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1337 u74 74),(R Z5523 u38 38),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2352,Z6660,Z2352,Z2352⟩,⟨(R u63 Z3274 63),(R Z7785 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z581,(R (R (R Z4943 u22 22) u38 38) u86 86),Z581,Z581⟩,⟨Z1512,(R Z5785 u36 36),Z1512,Z1512⟩,⟨(R u113 Z2536 113),(R Z6868 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3595⟩,⟨⟨(R u79 Z749 79),(R Z5144 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1814,(R Z6122 u74 74),Z1814,Z1814⟩,⟨(R u127 Z2846 127),(R (R Z7126 u74 74) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3868,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z788 79),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1906,(R Z6167 u74 74),Z1906,Z1906⟩,⟨(R u113 Z2940 113),(R (R Z7158 u74 74) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4296 u22 22) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6543 u104 104),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3182,Z7633,Z3182,Z3182⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4796 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1394,(R Z5556 u38 38),Z1394,Z1394⟩,⟨Z2390,Z6727,Z2390,Z2390⟩,Z3359⟩,⟨⟨(R u79 Z648 79),(R (R Z5002 u36 36) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5958 u74 74),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6981,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4088 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z925,(R (R Z5273 u36 36) u84 84),Z925,Z925⟩,⟨(R (R Z1973 u104 104) u118 118),Z6311,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u124 Z2992 124),(R Z7341 u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4510,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1267,(R (R (R Z5385 u22 22) u38 38) u86 86),Z1267,Z1267⟩,⟨Z2241,Z6568,Z2241,Z2241⟩,⟨(R Z3227 u118 118),(R Z7678 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z462,(R Z4865 u36 36),Z462,Z462⟩,⟨(R u124 Z1436 124),(R (R Z5709 u36 36) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2465,Z6792,Z2465,Z2465⟩,Z3434⟩,⟨⟨Z697,(R (R Z5064 u38 38) u84 84),Z697,Z697⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6012 u108 108),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R Z7053 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z984 18),(R Z5309 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2028 u104 104),(R Z6444 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7391 u108 108),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4634,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1299 18),(R (R Z5414 u22 22) u86 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2329,(R Z6631 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3257 127),(R Z7748 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4920,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1494,(R (R Z5758 u36 36) u38 38),Z1494,Z1494⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6835,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3514⟩,⟨⟨(R u15 Z731 15),(R (R Z5085 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1786 u36 36),Z6078,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7106 u74 74),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3746⟩⟩,⟨⟨⟨Z155,(R (R Z4259 u22 22) u86 86),Z155,Z155⟩,⟨Z1129,(R (R Z5336 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u106 Z2110 106),Z6492,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3125 63),(R Z7571 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4757 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R Z5534 u96 96),Z1341,Z1341⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6676 u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7806 u118 118),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z590,(R (R Z4948 u22 22) u86 86),Z590,Z590⟩,⟨Z1532,(R Z5792 u38 38),Z1532,Z1532⟩,⟨Z2541,(R Z6888 u74 74),Z2541,Z2541⟩,Z3615⟩,⟨⟨(R u79 Z753 79),(R Z5152 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1848,(R Z6127 u74 74),Z1848,Z1848⟩,⟨(R u127 Z2852 127),(R Z7136 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5224 u84 84) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,Z6246,Z1917,Z1917⟩,⟨(R u113 Z2952 113),Z7294,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,(R (R Z4310 u22 22) u86 86),Z194,Z194⟩,⟨Z1236,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1236,Z1236⟩,⟨Z2197,Z6548,Z2197,Z2197⟩,⟨Z3196,(R Z7638 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z406,Z4822,Z406,Z406⟩,⟨Z1399,Z5563,Z1399,Z1399⟩,⟨Z2394,(R Z6738 u74 74),Z2394,Z2394⟩,Z3376⟩,⟨⟨(R u79 Z659 79),(R (R Z5012 u36 36) u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z5982,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6994 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4106,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z937,(R (R Z5279 u38 38) u84 84),Z937,Z937⟩,⟨Z1977,Z6336,Z1977,Z1977⟩,⟨(R u106 Z3001 106),(R Z7351 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4556 u36 36) u38 38),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1282,(R (R Z5391 u22 22) u86 86),Z1282,Z1282⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z6584 u108 108),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨(R u63 Z3235 63),(R Z7690 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4872 u38 38),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1465,(R (R Z5716 u36 36) u96 96),Z1465,Z1465⟩,⟨Z2479,Z6817,Z2479,Z2479⟩,Z3458⟩,⟨⟨Z711,(R Z5072 u84 84),Z711,Z711⟩,⟨(R (R Z1737 u38 38) u42 42),Z6028,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R (R Z7061 u74 74) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4210 u84 84) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z5316 u22 22) u86 86) u96 96),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2040,Z6452,Z2040,Z2040⟩,⟨(R u127 Z3061 127),(R Z7429 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4680,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u18 Z1305 18),(R Z5432 u96 96),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2341,(R Z6639 u104 104),Z2341,Z2341⟩,⟨(R u127 Z3261 127),(R Z7753 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4928 u38 38) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R Z5765 u36 36),Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R Z6843 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3542⟩,⟨⟨(R u15 Z741 15),(R Z5104 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1796,Z6088,Z1796,Z1796⟩,⟨(R u63 Z2814 63),(R Z7117 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4266 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1154 u24 24),(R (R (R Z5341 u22 22) u86 86) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2116 106),(R Z6507 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3140 63),(R Z7583 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z353,(R (R Z4774 u36 36) u84 84),Z353,Z353⟩,⟨Z1369,(R Z5541 u96 96),Z1369,Z1369⟩,⟨Z2377,(R Z6687 u108 108),Z2377,Z2377⟩,⟨Z3318,(R Z7817 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4966,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5804 u38 38),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2549 49),(R (R Z6894 u74 74) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3619⟩,⟨⟨Z758,(R Z5160 u38 38),Z758,Z758⟩,⟨Z1871,(R Z6132 u74 74),Z1871,Z1871⟩,⟨Z2873,(R (R Z7143 u74 74) u118 118),Z2873,Z2873⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3986 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R Z5237 u36 36) u84 84),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1922,Z6272,Z1922,Z1922⟩,⟨(R u113 Z2958 113),Z7321,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4404,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1248,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1248,Z1248⟩,⟨Z2212,Z6554,Z2212,Z2212⟩,⟨Z3210,(R Z7647 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u1 Z426 1),(R Z4851 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1406,(R Z5611 u36 36),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6767,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3395⟩,⟨⟨Z684,(R Z5021 u38 38),Z684,Z684⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5991,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2679 116),Z7008,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4136,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z5288 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1984,Z6406,Z1984,Z1984⟩,⟨(R u124 (R u106 Z3005 106) 124),(R Z7363 u104 104),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4572 u36 36),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1287,(R (R Z5403 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2312,Z6600,Z2312,Z2312⟩,⟨(R u127 Z3249 127),(R (R Z7713 u104 104) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4890,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,(R (R Z5722 u38 38) u96 96),Z1479,Z1479⟩,⟨(R Z2504 u104 104),Z6825,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3488⟩,⟨⟨(R Z718 u74 74),(R (R Z5076 u22 22) u86 86),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u106 Z1753 106),Z6058,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2744 113),(R Z7071 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4222 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,(R (R Z5327 u22 22) u86 86),Z1064,Z1064⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6468 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u124 Z3101 124),Z7453,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4696,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1315,(R Z5467 u36 36),Z1315,Z1315⟩,⟨Z2345,(R Z6651 u104 104),Z2345,Z2345⟩,⟨(R u63 Z3267 63),(R Z7774 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z569,(R (R Z4939 u22 22) u86 86),Z569,Z569⟩,⟨Z1504,(R Z5776 u36 36),Z1504,Z1504⟩,⟨(R u113 Z2532 113),(R Z6863 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3585⟩,⟨⟨(R u79 Z745 79),(R Z5127 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z6108 u74 74),Z1808,Z1808⟩,⟨(R u127 Z2834 127),(R (R Z7121 u74 74) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3762⟩⟩,⟨⟨⟨Z172,(R (R (R Z4274 u22 22) u36 36) u86 86),Z172,Z172⟩,⟨(R u88 Z1161 88),(R (R Z5349 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2167 106),Z6530,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3154 127),Z7604,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4785 u22 22) u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1376,(R Z5546 u36 36),Z1376,Z1376⟩,⟨Z2382,(R Z6710 u118 118),Z2382,Z2382⟩,⟨Z3324,(R (R Z7826 u104 104) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4971,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5825,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6924,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3635⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1893 u38 38),(R (R Z6144 u74 74) u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R (R Z7147 u74 74) u108 108),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1900,(R (R Z6162 u74 74) u118 118),Z1900,Z1900⟩,⟨(R u49 Z2921 49),(R (R Z7154 u74 74) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z182,(R (R Z4284 u22 22) u86 86),Z182,Z182⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5360 u22 22) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z6539,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u127 Z3166 127),(R Z7626 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4791 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1390,(R Z5553 u38 38),Z1390,Z1390⟩,⟨(R u106 Z2387 106),Z6720,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3352,(R (R Z7848 u108 108) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z645 79),Z4978,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5915,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z6970,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4058 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5269 u36 36) u84 84),Z917,Z917⟩,⟨Z1968,Z6292,Z1968,Z1968⟩,⟨(R (R Z2989 u42 42) u60 60),Z7333,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4454,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1262,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1262,Z1262⟩,⟨(R Z2237 u108 108),(R Z6564 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3224 u118 118),(R (R Z7671 u104 104) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4862 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1423,(R Z5668 u36 36),Z1423,Z1423⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6782,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3417⟩,⟨⟨Z694,Z5053,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6004 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 (R u116 Z2690 116) 124),(R (R Z7020 u104 104) u118 118),(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4176,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u18 Z972 18),(R Z5303 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z2024 u104 104),(R Z6430 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3037 63),(R (R Z7378 u104 104) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z286,(R Z4604 u38 38),Z286,Z286⟩,⟨(R u18 Z1296 18),(R (R Z5409 u22 22) u86 86),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2326,Z6616,Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R Z7736 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4911 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1490,(R (R Z5755 u36 36) u38 38),Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R Z6832 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3496⟩,⟨⟨(R Z723 u74 74),(R (R Z5082 u22 22) u86 86),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1765,Z6072,Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7100 u74 74) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3742⟩⟩,⟨⟨⟨Z139,(R (R Z4254 u22 22) u86 86),Z139,Z139⟩,⟨(R Z1072 u86 86),(R (R Z5332 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2104 u42 42),Z6480,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z7482 u108 108),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4735 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1338 u74 74) u82 82),Z5531,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2358,(R Z6668 u118 118),Z2358,Z2358⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7796 u118 118),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z585,(R (R Z4944 u22 22) u86 86),Z585,Z585⟩,⟨Z1513,(R Z5787 u36 36),Z1513,Z1513⟩,⟨(R u113 Z2537 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3596⟩,⟨⟨(R u79 Z750 79),(R Z5147 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1815,(R Z6124 u74 74),Z1815,Z1815⟩,⟨(R u127 Z2847 127),(R Z7127 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z789 79),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1907,(R Z6168 u74 74),Z1907,Z1907⟩,⟨(R u113 Z2943 113),(R (R Z7163 u74 74) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4298 u22 22) u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R Z5365 u22 22) u86 86) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z6544 u104 104),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3188,Z7634,Z3188,Z3188⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4798 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1395,(R Z5558 u38 38),Z1395,Z1395⟩,⟨(R u106 Z2391 106),Z6730,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3372⟩,⟨⟨(R u79 Z656 79),(R (R Z5003 u38 38) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),(R Z5960 u74 74),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6985 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,(R (R Z5274 u36 36) u84 84),Z934,Z934⟩,⟨(R (R Z1974 u104 104) u118 118),Z6312,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R Z7346 u104 104),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨Z244,(R (R Z4514 u36 36) u96 96),Z244,Z244⟩,⟨Z1268,(R (R (R Z5386 u22 22) u38 38) u86 86),Z1268,Z1268⟩,⟨Z2249,Z6572,Z2249,Z2249⟩,⟨(R Z3228 u118 118),(R (R Z7680 u108 108) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z471,(R Z4867 u36 36),Z471,Z471⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5711 u36 36) u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2471,Z6806,Z2471,Z2471⟩,Z3437⟩,⟨⟨Z705,(R Z5067 u84 84),Z705,Z705⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6016,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z7055 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z5313 u22 22) u86 86),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2029,Z6446,Z2029,Z2029⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7397 u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z295,Z4636,Z295,Z295⟩,⟨(R u18 Z1302 18),(R (R Z5416 u22 22) u86 86),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2338,(R Z6632 u104 104),Z2338,Z2338⟩,⟨(R u127 Z3258 127),(R (R Z7749 u104 104) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,(R Z5762 u36 36),Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R Z6837 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3517⟩,⟨⟨(R u15 Z732 15),(R (R Z5087 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1787 u36 36),Z6080,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2806,(R Z7107 u74 74),Z2806,Z2806⟩,Z3747⟩⟩,⟨⟨⟨Z158,(R (R Z4260 u22 22) u86 86),Z158,Z158⟩,⟨Z1141,(R (R Z5337 u22 22) u86 86),Z1141,Z1141⟩,⟨(R u106 Z2112 106),Z6494,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3127 63),(R Z7573 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4758 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R Z5536 u96 96),Z1343,Z1343⟩,⟨(R Z2372 u38 38),(R (R Z6682 u108 108) u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7807,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z599,(R (R Z4949 u22 22) u86 86),Z599,Z599⟩,⟨Z1533,(R Z5793 u38 38),Z1533,Z1533⟩,⟨(R u49 Z2546 49),(R Z6890 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3616⟩,⟨⟨(R u79 Z754 79),(R Z5153 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u116 Z1854 116),(R Z6128 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2855,(R Z7137 u74 74),Z2855,Z2855⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5225 u36 36) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1918,Z6248,Z1918,Z1918⟩,⟨(R u113 Z2953 113),Z7296,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4384 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1241,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1241,Z1241⟩,⟨Z2198,(R Z6550 u108 108),Z2198,Z2198⟩,⟨Z3197,(R Z7641 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z414 1),Z4823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,Z5574,Z1400,Z1400⟩,⟨Z2398,(R (R Z6741 u74 74) u104 104),Z2398,Z2398⟩,Z3378⟩,⟨⟨(R u79 Z660 79),(R Z5013 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z5984,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z7001,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4112,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z940 u17 17),(R (R Z5281 u38 38) u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1978,Z6346,Z1978,Z1978⟩,⟨(R u124 Z3002 124),Z7352,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4558 u36 36),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1283,(R (R Z5393 u22 22) u86 86),Z1283,Z1283⟩,⟨(R (R Z2267 u36 36) u60 60),Z6588,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u63 Z3237 63),(R Z7692 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4873 u38 38),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1470,(R (R Z5717 u38 38) u96 96),Z1470,Z1470⟩,⟨(R (R Z2501 u104 104) u108 108),Z6818,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3460⟩,⟨⟨Z712,(R (R Z5073 u22 22) u86 86),Z712,Z712⟩,⟨(R u106 Z1749 106),(R Z6030 u74 74),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2738 113),(R (R Z7063 u74 74) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4214 u36 36) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z5317 u22 22) u36 36) u86 86),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2050,Z6454,Z2050,Z2050⟩,⟨(R u127 Z3062 127),(R Z7437 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4684,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u18 Z1306 18),(R Z5434 u38 38),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2342,(R Z6640 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3263 127),(R Z7754 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4931 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R Z5767 u36 36),Z1500,Z1500⟩,⟨(R u113 Z2529 113),Z6847,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3553⟩,⟨⟨(R u79 Z742 79),(R Z5105 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1797,Z6098,Z1797,Z1797⟩,⟨(R u63 Z2815 63),(R Z7118 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4267 u22 22) u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1156 88),(R (R (R Z5342 u22 22) u36 36) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2119 106),(R Z6514 u108 108),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3151 127),Z7587,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z357,(R Z4776 u84 84),Z357,Z357⟩,⟨Z1370,(R (R Z5542 u36 36) u38 38),Z1370,Z1370⟩,⟨(R u106 Z2379 106),(R Z6688 u108 108),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3319,(R (R Z7821 u104 104) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4968 u96 96),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5807 u38 38),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6895 u74 74),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3620⟩,⟨⟨(R u15 Z759 15),Z5166,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1885,(R Z6136 u74 74),Z1885,Z1885⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7144 u74 74),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4010 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z5248 u36 36) u84 84),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1923,(R Z6276 u108 108),Z1923,Z1923⟩,⟨Z2961,Z7322,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),Z4408,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1256 u17 17),(R (R (R Z5376 u22 22) u36 36) u86 86),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2229,Z6555,Z2229,Z2229⟩,⟨Z3213,Z7651,Z3213,Z3213⟩⟩,⟨⟨Z429,(R Z4855 u96 96),Z429,Z429⟩,⟨Z1408,(R Z5613 u36 36),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6768,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3397⟩,⟨⟨Z688,(R Z5025 u38 38),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5992,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 (R u116 Z2681 116) 124),Z7010,(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,Z3690⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4142,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z965 u84 84),(R Z5289 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2001,Z6410,Z2001,Z2001⟩,⟨(R u124 Z3006 124),Z7369,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z275,(R Z4574 u36 36),Z275,Z275⟩,⟨Z1288,(R (R Z5404 u22 22) u86 86),Z1288,Z1288⟩,⟨Z2316,(R Z6603 u104 104),Z2316,Z2316⟩,⟨(R u127 Z3250 127),(R Z7714 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4891,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1480,(R Z5728 u96 96),Z1480,Z1480⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6827 u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3489⟩,⟨⟨(R Z719 u74 74),(R (R (R Z5077 u22 22) u86 86) u96 96),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u106 Z1755 106),Z6062,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2745 113),(R (R Z7077 u74 74) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4230 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,(R (R Z5328 u22 22) u86 86),Z1065,Z1065⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7462,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4698,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1318,(R Z5469 u36 36),Z1318,Z1318⟩,⟨Z2347,(R Z6652 u104 104),Z2347,Z2347⟩,⟨(R u63 Z3268 63),Z7775,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z577,(R (R Z4940 u22 22) u86 86),Z577,Z577⟩,⟨Z1506,(R Z5779 u36 36),Z1506,Z1506⟩,⟨(R u113 Z2533 113),(R (R Z6864 u104 104) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3589⟩,⟨⟨(R u79 Z746 79),(R Z5128 u36 36),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,(R Z6110 u74 74),Z1809,Z1809⟩,⟨(R u127 Z2837 127),(R Z7122 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3763⟩⟩,⟨⟨⟨Z174,(R (R (R Z4276 u22 22) u36 36) u86 86),Z174,Z174⟩,⟨(R u88 Z1162 88),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2168 106),Z6532,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3162 127),Z7606,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4787 u22 22) u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1381,(R Z5547 u36 36),Z1381,Z1381⟩,⟨Z2383,(R Z6711 u118 118),Z2383,Z2383⟩,⟨Z3325,(R (R Z7828 u104 104) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z621 15),Z4973,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,Z5828,Z1553,Z1553⟩,⟨(R u113 Z2575 113),(R Z6925 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3637⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),(R Z6148 u74 74),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R (R Z7150 u74 74) u118 118),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27029 ok27029)
