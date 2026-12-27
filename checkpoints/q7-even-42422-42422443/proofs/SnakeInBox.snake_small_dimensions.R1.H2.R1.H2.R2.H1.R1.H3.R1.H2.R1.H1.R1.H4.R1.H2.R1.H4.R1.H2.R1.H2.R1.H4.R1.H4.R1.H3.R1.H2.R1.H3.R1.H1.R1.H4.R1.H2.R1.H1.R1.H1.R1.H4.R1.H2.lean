import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s24280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138549404860456) (lf 90117) (lf 90117)) (node (lf 16174817425) (lf 9298122895628379537484) (lf 16174817425) (lf 16174817425)) (node (lf 103367511432038939215151174) (lf 8560117989505461846028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255135803) (lf 945866979670638666) (lf 8255135803) (lf 8255135803))) (node (node (lf 5033271307) (lf 138551552344148) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 105015306240020) (lf 33539064487979) (lf 33539064487979)) (node (lf 17181671640) (lf 882808885621522452) (lf 17181671640) (lf 17181671640)) (lf 2105537)) (node (node (lf 1499287) (lf 136349911810076) (lf 1499287) (lf 1499287)) (node (lf 11953940565911115702338) (lf 1044946177043005514) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136905372803303) (lf 9002893904764476096550) (lf 136905372803303) (lf 136905372803303)) (lf 3440961)) (node (node (lf 1237135) (lf 9298023806540972556346) (lf 1237135) (lf 1237135)) (node (lf 121509793849485) (lf 6936804508817045258248) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 7969903268128231079992) (lf 2007157) (lf 2007157)) (lf 3482023))) (node (node (node (lf 1597579) (lf 1116992774085738550) (lf 1597579) (lf 1597579)) (node (lf 466995) (lf 9150566962934502342742) (lf 466995) (lf 466995)) (node (lf 189121973370964) (lf 909804097791148044) (lf 189121973370964) (lf 189121973370964)) (node (lf 68726792364093) (lf 1098999263142969436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 81000833945388945089052676) (lf 918813493921382416) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738222026781) (lf 134148203733012) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 108858899480596) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 3959660571) (lf 918836583665713192) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 120953527591004) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 9002839863767970807850) (lf 16846250187) (lf 16846250187)) (lf 3195211)) (node (node (lf 10847144907794660253702) (lf 131954281152576) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 130855776895118) (lf 7453367386077380771848) (lf 130855776895118) (lf 130855776895118)) (node (lf 2023543) (lf 7748515319844572790844) (lf 2023543) (lf 2023543)) (lf 3441021))) (node (node (node (lf 13221568645) (lf 981890282822516800) (lf 13221568645) (lf 13221568645)) (node (lf 93694038668630720082395158) (lf 860290892048072712) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733373595) (lf 945847186716147732) (lf 121510733373595) (lf 121510733373595)) (lf 1056891)) (node (node (lf 9731956875) (lf 136349106503696) (lf 9731956875) (lf 9731956875)) (node (lf 16980091037) (lf 1044940128856637490) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 1098999263142838292) (lf 7315693637) (lf 7315693637)) (lf 3522845)) (node (node (lf 15944730714125) (lf 16912449576) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410416455883) (lf 630578721870413832) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194347) (lf 7969876243231931924530) (lf 16175194347) (lf 16175194347)) (lf 3359063)) (node (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 9002956938666584981512) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 972880880853516348) (lf 2039929) (lf 2039929)) (lf 107212048072720))) (node (node (node (lf 13355835527) (lf 927853686511222860) (lf 13355835527) (lf 13355835527)) (node (lf 1515577) (lf 76972189450252) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 891810587452260372) (lf 51132995575837) (lf 51132995575837)) (lf 1153058960071049406)) (node (node (lf 1543675923) (lf 102265050841116) (lf 1543675923) (lf 1543675923)) (node (lf 12953559225) (lf 972885278027612228) (lf 12953559225) (lf 12953559225)) (node (lf 16577798375) (lf 7231952430489609371686) (lf 16577798375) (lf 16577798375)) (lf 3440943)) (node (node (lf 103364630364300) (lf 138550143057966) (lf 103364630364300) (lf 103364630364300)) (node (lf 42336231399437) (lf 6272640657369000624136) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952553) (lf 7748479288848530505784) (lf 17248952553) (lf 17248952553)) (lf 3162467)) (node (node (lf 11142328850567594819598) (lf 138552827412566) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158293) (lf 1044912086343385100) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641238745) (lf 945863681135755332) (lf 136905641238745) (lf 136905641238745)) (lf 1080971123422527516)))) (node (node (node (node (lf 9518817189505810874372) (lf 107214061338670) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7717969971) (lf 1117005965339295822) (lf 7717969971) (lf 7717969971)) (node (lf 119311441748119) (lf 7453367388276404027404) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598971) (lf 9003002010946742485066) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403029131) (lf 1080983770423492698) (lf 10403029131) (lf 10403029131)) (node (lf 103916399648923) (lf 101161445556244) (lf 103916399648923) (lf 103916399648923)) (node (lf 2097368) (lf 972880879511109652) (lf 2097368) (lf 2097368)) (lf 3219847)) (node (node (lf 12282159239) (lf 1134992876326518812) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 972892981051457618) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131957033582820) (lf 8560262118987189125158) (lf 131957033582820) (lf 131957033582820)) (lf 3178821)) (node (node (lf 2214830097) (lf 131953878499386) (lf 2214830097) (lf 2214830097)) (node (lf 112713499443340) (lf 8117396129536604045320) (lf 112713499443340) (lf 112713499443340)) (node (lf 8389599349) (lf 7969939296925250109496) (lf 8389599349) (lf 8389599349)) (lf 3539315))) (node (node (node (lf 1089541) (lf 13087752250) (lf 1089541) (lf 1089541)) (node (lf 7852154901) (lf 9298276023513268551766) (lf 7852154901) (lf 7852154901)) (node (lf 1777879) (lf 9002956940865608237068) (lf 1777879) (lf 1777879)) (lf 114852675792889672121417788)) (node (node (lf 9887797112474236461060) (lf 100065222246416) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 68723570860061) (lf 882796792805621798) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 111057922768916) (lf 1925315) (lf 1925315)) (lf 3326221)) (node (node (lf 6107389979) (lf 918839882200645672) (lf 6107389979) (lf 6107389979)) (node (lf 1035941177349128326) (lf 127550597431391) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930637) (lf 9003001993354556440618) (lf 68727060930637) (lf 68727060930637)) (lf 3211601)) (node (node (lf 1035923583015338118) (lf 9298077853035035983936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231057) (lf 8560172030501967134728) (lf 5302231057) (lf 5302231057)) (node (lf 7986896983) (lf 882808888305942588) (lf 7986896983) (lf 7986896983)) (lf 3383707))) (node (node (node (lf 1006706695) (lf 13691543628) (lf 1006706695) (lf 1006706695)) (node (lf 101717107957927) (lf 909832137216704520) (lf 101717107957927) (lf 101717107957927)) (node (lf 990912328639266970) (lf 91266713174036) (lf 990912328639266970) (lf 990912328639266970)) (lf 909407)) (node (node (lf 13892706443) (lf 1134986279256752144) (lf 13892706443) (lf 13892706443)) (node (lf 516151) (lf 909832140437930040) (lf 516151) (lf 516151)) (node (lf 827461) (lf 6567806593440074252326) (lf 827461) (lf 827461)) (lf 3195173)) (node (node (lf 51131384569877) (lf 131948912214056) (lf 51131384569877) (lf 51131384569877)) (node (lf 8634058124478226456770) (lf 801715503818244104) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943823) (lf 7969903264829696196658) (lf 16040943823) (lf 16040943823)) (lf 3211609)) (node (node (lf 12550791339) (lf 117661569302606) (lf 12550791339) (lf 12550791339)) (node (lf 981902380672499858) (lf 1044909887589253128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950943288) (lf 9003056046445689634876) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 878297595318222876))) (node (node (node (lf 7305658333200028598407) (lf 1080976073842098252) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953558569) (lf 891817738975625228) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853197) (lf 97863783038996) (lf 14832853197) (lf 14832853197)) (lf 8658034801)) (node (node (lf 14161207443) (lf 9297996768450533867548) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 107764958199876) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 828753598149492774) (lf 16040911015) (lf 16040911015)) (lf 3408183)) (node (node (lf 120958896808076) (lf 9150449851752004452406) (lf 120958896808076) (lf 120958896808076)) (node (lf 6241755205) (lf 8560036922513145774088) (lf 6241755205) (lf 6241755205)) (node (lf 7852679219) (lf 846777892263657528) (lf 7852679219) (lf 7852679219)) (lf 3178857)) (node (node (lf 11745419407) (lf 136355548954736) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610181) (lf 6789149493632830849036) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303956185273) (lf 972885278900027460) (lf 141303956185273) (lf 141303956185273)) (lf 102265520603176)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (node (lf 63225878437907) (lf 9150666037728258162766) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108004270019068102) (lf 8560172032700990390284) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846119099) (lf 1044950569519480914) (lf 16846119099) (lf 16846119099))) (node (node (lf 13624270987) (lf 1135043456478969976) (lf 13624270987) (lf 13624270987)) (node (lf 138001260109979) (lf 107758515421204) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 1098981670956531732) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 14564139159) (lf 95663149137960) (lf 14564139159) (lf 14564139159)) (node (lf 1026932878448541828) (lf 1098993765584617535) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 9003056034351061729318) (lf 1925227) (lf 1925227)) (lf 3293509)) (node (node (lf 1400995) (lf 1135009369000935482) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 7231970428395444469768) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 972878681830260792) (lf 139104933028083) (lf 139104933028083)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 981886984287633466) (lf 4630585349) (lf 4630585349)) (node (lf 466965) (lf 127556167467103) (lf 466965) (lf 466965)) (node (lf 51133398278219) (lf 990868891083964428) (lf 51133398278219) (lf 51133398278219)) (lf 141304224719037)) (node (node (lf 9731940485) (lf 105562780467216) (lf 9731940485) (lf 9731940485)) (node (lf 8389107741) (lf 882798991828877354) (lf 8389107741) (lf 8389107741)) (node (lf 1597603) (lf 1044950569250865172) (lf 1597603) (lf 1597603)) (lf 3195157)) (node (node (lf 14698127515) (lf 1135012667535654952) (lf 14698127515) (lf 14698127515)) (node (lf 50033081294923) (lf 134148204101727) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 7231952437086679138354) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3342673)) (node (node (lf 2751782921) (lf 1080969471202066496) (lf 2751782921) (lf 2751782921)) (node (lf 184723188580368) (lf 9002902895471056437256) (lf 184723188580368) (lf 184723188580368)) (node (lf 16712130775) (lf 7969903270327254335548) (lf 16712130775) (lf 16712130775)) (lf 3539327))) (node (node (node (lf 2617434119) (lf 1597524) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669479) (lf 990896930509520904) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 846770192460890132) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 1187857) (lf 864776894657396764) (lf 1187857) (lf 1187857)) (node (lf 1564855) (lf 1098979471933562936) (lf 1564855) (lf 1564855)) (node (lf 134155989721284) (lf 9002776811174164250662) (lf 134155989721284) (lf 134155989721284)) (lf 3162407)) (node (node (lf 85837127663781805736280084) (lf 100067235512366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8634058124478159274122) (lf 891787497707831304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 9002983983354093436978) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391835)) (node (node (lf 1548459) (lf 14362001492) (lf 1548459) (lf 1548459)) (node (lf 48933972369477) (lf 801717702841499660) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955257345633878072) (lf 7969903274725300846660) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 864780749122306076))) (node (node (node (lf 9740061023700435124228) (lf 963883583041880142) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8120705081) (lf 1044940126306500620) (lf 8120705081) (lf 8120705081)) (node (lf 16980353229) (lf 891813885987192852) (lf 16980353229) (lf 16980353229)) (lf 17249050865)) (node (node (lf 945853788618670227) (lf 9150449837458353291292) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 680003) (lf 909835982755938374) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 7453331373773036159014) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 221207) (lf 138550679928886) (lf 221207) (lf 221207)) (node (lf 6241755149) (lf 6936741458422261956616) (lf 6241755149) (lf 6241755149)) (node (lf 16846332147) (lf 7969876246530466807864) (lf 16846332147) (lf 16846332147)) (lf 3342697)) (node (node (lf 8781505959233624260750) (lf 9150512914241415659596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 6789203536828359393292) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445854497302812360888) (lf 9003002007648207601732) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 112161125400616)))) (node (node (node (node (lf 1335431) (lf 963877534855512118) (lf 1335431) (lf 1335431)) (node (lf 1089973376620322978) (lf 1080981565829988436) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108003719927611542) (lf 7748542315054057996300) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889558125) (lf 1044953868054364248) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7453250302387237781643) (lf 702640712344371216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227824150619963546) (lf 120952655151124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 990899676335603732) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 14497022102) (lf 100061195714600) (lf 14497022102) (lf 14497022102)) (node (lf 12027736550504854511682) (lf 1044953867785855064) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 9002812842170206535722) (lf 7315742763) (lf 7315742763)) (lf 3227975)) (node (node (lf 1368103) (lf 113262583201856) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 8560136001704948105224) (lf 131405532717255) (lf 131405532717255)) (node (lf 138555110105330) (lf 1044936275868319800) (lf 138555110105330) (lf 138555110105330)) (lf 3219847))) (node (node (node (lf 172037) (lf 13087801408) (lf 172037) (lf 172037)) (node (lf 958485) (lf 74773166194696) (lf 958485) (lf 958485)) (node (lf 121510733439179) (lf 801731996492808212) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609606975676)) (node (node (lf 13758472325) (lf 9664364560) (lf 13758472325) (lf 13758472325)) (node (lf 12685107357) (lf 1098971775352168490) (lf 12685107357) (lf 12685107357)) (node (lf 7852597349) (lf 1044953867785797652) (lf 7852597349) (lf 7852597349)) (lf 3391773)) (node (node (lf 14698111115) (lf 14362001448) (lf 14698111115) (lf 14698111115)) (node (lf 99739700883462732043010058) (lf 6936606350433440595976) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 9002839868166017318962) (lf 7584211047) (lf 7584211047)) (lf 3277139)) (node (node (lf 3825541129) (lf 113263388508236) (lf 3825541129) (lf 3825541129)) (node (lf 50033618231379) (lf 7969939270536971042824) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 7969939299124273365052) (lf 16577781975) (lf 16577781975)) (lf 864780748316999696))) (node (node (node (lf 10134560903) (lf 16107724912) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925158) (lf 74774039224328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 1098971775351734292) (lf 68725718605901) (lf 68725718605901)) (lf 2056383)) (node (node (lf 9731956877) (lf 1134992876326158364) (lf 9731956877) (lf 9731956877)) (node (lf 11806492703664705601592) (lf 891820491177246788) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 8560090982201348735014) (lf 7047274535) (lf 7047274535)) (lf 3195179)) (node (node (lf 103914386186381) (lf 112161863598126) (lf 103914386186381) (lf 103914386186381)) (node (lf 7315497035) (lf 990866690986377224) (lf 7315497035) (lf 7315497035)) (node (lf 7584194665) (lf 1098976173398786098) (lf 7584194665) (lf 7584194665)) (lf 3244381)) (node (node (lf 1433647) (lf 16912449620) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 891789696731086860) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775456441) (lf 9002920942854914785348) (lf 136905775456441) (lf 136905775456441)) (lf 927848736091652124))) (node (node (node (lf 9731907717) (lf 117660831105108) (lf 9731907717) (lf 9731907717)) (node (lf 16711622839) (lf 1098955282677751820) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 990893079265738772) (lf 778331) (lf 778331)) (lf 2105593)) (node (node (lf 1237015) (lf 10469670940) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 108858899685446) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 7453367402570055188518) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522875)) (node (node (lf 86441664369572614215221262) (lf 7527136375461634375738) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551661581) (lf 6936777487219280986120) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 9002893914660080746552) (lf 16577880243) (lf 16577880243)) (lf 3260781)) (node (node (lf 16174817455) (lf 1117004865827668044) (lf 16174817455) (lf 16174817455)) (node (lf 1761367) (lf 7231952416195958210572) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 7748542346939895201862) (lf 2056315) (lf 2056315)) (lf 117660831105064))))) (node (node (node (node (node (lf 90119) (lf 11678277678) (lf 90119) (lf 90119)) (node (lf 131954281660560) (lf 9298276018015710412876) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151126) (lf 828739304498331660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 9002956974950468698186) (lf 16980599027) (lf 16980599027))) (node (node (lf 2885804043) (lf 981902379597906006) (lf 2885804043) (lf 2885804043)) (node (lf 94905178124558541550665770) (lf 97862910623764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1802456) (lf 891816085010481172) (lf 1802456) (lf 1802456)) (lf 3162371)) (node (node (lf 1761431) (lf 138548935098396) (lf 1761431) (lf 1761431)) (node (lf 11953868503918561476612) (lf 111063493083210) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136905372803301) (lf 891803992932794406) (lf 136905372803301) (lf 136905372803301)) (lf 3506497)) (node (node (lf 1564823) (lf 112162668904506) (lf 1564823) (lf 1564823)) (node (lf 121509793800333) (lf 7231952413996934955016) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528306159701) (lf 8560199078488010473528) (lf 66528306159701) (lf 66528306159701)) (lf 3539313))) (node (node (node (lf 1335443) (lf 1135007172595253302) (lf 1335443) (lf 1335443)) (node (lf 499763) (lf 9298140915524447191126) (lf 499763) (lf 499763)) (node (lf 1549304248486510676) (lf 9002920912068589207564) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 114852675792889672658419804) (lf 1099005860212736104) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9887797105876965343236) (lf 79170474672144) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 68723839311931) (lf 134153237331988) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 1098987168514752532) (lf 1892547) (lf 1892547)) (lf 3195149)) (node (node (lf 6107144219) (lf 102260219002920) (lf 6107144219) (lf 6107144219)) (node (lf 127007486173319) (lf 1098999268176199772) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250155) (lf 8560136020396645777450) (lf 16846250155) (lf 16846250155)) (lf 3244363)) (node (node (lf 10847144912192706764806) (lf 136352327729216) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 130855776862350) (lf 7748515291257270468616) (lf 130855776862350) (lf 130855776862350)) (node (lf 8121147495) (lf 7969876248729490063420) (lf 8121147495) (lf 8121147495)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 1080969471201927232) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407855654) (lf 882810539452432392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 972868784883023892) (lf 138003407855819) (lf 138003407855819)) (lf 1056887)) (node (node (lf 9731956871) (lf 138548129792016) (lf 9731956871) (lf 9731956871)) (node (lf 1135012671898730652) (lf 882810542673657912) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 893029) (lf 127550597431316) (lf 893029) (lf 893029)) (lf 3359007)) (node (node (lf 33537051025421) (lf 1117004865827602472) (lf 33537051025421) (lf 33537051025421)) (node (lf 129206509478091) (lf 9002641686692668473352) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194343) (lf 9002893911361545863218) (lf 16175194343) (lf 16175194343)) (lf 3408215)) (node (node (lf 1342130966965370923) (lf 136353133035596) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 102158438020456222074355730) (lf 8117540244724680163336) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077785) (lf 9002983988851651575868) (lf 66528306077785) (lf 66528306077785)) (lf 981891930814890000))) (node (node (node (lf 11208417415) (lf 112163272949836) (lf 11208417415) (lf 11208417415)) (node (lf 4362543159) (lf 860285394758287372) (lf 4362543159) (lf 4362543159)) (node (lf 68725718556701) (lf 945853783786012692) (lf 68725718556701) (lf 68725718556701)) (lf 8658067577)) (node (node (lf 5570207763) (lf 837755298235498524) (lf 5570207763) (lf 5570207763)) (node (lf 17248559293) (lf 990899676537126980) (lf 17248559293) (lf 17248559293)) (node (lf 15638257863) (lf 7969822193439333613606) (lf 15638257863) (lf 15638257863)) (lf 3375413)) (node (node (lf 120956816408716) (lf 7527109351664846848054) (lf 120956816408716) (lf 120956816408716)) (node (lf 59929625469003) (lf 6789149491433807593480) (lf 59929625469003) (lf 59929625469003)) (node (lf 140753663541480) (lf 7969840217733447778360) (lf 140753663541480) (lf 140753663541480)) (lf 3195235)) (node (node (lf 11745452199) (lf 131956025983066) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076869) (lf 76973061865484) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905641238713) (lf 9002956971651933814852) (lf 136905641238713) (lf 136905641238713)) (lf 1134996726765027356)))) (node (node (node (node (lf 1106053) (lf 1080971124630487086) (lf 1106053) (lf 1106053)) (node (lf 3959840787) (lf 1135020364117213262) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415303) (lf 7748515293456293724172) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 1098989367538319434) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476770955) (lf 1135026963804553306) (lf 11476770955) (lf 11476770955)) (node (lf 138001394393267) (lf 105015977410580) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 990895278289027092) (lf 843877) (lf 843877)) (lf 3227907)) (node (node (lf 14429905047) (lf 9298239962830412316700) (lf 14429905047) (lf 14429905047)) (node (lf 125907840311429) (lf 972892974609006674) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 9002983976757023670310) (lf 136355080093924) (lf 136355080093924)) (lf 3195205)) (node (node (lf 4362346525) (lf 138550948364346) (lf 4362346525) (lf 4362346525)) (node (lf 120960038027404) (lf 8560117987306438590472) (lf 120960038027404) (lf 120960038027404)) (node (lf 8121131093) (lf 8560235107285029503032) (lf 8121131093) (lf 8121131093)) (lf 3277173))) (node (node (node (lf 872488965) (lf 918836589504331834) (lf 872488965) (lf 872488965)) (node (lf 499769) (lf 105012488036360) (lf 499769) (lf 499769)) (node (lf 16711885015) (lf 8560262104693537964044) (lf 16711885015) (lf 16711885015)) (lf 139105067245789)) (node (node (lf 9731940491) (lf 819734302656217104) (lf 9731940491) (lf 9731940491)) (node (lf 4362575901) (lf 1098983323579875366) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 1098989367538040852) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 10537361555) (lf 105558753935400) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575395639430) (lf 1099005865245966440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016824881924623630630988) (lf 9003056036550084984874) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3244369)) (node (node (lf 1035927981061849222) (lf 927847081992372288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583948817) (lf 882780301003620360) (lf 7583948817) (lf 7583948817)) (node (lf 7986667575) (lf 9002893916859104002108) (lf 7986667575) (lf 7986667575)) (lf 3408255))) (node (node (node (lf 1543577607) (lf 13691805772) (lf 1543577607) (lf 1543577607)) (node (lf 101717107957911) (lf 909801897895477256) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020867820241050) (lf 1098969576328445972) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 115457138689183988937637950)) (node (node (lf 13892706439) (lf 9150548910053085855760) (lf 13892706439) (lf 13892706439)) (node (lf 516143) (lf 1044940129259290680) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 6789167522324991524902) (lf 16443580645) (lf 16443580645)) (lf 3227941)) (node (node (lf 51131384569869) (lf 136347495596072) (lf 51131384569869) (lf 51131384569869)) (node (lf 8043708269824413548682) (lf 828737101985120264) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 9002920932959310135346) (lf 16040911055) (lf 16040911055)) (lf 3227993)) (node (node (lf 15772016811) (lf 131955220676686) (lf 15772016811) (lf 15772016811)) (node (lf 1089988771729391762) (lf 9003056017858387312648) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950812216) (lf 1098981670956924988) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819744752848519196))) (node (node (node (lf 1122313) (lf 1135019267223158860) (lf 1122313) (lf 1122313)) (node (lf 66524816023607) (lf 909832137485139980) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 1098976173398310932) (lf 16980353243) (lf 16980353243)) (lf 8658034753)) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 565315) (lf 107759388057668) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 9002839861568947552294) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 270363) (lf 112162400469046) (lf 270363) (lf 270363)) (node (lf 7315497029) (lf 747672312182259720) (lf 7315497029) (lf 7315497029)) (node (lf 7718199347) (lf 9002857885863061717048) (lf 7718199347) (lf 7718199347)) (lf 3211625)) (node (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 6936723446222775697420) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956054201) (lf 9002983993249698086980) (lf 141303956054201) (lf 141303956054201)) (lf 105564055535656)))) (node (node (node (node (lf 1597573) (lf 918841538581725238) (lf 1597573) (lf 1597573)) (node (lf 102816619585683) (lf 9298239990318203011150) (lf 102816619585683) (lf 102816619585683)) (node (lf 972895731106496662) (lf 882782500026875916) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9298289549712696230074) (lf 9003056058540317540434) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11476885643) (lf 1135043458626453624) (lf 11476885643) (lf 11476885643)) (node (lf 7010609527555859234970) (lf 115461539381268) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13060808272824844976194) (lf 909834881834975252) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3318163)) (node (node (lf 14564139145) (lf 864791188308672552) (lf 14564139145) (lf 14564139145)) (node (lf 125357547602052) (lf 1098993770618060882) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449976939) (lf 1098969576329019430) (lf 7449976939) (lf 7449976939)) (lf 3342661)) (node (node (lf 1466531) (lf 9298239979323086733370) (lf 1466531) (lf 1466531)) (node (lf 5302214727) (lf 7305757404690416893960) (lf 5302214727) (lf 5302214727)) (node (lf 139104933028069) (lf 9002983986652628320312) (lf 139104933028069) (lf 139104933028069)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 1135009371618508858) (lf 1409392645) (lf 1409392645)) (node (lf 958521) (lf 134153237332063) (lf 958521) (lf 958521)) (node (lf 104575551798932480008470554) (lf 9003056020057410568204) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 141304224522429)) (node (node (lf 10537279629) (lf 864770298930003984) (lf 10537279629) (lf 10537279629)) (node (lf 12953559227) (lf 1044940128319766570) (lf 12953559227) (lf 12953559227)) (node (lf 8929278100447367282850) (lf 115455969345556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293461)) (node (node (lf 12550627475) (lf 13690830888) (lf 12550627475) (lf 12550627475)) (node (lf 58829174317131) (lf 630578715964833800) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429788191944845590604) (lf 7969822200036403380274) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3162451)) (node (node (lf 7046766631) (lf 1135012667535818816) (lf 7046766631) (lf 7046766631)) (node (lf 1513271052682756112) (lf 7969903241739952013320) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16712130743) (lf 8117477222917199183932) (lf 16712130743) (lf 16712130743)) (lf 89619861667856))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (node (lf 100617327796375) (lf 990866691188293640) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294605) (lf 972870983906312212) (lf 51133398294605) (lf 51133398294605)) (lf 2105535)) (node (node (lf 1140973581) (lf 10469310492) (lf 1140973581) (lf 1140973581)) (node (lf 1564847) (lf 990895278490615868) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 6789203551122010554406) (lf 1892455) (lf 1892455)) (lf 3211559)) (node (node (lf 85837127663781805736280076) (lf 102266258800686) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1679437) (lf 909801896485748744) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 9003001997752602951730) (lf 1974385) (lf 1974385)) (lf 3440987)) (node (node (lf 1400973) (lf 14630469716) (lf 1400973) (lf 1400973)) (node (lf 64327403610195) (lf 828739301008375820) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554793) (lf 8117477227315245695044) (lf 136905775554793) (lf 136905775554793)) (lf 10940022812))) (node (node (node (lf 1188972292462395396) (lf 981897981551394894) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8120639529) (lf 105012756578316) (lf 8120639529) (lf 8120639529)) (node (lf 14832738461) (lf 909828284765110292) (lf 14832738461) (lf 14832738461)) (lf 2105597)) (node (node (lf 5704491029) (lf 9298023790048298139676) (lf 5704491029) (lf 5704491029)) (node (lf 1614019) (lf 990900776048754758) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 8560136018197622521894) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)) (node (node (lf 221199) (lf 918834385179476022) (lf 221199) (lf 221199)) (node (lf 7315496973) (lf 8560054936911655288840) (lf 7315496973) (lf 7315496973)) (node (lf 16443662547) (lf 8117450199120411656248) (lf 16443662547) (lf 16443662547)) (lf 3178861)) (node (node (lf 1581231) (lf 9298086866831360507980) (lf 1581231) (lf 1581231)) (node (lf 64327672045589) (lf 8560090967907697573900) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445854497302812229816) (lf 1044942872938086468) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 10939433000)))) (node (node (node (node (lf 1597575) (lf 981884785264377910) (lf 1597575) (lf 1597575)) (node (lf 1089971177395601554) (lf 1117010363385823316) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777753) (lf 7969903243938975268876) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 9003056061838852423768) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1155085) (lf 8855139796094808195088) (lf 1155085) (lf 1155085)) (node (lf 9224227823600260169882) (lf 127550328922132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 1044942872669356052) (lf 1876163) (lf 1876163)) (lf 3227913)) (node (node (lf 118759605059720) (lf 1116992771199516712) (lf 118759605059720) (lf 118759605059720)) (node (lf 12027664488512300269574) (lf 118754504335448) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 6936804527508742930474) (lf 7181262891) (lf 7181262891)) (lf 3260743)) (node (node (lf 30239724216359) (lf 12885590080) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813078204559) (lf 846751503984590856) (lf 113813078204559) (lf 113813078204559)) (node (lf 136355885498596) (lf 9003056044246666379320) (lf 136355885498596) (lf 136355885498596)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 918839888039215168) (lf 4630683653) (lf 4630683653)) (node (lf 11363716799950966112276) (lf 860280996443275272) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 138003542139091) (lf 828753594659684372) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606779068)) (node (node (lf 13758603405) (lf 117657408552976) (lf 13758603405) (lf 13758603405)) (node (lf 16980091067) (lf 860290894866645042) (lf 16980091067) (lf 16980091067)) (node (lf 7047258181) (lf 118754504278036) (lf 7047258181) (lf 7047258181)) (lf 3440925)) (node (node (lf 14698373275) (lf 14630469672) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 7231754255613330292744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 7231970451485188653106) (lf 7584211023) (lf 7584211023)) (lf 3375445)) (node (node (lf 7046897705) (lf 13690896460) (lf 7046897705) (lf 7046897705)) (node (lf 50033618214931) (lf 8117513223126915891208) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 9002956967253887303740) (lf 16577781943) (lf 16577781943)) (lf 878307490117713936))) (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925142) (lf 1098983321566609416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398229021) (lf 828760191729549332) (lf 51133398229021) (lf 51133398229021)) (lf 2023663)) (node (node (lf 9731956873) (lf 95667980976156) (lf 9731956873) (lf 9731956873)) (node (lf 96718788228421268288241696) (lf 891820484734795844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798663) (lf 801732000385220646) (lf 7986798663) (lf 7986798663)) (lf 3309867)) (node (node (lf 121506572230797) (lf 11677630510) (lf 121506572230797) (lf 121506572230797)) (node (lf 5167996941) (lf 1044909887320129544) (lf 5167996941) (lf 5167996941)) (node (lf 8657969261) (lf 7231970454783723536440) (lf 8657969261) (lf 8657969261)) (lf 3277149)) (node (node (lf 11142112669538808283150) (lf 119861129461846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132995624981) (lf 909804095509004300) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775325369) (lf 7969939303522319876164) (lf 136905775325369) (lf 136905775325369)) (lf 89620667334684))) (node (node (node (lf 79174032212100) (lf 119859854393428) (lf 79174032212100) (lf 79174032212100)) (node (lf 16711688377) (lf 105014500835348) (lf 16711688377) (lf 16711688377)) (node (lf 778327) (lf 1044936275599491092) (lf 778327) (lf 778327)) (lf 17249018049)) (node (node (lf 5838921751) (lf 117658213859356) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 1098987168514957382) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 7748515307749944885286) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3350935)) (node (node (lf 1269911) (lf 864793388674187322) (lf 1269911) (lf 1269911)) (node (lf 59929625468941) (lf 7231925392399170682888) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315731) (lf 7969885253729721565240) (lf 16846315731) (lf 16846315731)) (lf 3309933)) (node (node (lf 1581201) (lf 1135019264605585484) (lf 1581201) (lf 1581201)) (node (lf 48934106587207) (lf 7453313345080875483148) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615731) (lf 945864780647383110) (lf 8389615731) (lf 8389615731)) (lf 119857706909736))))) (node (node (node (node (node (lf 155655) (lf 918841538044854318) (lf 155655) (lf 155655)) (node (lf 1466419) (lf 963883575726997582) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 9002839847275296391180) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 8117540281008563880010) (lf 16980599019) (lf 16980599019))) (node (node (lf 5033517067) (lf 1080981571400237142) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550665754) (lf 101159298072596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181671640) (lf 909830483788398612) (lf 17181671640) (lf 17181671640)) (lf 3187075)) (node (node (lf 12282159251) (lf 927827290783072284) (lf 12282159251) (lf 12282159251)) (node (lf 11953940561512599404548) (lf 111057922941002) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465828) (lf 909818391442309158) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522881)) (node (node (lf 1564815) (lf 113262180548666) (lf 1564815) (lf 1564815)) (node (lf 120960038027460) (lf 7453313342881852227592) (lf 120960038027460) (lf 120960038027460)) (node (lf 8389566579) (lf 909828287046959160) (lf 8389566579) (lf 8389566579)) (lf 3391859))) (node (node (node (lf 1597587) (lf 864793393975787578) (lf 1597587) (lf 1597587)) (node (lf 417813) (lf 9150666042126304673878) (lf 417813) (lf 417813)) (node (lf 189124053770326) (lf 8560235083095773691916) (lf 189124053770326) (lf 189124053770326)) (lf 114852675792889672658419772)) (node (node (lf 9887797112474236461066) (lf 1080943082922639376) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 4094124061) (lf 134148203995156) (lf 4094124061) (lf 4094124061)) (node (lf 1892515) (lf 945866977925742612) (lf 1892515) (lf 1892515)) (lf 3244301)) (node (node (lf 3959644179) (lf 1135009369000722472) (lf 3959644179) (lf 3959644179)) (node (lf 1035945575865442498) (lf 1098999263142862940) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 8560262121186212380714) (lf 15772246187) (lf 15772246187)) (lf 3293515)) (node (node (lf 819750800901554310) (lf 138551351017536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071970524325265550) (lf 7969876220142187741192) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147479) (lf 8117450201319434911804) (lf 8121147479) (lf 8121147479)) (lf 3539325))) (node (node (node (lf 107761535877253) (lf 1080971125838446656) (lf 107761535877253) (lf 107761535877253)) (node (lf 93696104730989123407855638) (lf 882780300131205128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 990883183660941332) (lf 138003407855771) (lf 138003407855771)) (lf 1007735)) (node (node (lf 11745239183) (lf 963849490866536464) (lf 11745239183) (lf 11745239183)) (node (lf 532543) (lf 882806688410271800) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 1099005860212703252) (lf 7852564549) (lf 7852564549)) (lf 3490079)) (node (node (lf 33537050976269) (lf 1135020364117164072) (lf 33537050976269) (lf 33537050976269)) (node (lf 129207314800843) (lf 747672307484491784) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 7969885250431186681906) (lf 16175194319) (lf 16175194319)) (lf 3424599)) (node (node (lf 1342130966160039946) (lf 138552156323916) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 133605361377491) (lf 9002983960264349253640) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 9003002003250161090620) (lf 66528306077753) (lf 66528306077753)) (lf 1135014318145765392))) (node (node (node (lf 13355901063) (lf 963882483530252364) (lf 13355901063) (lf 13355901063)) (node (lf 3825655849) (lf 860288693293219852) (lf 3825655849) (lf 3825655849)) (node (lf 68725718491165) (lf 972875381952888852) (lf 68725718491165) (lf 68725718491165)) (lf 8658067569)) (node (node (lf 5570453523) (lf 8855274910680699322396) (lf 5570453523) (lf 5570453523)) (node (lf 17248559289) (lf 1044942878508122180) (lf 17248559289) (lf 17248559289)) (node (lf 15638257831) (lf 8117396146029278461990) (lf 15638257831) (lf 15638257831)) (lf 3424565)) (node (node (lf 120958896808090) (lf 105565330604086) (lf 120958896808090) (lf 120958896808090)) (node (lf 51132458688525) (lf 6936723444023752441864) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 8117414170323392626744) (lf 1990771) (lf 1990771)) (lf 3309923)) (node (node (lf 11745452175) (lf 136354072559706) (lf 11745452175) (lf 11745452175)) (node (lf 64327672078421) (lf 1098955282677137420) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641107641) (lf 8117540277710028996676) (lf 136905641107641) (lf 136905641107641)) (lf 1135014318951071772)))) (node (node (node (node (lf 1138821) (lf 864791194952532022) (lf 1138821) (lf 1138821)) (node (lf 7718002739) (lf 9150548944137946316878) (lf 7718002739) (lf 7718002739)) (node (lf 119311441649815) (lf 7969876222341210996748) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 9002984000946279481426) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624254603) (lf 1135026965952036954) (lf 13624254603) (lf 13624254603)) (node (lf 102816351084699) (lf 103360468844564) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 1044938474622779412) (lf 876645) (lf 876645)) (lf 3252619)) (node (node (lf 12416376969) (lf 9298275991627431346204) (lf 12416376969) (lf 12416376969)) (node (lf 125358017388738) (lf 1044950569250971730) (lf 125358017388738) (lf 125358017388738)) (node (lf 136355549880550) (lf 9003001991155533185062) (lf 136355549880550) (lf 136355549880550)) (lf 3227973)) (node (node (lf 4362346513) (lf 918836584202731578) (lf 4362346513) (lf 4362346513)) (node (lf 990904631520952460) (lf 828737105475076104) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389566549) (lf 9002956965054864048184) (lf 8389566549) (lf 8389566549)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 927848738104918074) (lf 1409359877) (lf 1409359877)) (node (lf 4094107669) (lf 107764958093380) (lf 4094107669) (lf 4094107669)) (node (lf 2040025) (lf 972854492574449676) (lf 2040025) (lf 2040025)) (lf 139105067245757)) (node (node (lf 10537246859) (lf 102264245534736) (lf 10537246859) (lf 10537246859)) (node (lf 8389140541) (lf 1098969576328912934) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 972892974139195412) (lf 1990851) (lf 1990851)) (lf 3490065)) (node (node (lf 10537361547) (lf 1080969471201902632) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489704943750) (lf 1099005860212703327) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 1098971775352274986) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260753)) (node (node (lf 8486322024707295297670) (lf 9150512907644345892928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583932433) (lf 9002893888271801679880) (lf 7583932433) (lf 7583932433)) (node (lf 16712130803) (lf 8560181066288524214332) (lf 16712130803) (lf 16712130803)) (lf 3441023))) (node (node (node (lf 2617319431) (lf 13825761358) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669491) (lf 945860934235734024) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126020867820175514) (lf 801734195516096532) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105595)) (node (node (lf 13892968591) (lf 9298122862643030704144) (lf 13892968591) (lf 13892968591)) (node (lf 1581247) (lf 105015709368376) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 6936741474914936373286) (lf 15638241477) (lf 15638241477)) (lf 3309861)) (node (node (lf 85835946946058649289785356) (lf 138546787287080) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8634004080183119200394) (lf 846751500763037704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 9002956961756329164850) (lf 16040911023) (lf 16040911023)) (lf 3277145)) (node (node (lf 12550758539) (lf 136353267253326) (lf 12550758539) (lf 12550758539)) (node (lf 1089990970752647314) (lf 1098953083654602760) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643491687329514818043960) (lf 9002902928456405270596) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 878301993364799516))) (node (node (node (lf 9740061023700435124228) (lf 1135019269370642508) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 66524279136297) (lf 972854491702034444) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 846777889042399252) (lf 14832853149) (lf 14832853149)) (lf 8657969217)) (node (node (lf 14161240211) (lf 864776895999770652) (lf 14161240211) (lf 14161240211)) (node (lf 581699) (lf 1098986074036666436) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 7231970444888118886438) (lf 16577781927) (lf 16577781927)) (lf 3473719)) (node (node (lf 270359) (lf 12214501430) (lf 270359) (lf 270359)) (node (lf 5167947789) (lf 9002758780282980319240) (lf 5167947789) (lf 5167947789)) (node (lf 111830139851395719213236274) (lf 7453367412465659838520) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3228009)) (node (node (lf 16040452239) (lf 138555109113976) (lf 16040452239) (lf 16040452239)) (node (lf 64327403610133) (lf 8560036924712169029644) (lf 64327403610133) (lf 64327403610133)) (node (lf 136904835801273) (lf 8560280149878373056580) (lf 136904835801273) (lf 136904835801273)) (lf 1335336)))) (node (node (node (node (lf 1138823) (lf 927848737836482614) (lf 1138823) (lf 1138823)) (node (lf 133603213631667) (lf 9298276019115222040654) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108004270019068054) (lf 9002893890470824935436) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2072701) (lf 1098993765584830546) (lf 2072701) (lf 2072701))) (node (node (lf 13624369291) (lf 702640709391581200) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150620029098) (lf 115455096930324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 945863679390810132) (lf 1892581) (lf 1892581)) (lf 3457287)) (node (node (lf 12349259912) (lf 12214255656) (lf 12349259912) (lf 12349259912)) (node (lf 1026932878448541828) (lf 1098993765584724050) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8255283307) (lf 6789203553321033809962) (lf 8255283307) (lf 8255283307)) (lf 3162439)) (node (node (lf 827433) (lf 9298276008120105762874) (lf 827433) (lf 827433)) (node (lf 7449731147) (lf 7453331357280361742344) (lf 7449731147) (lf 7449731147)) (node (lf 1135043461982863588) (lf 8560280143281303289912) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539321))) (node (node (node (lf 106501) (lf 1135014320964337722) (lf 106501) (lf 106501)) (node (lf 499733) (lf 630578720997998600) (lf 499733) (lf 499733)) (node (lf 104576584825608357357961242) (lf 1098955282677858316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139104664395965)) (node (node (lf 13758505101) (lf 112159850332176) (lf 13758505101) (lf 13758505101)) (node (lf 106115557187741) (lf 93465736896554) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 1098993765584617492) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 14698111123) (lf 13825065000) (lf 14698111123) (lf 14698111123)) (node (lf 50033081278475) (lf 6124949611188743929864) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314358860) (lf 8560118010396182773810) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3195219)) (node (node (lf 57728185999399) (lf 9298239982621621616704) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271052682756112) (lf 909801898767892488) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16577880279) (lf 8560199080687033729084) (lf 16577880279) (lf 16577880279)) (lf 819744752043212816))) (node (node (node (lf 79187223900077411688054791) (lf 14631329882) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 135801968418983) (lf 1044940126038065160) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 1044928579017981972) (lf 68725718605909) (lf 68725718605909)) (lf 2056439)) (node (node (lf 1140957193) (lf 918820090991149084) (lf 1140957193) (lf 1140957193)) (node (lf 1581121) (lf 103361341546556) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 6936777503711955402790) (lf 7449944167) (lf 7449944167)) (lf 3424553)) (node (node (lf 85837127663780156267462668) (lf 105564793733166) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5167996997) (lf 945830694041583624) (lf 5167996997) (lf 5167996997)) (node (lf 62129856946281) (lf 1044932977333436466) (lf 62129856946281) (lf 62129856946281)) (lf 3490139)) (node (node (lf 1548429) (lf 16107044948) (lf 1548429) (lf 1548429)) (node (lf 48933972369429) (lf 846753699786293260) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554745) (lf 8560199085085080240196) (lf 136905775554745) (lf 136905775554745)) (lf 13087506460))) (node (node (node (lf 1188972292932182020) (lf 1080977173353726030) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 66524816023593) (lf 76973062479884) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353181) (lf 945857082320945172) (lf 16980353181) (lf 16980353181)) (lf 17249050817)) (node (node (lf 5704425477) (lf 112160655638556) (lf 5704425477) (lf 5704425477)) (node (lf 1630403) (lf 1044943978019749958) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 846767996659007526) (lf 66528037642281) (lf 66528037642281)) (lf 3440955)) (node (node (lf 778267) (lf 9150503894947532996662) (lf 778267) (lf 778267)) (node (lf 59929625468997) (lf 9002776794681489833992) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662515) (lf 8560172056890246201400) (lf 16443662515) (lf 16443662515)) (lf 3195245)) (node (node (lf 1433745) (lf 963882476215369804) (lf 1433745) (lf 1433745)) (node (lf 64327135043605) (lf 9002812825677532119052) (lf 64327135043605) (lf 64327135043605)) (node (lf 9187586568371679461560) (lf 9003056050843736145988) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 13086916648)))) (node (node (node (node (lf 1204363) (lf 981891933365026870) (lf 1204363) (lf 1204363)) (node (lf 1089973376418857106) (lf 1117024657037197396) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882133) (lf 8117477196528920117260) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329366077) (lf 1098997064119713880) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944059559941) (lf 864770297587630096) (lf 15944059559941) (lf 15944059559941)) (node (lf 1548349) (lf 12818677780) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 107759387836436) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 14497022088) (lf 864793387331960872) (lf 14497022088) (lf 14497022088)) (node (lf 12027736546106338197510) (lf 1098997069152944216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 7969822195638356869162) (lf 16040943819) (lf 16040943819)) (lf 3342663)) (node (node (lf 10846928735012546469894) (lf 117660629778496) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 130855776895174) (lf 9002857859474782650376) (lf 130855776895174) (lf 130855776895174)) (node (lf 138554908754148) (lf 1098979471933669432) (lf 138554908754148) (lf 138554908754148)) (lf 3391869))) (node (node (node (lf 565253) (lf 927848738507571264) (lf 565253) (lf 565253)) (node (lf 1499191) (lf 860285394489851912) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 846767993437601812) (lf 121510733439131) (lf 121510733439131)) (lf 1139548161054572732)) (node (node (lf 7526974222789667537028) (lf 119856431841296) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953559197) (lf 882810542271004722) (lf 12953559197) (lf 12953559197)) (node (lf 860261) (lf 1098997064119549972) (lf 860261) (lf 860261)) (lf 3473693)) (node (node (lf 8043618171440365453450) (lf 16107044904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291233316286277107722) (lf 7748263089678137262088) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 8560136024794692288562) (lf 7584210991) (lf 7584210991)) (lf 3424597)) (node (node (lf 7046766601) (lf 117661435084876) (lf 7046766601) (lf 7046766601)) (node (lf 102158438020456222141603906) (lf 8560235080896750436360) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 8117540273311982485564) (lf 16577650871) (lf 16577650871)) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 16912769148) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651826838) (lf 1098953083654496264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 846774590507466772) (lf 68725718605853) (lf 68725718605853)) (lf 2023615)) (node (node (lf 9731940489) (lf 100066027552796) (lf 9731940489) (lf 9731940489)) (node (lf 11806492703664705601568) (lf 909834883244310596) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 9002812839971183280166) (lf 6912794663) (lf 6912794663)) (lf 3326251)) (node (node (lf 121508719730843) (lf 131953073193006) (lf 121508719730843) (lf 121508719730843)) (node (lf 51132458688581) (lf 74774038609928) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 7305757431078695960632) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3318163)) (node (node (lf 11142328850567594852390) (lf 131955757547606) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135158341) (lf 945832893064839180) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283625) (lf 8117513256112264724548) (lf 141303956283625) (lf 141303956283625)) (lf 107212853379100))) (node (node (node (lf 1138699) (lf 131954482479188) (lf 1138699) (lf 1138699)) (node (lf 136352328261814) (lf 105014769303572) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 101162317971476) (lf 778319) (lf 778319)) (lf 2105585)) (node (node (lf 1237139) (lf 119857237147676) (lf 1237139) (lf 1237139)) (node (lf 55531042086981) (lf 945866978798223434) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757368004648) (lf 7969876236634862157862) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3375425)) (node (node (lf 1269903) (lf 8855301948771138011194) (lf 1269903) (lf 1269903)) (node (lf 121509793849541) (lf 7969795155348894924808) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315699) (lf 8560181064089500958776) (lf 16846315699) (lf 16846315699)) (lf 3342701)) (node (node (lf 1974465) (lf 8043744298613848326220) (lf 1974465) (lf 1974465)) (node (lf 65426915254343) (lf 7969822179145682452492) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615707) (lf 9002956972751445442630) (lf 8389615707) (lf 8389615707)) (lf 131952334995496))))) (node (node (node (node (node (lf 155659) (lf 927848737299611694) (lf 155659) (lf 155659)) (node (lf 3959873587) (lf 1080977167783460942) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415315) (lf 8560136003903971360780) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 972888577434910794) (lf 16980599003) (lf 16980599003))) (node (node (lf 9597722763) (lf 1135024764781297750) (lf 9597722763) (lf 9597722763)) (node (lf 103916399648939) (lf 105015708942356) (lf 103916399648939) (lf 103916399648939)) (node (lf 2097372) (lf 945859281344233492) (lf 2097372) (lf 2097372)) (lf 3195139)) (node (node (lf 14429642899) (lf 9150512887853136592924) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565910645915652) (lf 1098989367538212938) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664621465828) (lf 9002956955159259398182) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3547567)) (node (node (lf 104463940632718) (lf 12482936890) (lf 104463940632718) (lf 104463940632718)) (node (lf 990904631520952460) (lf 7969822176946659196936) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867093) (lf 9002920936257845018680) (lf 68727597867093) (lf 68727597867093)) (lf 3424627))) (node (node (node (lf 7158066364012550996100) (lf 12483584058) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 958515) (lf 9298239994716249522262) (lf 958515) (lf 958515)) (node (lf 16711885015) (lf 945832894810177548) (lf 16711885015) (lf 16711885015)) (lf 114852675792889672658288700)) (node (node (lf 9887797112474035109892) (lf 1134986279256391696) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8389107771) (lf 860285396503117862) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 972888576092618772) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 3959644171) (lf 12885426216) (lf 3959644171) (lf 3959644171)) (node (lf 963883583311200390) (lf 127556167499880) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1126030764498567338) (lf 9002983978956046925866) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178833)) (node (node (lf 1035927981531652258) (lf 9150503900445091135552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7583948877) (lf 8117450172732132589576) (lf 7583948877) (lf 7583948877)) (node (lf 8121147447) (lf 8560172059089269456956) (lf 8121147447) (lf 8121147447)) (lf 3359103))) (node (node (node (lf 1105927) (lf 1135012670153392192) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407757334) (lf 891817738707189768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126020867820241098) (lf 1044926379994693652) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 974959)) (node (node (lf 13892722831) (lf 1116971880478834704) (lf 13892722831) (lf 13892722831)) (node (lf 516155) (lf 891817741928415288) (lf 516155) (lf 516155)) (node (lf 958565) (lf 134148204101652) (lf 958565) (lf 958565)) (lf 3178789)) (node (node (lf 51129237020685) (lf 117653516222504) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410416439435) (lf 765686706262409224) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 9002902918560800620594) (lf 16175194287) (lf 16175194287)) (lf 3178841)) (node (node (lf 1342130966965346314) (lf 13825114190) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1089990970954113218) (lf 9003001974662858768392) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950943320) (lf 1044938474891575356) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 89620666974236))) (node (node (node (lf 13356032135) (lf 981896882039767116) (lf 13356032135) (lf 13356032135)) (node (lf 8120639543) (lf 882782499154460684) (lf 8120639543) (lf 8120639543)) (node (lf 12839492372788973043788) (lf 1044932977064558612) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 8658067521)) (node (node (lf 12013723795) (lf 9150422815860589019164) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231151800) (lf 1044942872669577284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 8560118003799113007142) (lf 16040911047) (lf 16040911047)) (lf 3359031)) (node (node (lf 990895282651873420) (lf 7527136373262611120182) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 59928551710733) (lf 7969741112153366380552) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 8560136028093227171896) (lf 7852679251) (lf 7852679251)) (lf 3342691)) (node (node (lf 16040452267) (lf 138553095848026) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076821) (lf 6567788564747913576460) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956185305) (lf 8560262135479863541828) (lf 141303956185305) (lf 141303956185305)) (lf 107214597963816)))) (node (node (node (node (lf 1204357) (lf 12215148598) (lf 1204357) (lf 1204357)) (node (lf 63225610002451) (lf 9298122896727891165262) (lf 63225610002451) (lf 63225610002451)) (node (lf 135804116164807) (lf 8117450174931155845132) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 9003002015344788996178) (lf 16846250171) (lf 16846250171))) (node (node (lf 11476787339) (lf 1135039058432458864) (lf 11476787339) (lf 11476787339)) (node (lf 138001260109995) (lf 107764957872148) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 103361341259796) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 14563860617) (lf 11677319208) (lf 14563860617) (lf 14563860617)) (node (lf 112163408068740) (lf 115455969452114) (lf 112163408068740) (lf 112163408068740)) (node (lf 136355549880548) (lf 1044926380263669798) (lf 136355549880548) (lf 136355549880548)) (lf 3260741)) (node (node (lf 1368227) (lf 9298077849736501100602) (lf 1368227) (lf 1368227)) (node (lf 120960037978252) (lf 9002839845076273135624) (lf 120960037978252) (lf 120960037978252)) (node (lf 112434676557187077582389332) (lf 8560262128882793775160) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3375481))) (node (node (node (lf 73733) (lf 102265520816186) (lf 73733) (lf 73733)) (node (lf 7852236857) (lf 115461539487826) (lf 7852236857) (lf 7852236857)) (node (lf 1794139) (lf 9002983962463372509196) (lf 1794139) (lf 1794139)) (lf 139105067049149)) (node (node (lf 13758472331) (lf 837748701165731856) (lf 13758472331) (lf 13758472331)) (node (lf 68723839311901) (lf 860288695306485802) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 990907372917112852) (lf 1990819) (lf 1990819)) (lf 3178773)) (node (node (lf 12550643867) (lf 1116998268757737512) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 134153237332076) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 6936804531906789441586) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293521)) (node (node (lf 3825541159) (lf 9298086860234290741312) (lf 3825541159) (lf 3825541159)) (node (lf 184725470298188) (lf 7969885227341442498568) (lf 184725470298188) (lf 184725470298188)) (node (lf 16712130791) (lf 9002902924058358759484) (lf 16712130791) (lf 16712130791)) (lf 3506559))) (node (node (node (lf 4764803079) (lf 13826023502) (lf 4764803079) (lf 4764803079)) (node (lf 101717107859607) (lf 972852292678778888) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020317460381850) (lf 828755793682972692) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105591)) (node (node (lf 7600842263877932630150) (lf 837755296490520604) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564859) (lf 1098983324787834936) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 8560054953404329705510) (lf 16443547845) (lf 16443547845)) (lf 3326245)) (node (node (lf 85837127537679366701088780) (lf 1135043453861691432) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8634058123378647646346) (lf 882780298318872584) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040714415) (lf 8560262125584258891826) (lf 16040714415) (lf 16040714415)) (lf 3359067)) (node (node (lf 8633913991695749628042) (lf 138552290541646) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 747674506507747340) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445145505848) (lf 7748542345840383574084) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 837759151358033948))) (node (node (node (lf 1188959098322862084) (lf 113262784577614) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4362543145) (lf 990868890211549196) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766813) (lf 882806686598234132) (lf 139103053766813) (lf 139103053766813)) (lf 17249050873)) (node (node (lf 14161436819) (lf 8855301932278463594524) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 1098986069003329604) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 7305757421183091310630) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 778273) (lf 131953610063926) (lf 778273) (lf 778273)) (node (lf 7315628109) (lf 6789167505832317108232) (lf 7315628109) (lf 7315628109)) (node (lf 16577896691) (lf 7748515317645549535288) (lf 16577896691) (lf 16577896691)) (lf 3309929)) (node (node (lf 131403384938639) (lf 927853679062138956) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 9002758782482003574796) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445854497302812360920) (lf 990899677409542212) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1597480)))) (node (node (node (node (lf 1204359) (lf 107214598209590) (lf 1204359) (lf 1204359)) (node (lf 837769598262853778) (lf 981902372551442516) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108004270018969750) (lf 9002902897670079692812) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727732084845) (lf 9003002018643323879512) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624500363) (lf 85771570872336) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150620029082) (lf 118753631862804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 972885277557686292) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 14496743560) (lf 918834384642424872) (lf 14496743560) (lf 14496743560)) (node (lf 1630279) (lf 990910671653404760) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 8560090984400371990570) (lf 7315742795) (lf 7315742795)) (lf 3211591)) (node (node (lf 160535408869380) (lf 112163071557696) (lf 160535408869380) (lf 160535408869380)) (node (lf 7449731143) (lf 7969840191345168711688) (lf 7449731143) (lf 7449731143)) (node (lf 1135043461982863588) (lf 9003002001051137835064) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 12886237248) (lf 4630618117) (lf 4630618117)) (node (lf 958525) (lf 105012487421960) (lf 958525) (lf 958525)) (node (lf 104576584825608357357895706) (lf 765703198936973332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153060609606975708)) (node (node (lf 10537246853) (lf 113259361976336) (lf 10537246853) (lf 10537246853)) (node (lf 139101174472891) (lf 1098983323848310826) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 990910671452045332) (lf 7315726437) (lf 7315726437)) (lf 3375389)) (node (node (lf 12550627467) (lf 688168) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385855918146) (lf 6789032397843495747592) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 828760195219259442) (lf 1957999) (lf 1957999)) (lf 3227987)) (node (node (lf 57727112241161) (lf 9298276011418640646208) (lf 57727112241161) (lf 57727112241161)) (node (lf 184725470298128) (lf 9002920909869565952008) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577880247) (lf 909830486070214716) (lf 16577880247) (lf 16577880247)) (lf 837759150552727568))) (node (node (node (lf 9597689991) (lf 16107462768) (lf 9597689991) (lf 9597689991)) (node (lf 7010591510958326464662) (lf 105012488142856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 93465736462356) (lf 51133398294557) (lf 51133398294557)) (lf 2056431)) (node (node (lf 10035172900632860393480) (lf 85767544438812) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11806208975238779568160) (lf 1098983325056270396) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 7969795171841569341478) (lf 7047274567) (lf 7047274567)) (lf 3162411)) (node (node (lf 85837127663781805736230924) (lf 864786791604420654) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6241755211) (lf 972852292208459784) (lf 6241755211) (lf 6241755211)) (node (lf 7584211053) (lf 9003056040948131495986) (lf 7584211053) (lf 7584211053)) (lf 3539291)) (node (node (lf 12617859212) (lf 16643981396) (lf 12617859212) (lf 12617859212)) (node (lf 51132995625029) (lf 882782497342128140) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456473) (lf 909834884116725828) (lf 136905775456473) (lf 136905775456473)) (lf 918841536836894748))) (node (node (node (lf 9731907719) (lf 1135020368882270286) (lf 9731907719) (lf 9731907719)) (node (lf 12953526455) (lf 1098983321835044876) (lf 12953526455) (lf 12953526455)) (node (lf 1135028616763637916) (lf 972878680487821332) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17249018097)) (node (node (lf 10182981046450943836164) (lf 113260167282716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1663171) (lf 108864469827654) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 9002857875967457067046) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506491)) (node (node (lf 188431) (lf 105565599039546) (lf 188431) (lf 188431)) (node (lf 51132458639373) (lf 6789203534629336137736) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 882806689282687032) (lf 16577880275) (lf 16577880275)) (lf 3244397)) (node (node (lf 1974447) (lf 981896874993287244) (lf 1974447) (lf 1974447)) (node (lf 102762974726248130400632852) (lf 6936804511016068513804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854496202495295672) (lf 1098986069003436100) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 117658683621416)))) (node (node (node (node (lf 1335435) (lf 1080963977066709046) (lf 1335435) (lf 1335435)) (node (lf 8929061901273685835922) (lf 8855419057754612645974) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248486510676) (lf 8560199054298754662412) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727329235005) (lf 9003056064037875679324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 42333143965709) (lf 9664004112) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362575931) (lf 7248535572) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 1098986069003108372) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 1269787) (lf 12482723880) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 1098997064119607384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 8560118005998136262698) (lf 16040943787) (lf 16040943787)) (lf 3162443)) (node (node (lf 10847144912193109426215) (lf 119859653066816) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 113813011087502) (lf 7305793433487435923464) (lf 113813011087502) (lf 113813011087502)) (node (lf 138555110105316) (lf 7453367414664683094076) (lf 138555110105316) (lf 138555110105316)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 105564055699520) (lf 9463472261) (lf 9463472261)) (node (lf 31339772796967) (lf 860288693024784392) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 882796790993436692) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609204125884)) (node (node (lf 3154255887) (lf 131951059927056) (lf 3154255887) (lf 3154255887)) (node (lf 16980123837) (lf 891817741525762098) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 1044956066809085972) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 1286173) (lf 16643981352) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 8559919828922833928200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 9002857882564526833714) (lf 7449731119) (lf 7449731119)) (lf 3539285)) (node (node (lf 10920940896786378440712) (lf 119860458373196) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102157552558725185994768402) (lf 945830695786921992) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 8560262131081817030716) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 918841536031588368))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (node (lf 9076653868811560468630) (lf 105012755857420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 882803388063301652) (lf 68725718556749) (lf 68725718556749)) (lf 1958079)) (node (node (lf 79724123619464) (lf 7084387479601361141788) (lf 79724123619464) (lf 79724123619464)) (node (lf 11806492703664705568800) (lf 945863680263340100) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 6936804525309719674918) (lf 16040927463) (lf 16040927463)) (lf 3359023)) (node (node (lf 121508719730829) (lf 136351119769646) (lf 121508719730829) (lf 121508719730829)) (node (lf 59928551710789) (lf 1098953083653881864) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194345) (lf 7453331383668640809016) (lf 16175194345) (lf 16175194345)) (lf 3514795)) (node (node (lf 11142328850567594852366) (lf 136353804124246) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 46734814781461) (lf 972854491231715340) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283577) (lf 8560235113882099269700) (lf 141303956283577) (lf 141303956283577)) (lf 963877533110681628))) (node (node (node (lf 2885787659) (lf 136352529055828) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 93464864047124) (lf 1531963) (lf 1531963)) (node (lf 17248788697) (lf 1098979471933243412) (lf 17248788697) (lf 17248788697)) (lf 17248952513)) (node (node (lf 1237127) (lf 131951865233436) (lf 1237127) (lf 1237127)) (node (lf 46734412128261) (lf 990902975072010314) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282196226605860028456) (lf 8560172046994641551398) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3408193)) (node (node (lf 1564827) (lf 9150449853951027707962) (lf 1564827) (lf 1564827)) (node (lf 112713566560397) (lf 9002812823478508863496) (lf 112713566560397) (lf 112713566560397)) (node (lf 16309182643) (lf 9002902921859335503928) (lf 16309182643) (lf 16309182643)) (lf 3285391)) (node (node (lf 1974417) (lf 9150548943038434689100) (lf 1974417) (lf 1974417)) (node (lf 48934106488855) (lf 8117396131735627300876) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615675) (lf 9003002008747719229510) (lf 8389615675) (lf 8389615675)) (lf 136350381572136))))))
set_option maxRecDepth 524288 in
private def p24280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64c10b421b8326086a1e4c2f9079106960c781a486570bd4195425785a2095a12dc2d104b5087e0c9821e8433064c10c421d832608720e7c191039d0cb617a832c86530bd4194432585ea0c92193c2f5064d0d3617b834c869f0bdc1a743cd85f20f32173c2cd05cd38d617b8e349bb709e46ed44b189623bca685c1931cfd14d60c78534835313bc0d44c439886312c68583eb1a013c5e01d83069e2b132c2838f138942165a36ac7930da91bae3c986ea9a0f04bc0b04c419882341a0f7c66103de061a183c2eb060d3c46251801b1d1d376e16885b30202096a67dccfb07a60fb41f48c9499f733ec1f083dd192d33ee65683f51bb50f2e17c83ca988733ec67e83f5188533ee1f683e9187d31067888c4107ea33ea788c3e107ba30fa787c18b054204840a84ddd87c237726efc3f507c2377a786c1390182061a360c7070d813c2e0948601077210d2784c60905290c4e02083129e0f13942854f058a8615042594f0385a2040412b47918f261e42780c4e50a0d3bfe64f8deb07aa378a77eccc11be20f7c70743cb8afe0f2a77dc12d015a058277cc6710c71341e6258d0707be340277bcc911b760f7c6d543cb81de0f2a77ac2f70a4a12ca779c4a3003606aa18ac04306290a5e16782969de305ec08a46dd8df61b72777c05b03553bb627684e90cc13bae30482969dd319d41734ee785f20f2a772c76f0d3b1d7434e4ee3820209726e6cdcd07263762770c18f09ca069a76fc0bf03c10a6616782989dbb0b3c30482989db704bc0b34ed98cc616243134ed79da23b52181c2eb06053b5603f81c6983b19f42444363983a0d8c607835f18610d8e60e836306ba304a1b1c363183b308460e83751811374e1b6835b1ba53b4e28c807f1d5e071c768ce430d413b3e332862686cb0d941b08dee9d9b00dc7634ecb82f6045a764c085038d3b1e26083089d8b0de4260851905d601fc01b81c71cb60c22388c75d0e211ace3ae86b29d8715842af86609d83064c07f80e70356128410d4ebf8c6a166235ac7130df61ad25ddcbbb07e60f6c5e04bbb97760f845e34ebd893e1284309459f89de167a75dc0f302a13ae606383a09d6f0b3434082e69d6b1a042434eb38cce0b6a758c2eb06d613041824eaf80fe39b2756ce430d8d3aae301866f0cc13aa634084889d4f17642f486609d4b02140e24ea3818e037a750c1b90362338274fc4c7098637da1e7c0ef079d091616482449d3b00c4182806f1d371a643854e9980620c120d4c18f00ce07ac0d44e978492167a74ac08d06953a4e098812d06953a4637e86df8f521b7a742c18501bd1ae63cf86b88237040c08d46058b4e3a12301c6050c0612ca747c18f03513a36046834c8b3f063c2cf460b8a420d341a4801f0c1612ca745c4cb0bc6141a744c123086d18fe066863e9d0f02341a74e858592066c29e81e102ee091a741c60102520a12740c2cf0c1e15043304e7f8afe03bc10d4e7d89ba014c18f4e7b836239e60cb8e7780e2397e36486998f321a6203ec07d1b1e132c72f4e7586b214ca739c04f00e517de3848769060e162c27e45f58bee193c2fa4e718dae1b2a737c1bd032d1a360de81970d961a343528e6d80560dcc735c0d501451dde38685590d1a1ddc2974e698e2a1c22733c4930ee61e5c3b0407d80fa397e72f8d929ccb145c2974e638a3214ba730c61d0a61397611b8d929b131c3436bc78d0eed1a4e26b86858ab213ea03ecd911cc201f42678d71007a0bac6c884b5093a126c24a8197036606f46718b8700b61a4c0d48d1d03b2146463b8225046a34cc6b18e5d004e03bc6c483df060e1c240ea868517fa1b5c03f81c49cbb146417584b5093a1264007803f043a2ff413f837900fe071c1828e5b9cba1b5a349c49d092a06cc72d407d899e35c401e82eb1b2212d473183051b2201f400a84cf1ae200f425a849d092a1c2438886850d261b5c36681970366338c0d481e303b238f468e4e6386be0de46c0808d17f9398636686930e22133c6b8803d05d612d41b583049cbf08e463b471f8e3e39763cb87089cb7338c0f181a89cb30054006807a862b0e0c18a4e578b7a042c20a4e558e3e1e5c3504e538ba61774330431180860c42728c14706f602a2727c6070895179e2eb85e70cc1392e17b8e4a8a6b13941278063035514c629a848d0a61393628b83630a65392e29280970699391624784fa8da33914368463f8a9e0e82187c2f3061d18f631e864d0c7d39263cb871e9c8f0bcc18a47158d0a1c52722c7970ed125a617989689c871e5c36b4e418e2e1c8271cc5191c7138fe0008e3d8a32071239cc103030d1a3e34787388ed7135c18e46898d121daa38bc6890e2d38ee17983129c731dcc2994e378e4a1b6a369c7990da525a626783148e4b1a4c39246d98da61e6436c492f8f2e1b42355c7810d5504260848105004d246e07f80fd004d167e03381aa85bb0b1416e41e5811e07940e745998b3e12642cc4913922609c4131826f1235244e489896904ca24ba489c26704e6244a71ac12d02620d3a718ce311b0a0de46b64e3186ce0d846bb4e2f9c6238bc11982211a7d38c61158e309c67219c1dc88649c5f38bc718c237044634e2717cd2f044e35aa716cd670ab235a2715c05f00c6061a712c0431c4938a617583eb0605389e0178039006a2cca712c37f0629) (q (ReplayFast.packedGroup 6 0x146c19d4fef9fde29ea72fce5f032d3fbe16882d31c8e002c0d2400980121b327f6c2d105a613bc03381ac9fd70b441698ee09fd3005405e4fe78d8e1b343658e490d4e1b5c19d80a3075614ba7f2c71106093f8e7ad81509fc3135c18c4fdf88723a1a7eec0d500e13f6e02e832a867b021428d833c93230a8415789909fb315642974fd7899e0c527eac4a10a153f4e266830c9fa30b3c16880ef0afe087a7e7c0411c8d3f3626683108a5b1b5c2964fcb8aea08627e4cf51014d3f1e03f80a69f8b146476a4fc38d4a1b2a7e0c0d500e93ee626b804f063d2aae2028aa789c60caa53dc2cf05a23ee455382190aea29ec11c8aaa9f7f04fc1614fbd899e0c4a7ddc4cd06253ee61128a7a9f6f0b441698fb580b606927d9c2ad0f153ec616385ff0ec93ebe15382ad12ed3eb615180fb0b56081c13182450f163eae37386fc9e773cec0cb45798afa15e27d4c09f0312054a7d3c103090a193c20b4fa58206045a7d1c12d02563e8603c8077004d3b3676682de9f3f04842ff82849f3b0aec76e4f9b8b76097a7ccc5ab01f6091a7cbc6eb0de93e5637987869f2713241834f91821610627c7c5a50b95374e6e9836281d303b4074818686c3381c61683611bd13b3e2fe84551d9d3e3633385fd08b23d027c5c2cf025e061a7c4c12f05313e1e46089e9075627327bac54f019a0e8a75dc0fb1ee9143e09184571d75143628684950a1d3e1602681a28c5317f43144f838dee05427c0c10504ad3b6e05d82b91db53dfe12b85b704393df61038e829ef7042c20b4f798206105a7bbc2450dde192a224c2f905ee11227bac5ab04893dce1a0844c8f6303ec2d587b09ee304d40c3444d8c9a1944226817d07411bde35f86f69edf048c21a4f6d8d521c4a7b5c6890e153da6020830e9ecf06c467a4f658996166a7b1c4731e8d3d8613b8eb69ebf0b747aec1531eb71afc3814f599e760c1a763c6731d8d3d5e095812d004d3d56267859a9ea714cc7a8c6a90ef915e62bc86609e9f1a2436447258e4a1a527a6c60708d618ea7a5c1210542054a790c2af1e413d2632d81f09e8f19f42434f45899e38ea7a1c6671e830b743148f3f8f121bfa08dc42902353cf6021830e9dff19cc77f4f3b8d9e1c4a79cc18102293cde3008331086d113e308844e9e6b02c405580269e67040412d4f0b8a52199423281230bfa0cc43148f0b086d3cc63a786b69e5f1b043d24f2d825210da795c181022d3ca62728f2780b63a3a792c5470ac53c8e2728e8e9e43199c16e4f1f89de0caa78ec17d01bd3c6e091845d1e3317f421b4f0b8df61e8a77fc471090d3b8e0c58edf8cda0b72766c6ad0e053b1e23a84869d830474080827c9d6707541c74ea58996142a3c1c7050f053946728807a9d3b048c2fe83b908693a66271850a9d131a3c3874e7b8566087236ec5fd08691b0e28c8ed50dba1b0a728c05700b2061a714c0090d291ec60bc87848f5f15142b1475d8bfa1d723d6c0ef0afe08722fbc4c50bed07be16981ee8f570b4477147a985d63a72302c26d0c091e9e0178e7a8f3f33ec77f479d806639423ccc4791e150d961b383648f2f0de4766479385963b7a3c6c1011d811e2e1628eb28f030bac763476b85d63a623afc51b1d491d7623c8e888eab0bb43b5460b85ee182a16fc2c505bd077e16581de867f0bbc19f431985da0c6218fc2ed063d091e164824683c30b2c0f041db8596076a19dc2ef0675090e164824284830b241204283858e0a0a0eec2cb03b90b6e16282da85b30b1416c42d7858a0b5a182c2eb06091c1e01d8e2886030bac180430985d60c221e0c2f107810c6e176831a863b0bb418e43bd85e20ef21e1c2f107850efe17883be886711e4219443788f210da382c7070e091be638386f88ddf1c1c37741798ebe05e235fc75f0d7d1bee3af87548d5b1d7c35646cf8df61b3a354c6fb0d511a7e37d869e80131d74004472f8eba1cba353c75d0d4d01563c080548ec71e4c3b1473d8f261cf2372c7930dc91d163c987448ec31e7c3b047898f3e1e723a8c79f0ea11bce3cf86f28ecb1ea43b246918f521a423a7c7a90e9d1d063d487408de31ea437846e78f521b9a3bfc77f0f151d6e3bf875a8e9b1dfc3a647598f1a1d62395c78d0e551c8e3c687228d4b1e3435247498f321d22394c7990e511b163cb86c48d071e5c34147338f2e1cca325c7b10c951e1e3d5864a8f0b1ebc32547678f5a192a3b2c7a70c9515b63c4856c8ec71e1c2b647618f0a15b2249c76309251b163b084928d871d9c24946958eca124a0bcc6c502f11a46361817880ab1a5402a40098d220022345c68b00111a1e34380088d071a0c0044f09871e0d3a142c2c7050910d623c8434880311ec200440388f6100a19cc2ef06710cf6177833c866f0bbc19b4ef5859e3c22189c2f306253ba61668ee89ddf063c777431585e60c52779c1911de93bae1678eea9d2f13bc74b4ec98a363b22749c2f71d253a5617b8e94879f15fc1e74e8785ee3a1a741c2c71d053a3617b8e8c9cfb0bb473e431185e60c4273fc4cd1c7507c616981f09c4b0bdc712430d85e60c321a8c2f706a10d2e17b834a86930bdc1a4425985a2096212ec2d104b9097e168825e878f0be41e3429b859e0a6a14ac2cf05290a4e16782928357063c0d541a7831e069a0d6c18f035907960c881e4842f) (ReplayFast.packedGroup 6 0xf0624b84b5092a2f8c5f281bd1d5a1b1c36686cb0d3a1b5c1e08fff17b10f063998567037a0cac1fc833317b60d3c21783c3000a01ca199c5170ab23fe2003c497096a1254014800f001a002c1788b270d0e3edc1998be317ca159c75686c70e2a39243998fd117b6145c36284d717b20ca4195839107f20f04003835906753f461a7834d085e0e441de8f9107f20cac5ec4ead837a12d40cb4333892e12d424a82f11d5a331c2b381bd1fa232844dd83330d8e065a199c4d70e2a1b147c8833307220d346544fd1837a159c19583f9032e3f543638ca90e663f441a74fd586b626ea7afc0810a2e3d7a7e8c42f07793ede17886c396ba2d7c5998567093212d4113823704662d245a68b4b04360874124827f050e2d145a384d90d851a1e11c86869f23135c027831c948f135c5234f85849206aa696c6090c711b4e26c8f848d0f1a1c7c88b428d0f038c24c8029001e0bc47568bcd037a08c46ce82251ab208d410d821d1b9608f412482871a2634b426c804d00fe068c36986869c83089411a8b7f173a3edc10e8b6d04fe0a1c0d98e4116e93ede118821b04922e3a7c8c1bd126d3d7e1b3833a9eb3092410d4ed58a522752593c499096a0bc476a80e3047200266198bcb0052003c112823504622c9c6ab8dc91b36092410e8d11050e06c40268d2b0012065a76accc317c23ab61b989ba9657089c11b82331656319c6468c7b043a092413f8287188e31540d88e418a32065c7568ed49657089c10d8c66964f089410d8d56963b040c2094b1386f20c12584c5bd1f212ba600a834c95af00d40178b3a9577073409b829294c73d64264803d032d297e36986c894ab19ac16d87950b950c2652a830903aa298c1128a5e8d233c8434886fc9527179475f4a8b83163d7a540c18b0cda3d7a52ac30914aa2aec1128a8a94ef0d7c28b853294ab0c241118235150128f62f285988f2b1c143ca497b87023f7a2fbc49714791596154897a86eb24bc0d04309861213242618ae88613159459385f7061229dc59385650bee0c2411c8a5e86132a4c184823914aa2caa184cb1d061208e41a982cf05a208d410b8a551ce22b5c0af8375165d0c2611c803d1fa20b4c1668b0906121c3436b8a550406074c59785531cc62ada584c3eb07be2c242f08b12963b2c7411c8e409ce3003c00e80bc9c830b3c16882311c812c8e1848d890a5d2c7616882cd04f92a4e52a8aa303aa08dc5454a7189323f522fbc5f714be034404580dd146e1e9e02687a68bef08c459385650bee29c45918a5e94ef295453b4a7195262c7411c8a5501a23f440458b1314b60f7c5384b1d95260b3c1688b1d047239067e58ace963b29540898e4104722c72720c3eb126d2a4e7e88a9314aa2a8c1ee80d10116037451b8a71809a29c22fbc08b036217dc52f80dd146d17de2fb8b2394aa08e453b4a55859e0b447e545f7811606c411c80dd05a20b3451f8a5b14aa178c13e437586ea2c8a2b2cb270aca0b3c16885f71f962a8a2fbcfd1152600f4175808b09b206cc16782d105a6159c10b8219003a129c0e78a7d0bee1b1428c8a9c8acb2c9c01e808b09b206cc16782d105a608e410b8219003a15942538575039e2adc0cb82eb0d8e1b1428c8b2e964f0814108c21104722a3a580c2d3059a080a57bc4d7009e400a53dce710a5d291e0278a468117022c53d865f0ca63fd42b182d3059a2bb257ac0711dca13ea576c0b504052b963538e6c95b3135c27d4ac19c820cea53dca7b1fea3edc32f865305a60b347428abf8ac6080a55ec00b1c752ace16982cd1d0a080a045ca7b1fd6022a538c031060e3a6c0384a5180620c14389869f00e5293672d830481173fbc0458a49897a1324572408b9fde022c53d4a4787260c72521c439078d28f62538596801301fc004408b811628ec5218a3d044e2b0251eca3b1fda0b4416982271479290e1138abc841f3d3c27c408b859e0b44169808b041e290c5238017043e12840d34a4785a20b4c0d24a439fda0b441698abd147b2afc0d2803d00b628f40de9005032d28ee16782d105a6258e10c82170942005c0d64211859e0b445768fcb1579083e16782d116563f2c560408b859e0b44169821115ca2c9c1758fb714aa022c53883790ed61c244b181a5034e005424f84d3039e1b1428c8ab281173fb457a804f007a0b441698a3b1602069c16782d3093e134c1078ab30116073a51dcfed0cbe061416882d3034e127c1d18e8c8d2b01fc051421184221a547db8a428d2b1a547db8a568d2b1a545248ffd148e146451d4a478d2a292456c856b148d29267db8a48948f00f416882d3034a069c7db8a47002a127c5268715069e1c2421c830506ea294256cc69505d62b642498717148f3fb416882d3034a069c7db8047002a127c5238a49069a0e443aa4695807a0bac56c835f0a2e258c7f2869495b33fb416882d309a6135c0d6805b148d258e16782d1041a08244b14a3b9f6e28ea108c1bd15b1083e28c82eb059e0b441af8085060a1c2436286830422083c4b14ad99fda400456c900715ed3cee79d8304a00f00f40cb86cd0e223ac2802c0311ffd400e3aa8071075613ea800c02f032e3ffe02786cd0d3a01ca7fec2cf05a63fee2928097039d3fbe53d82d105a63fbc24a81a69ff30d642974ff79e9e13ea7facfeb14f53fce0058e469fe3))) (q (q (ReplayFast.packedGroup 6 0x1a606180689cf300bc73c49b589ce0c924bec495215123be4da88ef055225f2474c29f05560ab447450bf8cd619b44f450bd933a268c20e899aa153125c2a84f5d83160aac7ae90a8a177169485350b98a3a0d3285bc089010e061a85ac00b001a033a859c0eb0512085a858c4af079935561128d54a15f064c12f50ad8556143a855c4df0a1142a60c582ab05b5429e0c582af0f161e5484d50a58942129c2a850a388fa3cdc300909c9f633ec437e415188c60542850c79b0c4d427e23d8e9d0bfa42763a887869f073e7c15481211f05409e2a59026a137198c2c385ca8c873b9482b811a8ba30be417a84108b9b174432185cca1330a8c2ff90978b0e189a84ac0cf030d424e2c680f307ed42462c585891299421e20b908708213cbe4f6858b13b1280e2c58a0282a3189c79781509f2b11e47ca508f803a005c067508d8216097a845c0fb08053e561648f9486bb0d74038508980ba0e7a843c107079942160bd825e848f1bac12340a5809e029456c508381d6061a718ce3118062fe41af8bfaa10304ec09983cc9cef00bc737804f1ced0dd61ba86c69e7700f479d452d8a5a1b2a71fc7730efa390c3678e3f032d3d3e26e8f4ea0ff30e41138c4aa0fb03ac830507b83160abc3c54e199c3230ac1bc8de6a0f31d4437f4fc3806a3f0c34a5077806a00047e1cfc3032d32862f6850c82af32845af822516fd05560aa816b02ad41d601c8196a0e7018c0d5507184f61432837c383061d41b63d6825ea0d704ec14d506980ce3a3a03ace9b00e9093e031824ea0b7013482d46d18da213ea833c2db20cb1e542e7506380ca103419550618512087234bc69700e1417e64d8cbf19891b6633185890b95068636c81a0849f093c0d54ee588523de2054ce3d1cb61e5a052cee500e1000605480010149416e018905aa0bb0174611505b80e23a6c3b5505987023a3282bc05d06513ede7db8304a0ab126424a82491f0a005c10f4c5786b2315a784c51d1e113a460c68e90801300d40044685896e1a12829c03716250bc601582f08d8712dc361502d81d640b2828c035032d1a4e25b869294ef130453b4333896e0cca79bc1291e6d3a7622b8e9ca09f132482746d3836e1b4a56bc03d15ad3e9e2148fa69f3f0aa47cf4f2183163c823cbc2eb0f2d413e01e83049067413c828883305421f8a828c2a3055e1f3a827c825108e0aa43e84e3d80fe38f2826c439069d3dee2de8f7aa097137c2708660a09315d42cd504789ca2bda7e7c4cd1f9d41162d38244a087072414c504188da3d1a81fc065064d40f60bd8162a07714741a8503989ce0ca281bc061030d40d611a822318c93a4616b8e910f2532fe1f783f5197d31866308227044a328a630cc610472351a819d0331aae08e46335033844e08946625031811606cc0d78acaa05f3bb471581aaa05b05fc815c57904391d6606381868e6f1d6439b4b9796fa088c5cb5029840e08ea813c54909653dce2348f73090d409634084849ee30254220834e9e1b3c347b88fa09e97062c7a550238aea165a810c00f1c75407e1cb8784a03b0b8413e501b83923e72737c02f1cdd4066124827ca02f016c80ac03f01ba01ea809c2490436005c7c24e5f805e013438ece5f00e50d7634f871c86170f5c1ae830aa023010c71d47778eee0c12807c3931395286e1e98a1aa01b09fc7624f6b9ed60c127fbcff7032d402e1c98ff8a0130e4c3b98e491ebd401e26c804d036e0682802cf511cd939be25e8e6ea00712f40cb4f6d9eda0c127ffce490e120c123c0cfc71eda1e027fcc05309ba0c72345c68b0e463d7a7fac4a104353fbe13f82c29fdb025c29283509fcf15d410e4fe58aea16727efc25d04311ad635a80f69fbb1084352c7490e151a6e352869a9f2b18047ca8f7c9fb319b416c4fd59e7e189a1e7c2f9079d3f4602e83269f8319cc23a84848533184409d82989e83199c2fe8f40964713045914f1f80ce3c7a7dbcf6b09f53d3e02981a09d5b13947c24ca98de60a12650c22704722d2262bc0810a2e3f9a611c4e30651305e3bc85308d671acc07b4005800a0c325edc6770bde2f6632d85629657170c20f46878c0e111a185c43113ed00a6292834e801312dc34980079e9e065a002c043008200a4007800d001612d424c84cf06161334003800507c200243438bcd1c822d0a361c3731fb11a1e005800d001e00a400283e100121a1c3618c3495ef078c74746c387c212d40de8497032e1b2434484950d86124434246c3837a065c36387150d9a1a74364868915ee305c19583f90d961b5c39980e3078610bc1a7833318451a1e005800d001e00a400283e1001212d40de81970d9a1a747e042f186e60354054400981c6126425a82f1001113f604083670145001624c84b5000a330c6628b5b16562f82002c2f1000a1b0a1e0c111030d001624c8497096a12541e084fd000a12d40de81970d9a1a9c343868d800639b2343c1bd032e1b3434e8fdc800b331c6548567037a39bc1a7834d0d8e1b3421783910e2a1ccc34e8f9119420cac1fc83c301aa001403844fd8d0e331c346848f0a36315c27e8b27844e31a227ece6f0d921a24363892f037a13f4369823d043513f666381bd09fa31242e28c7d0492087c0e481ac8d1b39bc3638e490ace020417886c509ae3284194839106b60cea343c0810d19) (ReplayFast.packedGroup 6 0x26fc4de843b08fe109c848515381020ce257bcaa500763ac459843bf80760f7c1818e8908f211ec07183be957339243b98332863739047378e630366297455c8aad06362bda8a8c67d0901453e33e87aea29b11f48a6431b88fa11ec023805d06362bea8a6d04f229715c41d8513788fa44da8a4c36b1661397e0d88e5e9ef310f41e683c90b6a3de2038c02b00e1451e3678e6ea28b11ac75a51438b22164c813514185a216cc3304029812e00a22dcc0670b7114062818501096544fe71581aca27b08e41138c5e8b7313bc19444178b72105a89dc49f092e142a89cc57904313cbe797858d0b12275a449d1391102162c44951398b1a162443f45778af615dc33049f993f616244fc5137a09e15c41d7513589ca06aa37bc2070ded15c6395870c8adf15c42b78660a1a3063433590d105bd16be35c86ff05ad16b62d785ad096544ce08082790231042e2de8429021544c613c87aa9cab13f472a8f5ea25b130c7a94ac3803e0d3a532ca6506da2b0a892cd33044e364a3c0c3790f01448e0218e7e936b0c944da911d89d61982848d04b0a09253e848894e9f5f3ebc892494f929616344a7412ba24607d409546e9831e07c2095c4731d6a04aa0b4c011003201ea095d123017611cc7b1912d085a10a42438ec70ca23b6c0b48163207a3acc0e8817d026204b409581f107163c7c1d18351094e08742cc850d083640cc374811302ae06f488a4ce59e92097a374c50d0b3240cc08a804100f6016c12b89130dd224fc8488d39044a31fa374c50d19ca44bc898911d13ae19943745115a22a2502898c4f5223944be4f684f513d544b62398482a257125471d511d93d227544ee841d2239448e05d8473224605a40b18eb31e3a0bcc7d1849d062544a60c682dca24f126471d51239ec6448c1015125934a0a7c4c55123817611cc15e8168a24311541dc8e0ea23f040408a511d9342277445f8fb313d517360c685cca23715cc1e350fda1fa37d288cc9c711720eac4ea511780f6015c02e83a2a22b24e449f889f1f66249a872c32b00c20e82832c05d00f51ba63748455117a279449d899f13c606342c3827521c91ba64d289eb118625044f689e1031a09d427a85a506cb419416f416d8a420d220b5c16d02d61ba2122c7010dfa1bac3788365048941b632b864d0ac5042e0858f7b1cae25d48364ee9857e3ba2889c5030a02180a888c10104bd443e216910d8cf21222885c4e30a11233e15188ce9263247c46982a1124d2476468893105522472485c2a3121541a64e189971266270447a84f52215414e26090529c83130c828497589de41a24b3c0351c81245e48b897512ce269a4bac26904ea25d2885c18b0b99259e136896699c71eac4894c219b1e06cc6714bfb86e60d645fd4c0998123082884d10906d60dcc5fc51099aee0db46014d6d86b235b26cac1b319d5339667281b31b29441e26f84cd0a1144160c881d6924306fc36ac6d50e01235646a8921054224a2881c88511120ee443e4dd78a3a0d22610cc2106b60db46eb4c2198260d54610510199ea06cc6e3503980ba40e22a8c4df0aa10f463cf8cfb07d60f4465a505789ce0e6482b50ff80b638a2605c3e1181543f670983df198943ee6e481b319ed43e66fa81b31a0126164c28983074e262287bc8f711fe0e9c47a44e989d2069a2aec55d1d05245e4a1892904d6245a5b5d0f7037206bc5b550f7971a06c46744c0986b20dcc1b58c089da30dcc1ac8c1a97933abc7688e3c8f071e0c68781b117911e0e0de81b316d515763c1855c9fe302147f850f587da2d3a879c1b117d943c60dc81b119d52cd659a81b3167d43be0d88c40a1db246c08a50eb98de31fc1ee8c749b1b12f47114b69a1d636340dd81af16d136366c68b8aa1d706e40de81b119cd2ed61aa836b176937ce25e84c3099237ca714c4e91d1d36360d98b629adf35bc1fa83df1b1935be6bc83e11add2e8e02980851c512dce5b98b4f16aa0f745af4b7396e60fd41ef8bc096e72eb41f08ba296c32dcc0d98b60a1d343a45cc81b316c943a60d881bd19e5439e38f833a8187062c2d282750185439627a85cca1c72e1c0d88ce2a1b70a8486d40238046064c77a813ca1c306f40d88cce80eb1dac01880749a07013c0268d02a19f15fc86750df80722d3a7a9c51900fe3d4c05150dd9b4a045286dc12115154366601835b1b09173633585cd05bd435e07483c8995f32bc1ee8c989d0719b416f4dd389923cea121c5a704851576336855c9b6719b42ae87831dbd36960c080de880316942004995932a0da41ab8d9e932b36cc1aa8da4921b02d41c444358bfa048c22e843491cf243415182af11cd243648682a1132932a632886f98852122237bc2a51d061bdc28746e98dd24112325c2c70b4e099c103864b0dde1be41bbd04506cb05c4142436386c6374c1b2837b06ee375a4bcc2a712f11e56238838e8b9b1e542e641a380a6068a374cca90dd123ce15282a711e543566ad8d6906be357a869c03f01793ece2c48663031a09c47d990d18f2a3e3a697cc6d044a34ba867c0ef079943362358636a193004400f80bc9fd3002c7f450618cbe196c12f818721924182865c2a512ed432632f908381ce420a863cd9918020de46ba50c58cd60b6a861c5291c414306273832ca15315d410d5067818e0e7a061c66b20cd)) (q (ReplayFast.packedGroup 6 0x124a352c31514c1119e1e98a9487630c0c19f8559097211f41d885c308ce0ebc394872f0eea1dbc27b861f891e14ba233c33f06060f1452e835314fd0ec619f83c506722b841d8836f06e62c5c18a8a6c87630cfc1e28ae106720ec4181833f097213fa20fc61b0a610f162ac836b226d0ef623c847b070210e44fe433f86060f1419f8aeb0d4a12e45758353083e2c6c18087090e2a1ccc58a83bd15f22c3c202846708d22812233c47908f6285a1d8c313149d0cfe30f8a7508ce0cfc58d83c506a60ce4181847d08f60c4c52c80d507621c9c38a87331f720ef457c8af7161d187e19c901088cf0ce4233901114e9119e19c831314b20f141a9830308fa03541d887271c92119c582837d15f62c8219fc3c506a60ce4181847d067e0f94590838306fa29d458284670e421ca454f83b0867f0f141a98339060611f458387470e96392439583b1153e29d41bf8b05067e187a54fc0d50626296254cca9907da2c5a54dc3e507e62a5a546c72b0e310f161e28a7f86720c321e2c303097211e423d8aeb14fe0db401b841f15362bbc1828b1b160a2c3c38483c50e2a2c8458a843915f210144fe4a7f95d60c0c25c8a7f007a2bba53fca8d160a0d544dd86a587ea2a7a1e2c4b9083e11e422883ef06021a9453f83c513ed2a365878a7509722a34228836907de107c1808a7f0d4a129c1e28e86951b2c3c5908439151a2a7a54dc0371ffe119a19fc47d08f2021428d833e94f319cc244457189a629e2212cab9084912061bf8f3c86730ce41818a9b090212d45698b1f0ae23cf456944ff837a156423e83af0e521cbc3ba876f09fe13ec2c4848f0a552bf623e8359084a0ebc39bc7290e411cb62ac847d06de186c1d787290eea14c22b8c55908fa0d4c1c1837f075e1c9c396872f1c921d6c3b7842515fe06f42b883be89030ce41818a9b0e6e1204578c41b1839292e33b856289032a6c181841b06722c7c2ac8ad31e7a11f423c838306fe272c4f1844d09011cde39b8239152d1cde58f855915a6125423e8f3d06a60e0c1bf83af0e4e1c547248b15084a292c5788aff1fb61cdc2028afc963f2b4c23e8479153e3cf41c18b2107e6274c7b989c6960f11ec5954afb87e62a7a569cad314c308e45304ad580824192569c4b5160e2b4623e855906e60ebc394872f0eea1dbc2978531091e162427b4a9b86720c0c2668a9a956b1dcc7264a9b84722a6a556c3c315bd2a0e23f856286730ce452e830294ff1c2438587150e522c5453f8b21161e2be41b483ef163610141e38a0588fa11ec35283850682281253fc47d06d615641d746a588f627d220fc47b07d2170c18086a5083d15c62c584fe88cf11f423c915286730c0c53f857108ce0ce411c8a388673114438587290e12392425a847d00622bbc19c836b0762035411b8a828673125c23e847915a2453406a8a75155a0ce4042861f83a62ad22b8c4b50ae200c43b58aef1d622b422b8ca59007a3ac2233c70f0eb6119c52c8a5306d60fbc1df446788ce0fbc1fa8a9888cf1c3c3ad84b508ce0dac1df857101aa08dc53781d515a5119e25a803115de11e45688b21229a119c06a861f14ea075456a4a8d87ea2a2253fca7f06052a2623c89d294ff2c1c1b58a7f0e12413a53fc73314fe0f741de43bf88f20efa53fcb0706d62bec24c91370aa608dc5448a7f15052a2611c8a94950708e453081d5151929fe11b82390466089c5468a891506044c17080ef043a2a5c101827f03920fa47628a7e960f08e454f4ad186d22b42577c3dd15dd2bee0688afb07de0f74583836b22992c1e06884b508fa00f4568914b06092b461b6835515a12bee06884b50ae20db41b4836b06aa00f45688aef860e3a241de4ad1892e2ab65908a75160a25ec58743bd88f211ec2b383bc8ae311f41d88571060129e62148fda94bb08e454843c38ace11e423d83c301c62a42519c05b208d1cde23c847b0ace0f645198737077928ce23c861b07b2119a3cec08d004d0efe30d846686070c0c1df914915dd0efe181835316620dcc79e8a788637037405e430386062b441188aa48633021c04683a086070c0c5778aa508fa11e418d8a5d06322cb41df87270e6239243548aad14f20354519879d22a62c1a3cec37d164a1e745984aad96621094583837f146706f4499442588fa11e428b8336877f0c641df8b2c863311f418c871b0e321d343958425075e154c286431986062bbc266847d08f60c642a983af0e5a1d342128f070a162ab42718e7d15f5109623d85c10bda109458f4319863214242718afa86370c0c577831b1f762cb218dca330e4e1c5439487750e5a1d3439886cf06062bbc0208aa508f62cc42ac84b702262c7c21083e71c763da4592849507060c6c53c4b1588fa11ec7f04a3388fa0ebc2a983bf165a1c1e887850c877f11f48aa83ae86072a9401d847d077e2c7c18184b5060a1c2c39483af0aa61c1c5968ca104622b42383caa5077e2c7c18184b504622b4479d81bd022629721dfcaa508f60fac7ee870686072a941df8b15007611f45198b2507e20c0c384870b0e2a1ca41d7855321222cb48aac5591661424623d831915f62bde20289d094672a941df8b15146611f423c847b15ee1c2438587150e520ebc2a98b310ab22cb4848831915f6101423489da863311f423d831909a61422848c47908f6) (ReplayFast.packedGroup 6 0xdac2b646f581da42c47ab46efa27a350c1128c9e898b130425d84c51c451bb67b680008dd33b44616835b1c0d1b8e252849d0a0d1b660c886e884b716cc12d46b3899a3a62358cf5702c11abe04d81d6842308441128a8e8c97130c53d8e408c4b136427d456d86da0da461845558bc23a9226ac10105a21352299c10105a216f426ac66104be0a44816448b8a3214ca210cf511f8d0dde03f868286eb13942844283872624d2122c70d0dae398a0d0c0d51f8505d60ec8bc882e71dac38986a91cd505ae1aa90e7209d049e0938c6b07ba318a093c3f507be353207cc37f008602f207bc07f01ee123424581a1038903de0cb80f70d8e123c72181c481ef0dd40cb405584ce081c2d385ff0cc61624122837702d61b8c3c7879b0f1640a436c85c90c4e189401c841b07ce12dc22880f90dea3e7c142828302e605c40ba8125024e1464822864b0dda1bbc2aa84d50d6606f40d980f70d5e1ac43a484210e2e1b14341856d07f6015238bd025183a210a359c039032e1acc36640f98b1217fc331820704ce0ddc3cd862708a2169c3c786d9083608f42e086eb208a03e4812827d023105ae133820702d50dde37386f106ed1be6098846d02c91a9622a87988d1f115c7b7450f88ae143c79887988c931d443a1454d85a61534330461f89c60c9209cd10f0b3104d609c81348b8b00fc3ce45838262058a2aec429020604621d8c6271e7e43120b7c3b102de13fe33c86730b310ec624383b10df211e423d846b13b511f63d0879121350ec60b783b1084b17042cc441784d6429a14bc13b0c220a5a1e2c27b05cd0ede3d282dd8e0a0b721d8c6f908490d162718fda867f00fc1c44339893a12bc2ca432d899e0c32181c4cb0b2905be1d884890762120c1d883b7067219cc33e8ea9065a192423e816f08d211b418189ab1416281c48289ef0a520d12181c3b708d20ce4339867d0cf20c0c23e833f082e0f14294858b14290f1623e83030cf219cc19c867d082e0ec4754832d078a26bc50a89450c9205bc13a855c878b11f418186790ce60ce41db8469067e19f420b846d07623aa419683c4882f284c2c38a10878b192423e816f0b0e14a44d68907068b0abc6d9433986720ec41db83c50c9e17441a2867d0cf2141420b4345894212941908344882f0ce433e83b71ee619cc181832d07620f143288679082e2ca420cc9d91daa26ea20bc419073a0c841868505082d0f161db83b1060611f423d83c509fe194433c867d0ce628345148a251ee627fc1d6852911963ae42418439161e286c58d44ff876212221e2c3b109120c0c2c1858709fe0edc1d8847d08f619f43398a0f1ee628041e284191d71160e23d89d089ff0ec43288488878b17042c383c5075a289a233c27b0405106654d8a99087210641f683e1161510662338a96826b04d4013441788322c621a2d027073a0e8c1a28181082e12ca249c50b0ac5113e7ad82da889b2b0c25943b788f20c0c1d884890cf219cc1db441987d22b9a205c39d073e196c0c08418877b04ec22743b1a21e10a423d83b1077a11ac4e8844d0606161c205444d88f6277a205c47b13c10ec6214847908f6276c1d8840b089a121a205c4290815107e2a283a0876310a423d89d107620c0c23d841f084b11ec88789de883f161c243867313c1102e23e847b13910efe06383a287630c0c23c847b08520ec42348471142e288c2c3910f14410ec6214847908f6276c214847d08f6272421483b108720ce418683bf060610fc23f846b081610362a290aa881711ec1d181850cc2175c4e889e10b0e277a1e2c8cd0b0e232a1dfc32d060611ec5868ae707ba27421d8c3bf088210fc21c8429065a0ce4181847f061a0f141cd83990816418c7ed8187145a0ec40188a2a8817138c2758a310cc10f1619289b509c628c21dfc429077b11e423d89da876f274c4f3858713c90ec62628aef145d0cfe4f9858713e10cb618184f1067e15641e283b1083e0efc2498a2d077a0d4c1ac837315ba299c04683c315be0edc196840b081a148428e847f0cc110362068a2d20b23a1c1cd8441030d0cb656e808d07862b7c1969059073211ec23f856315220f8450c432d893e14742128345065a11b47f4442588f211ec5418a1e8787101421c904d094e0f1a1dbc3c50ab2034423e83c30e6a1ca41db43bd89260efc20f83b106060cfc1e284ff14ce109456e85830e4e1ccc55684050779160e2ac847d075d13fe249841f07620c0c19f83c50ab212e423e83af0e621ca439786a90eea1dbc27f8a451d5e2ac430f8685036e2aa42b8c1e312e913fe25c8571022613dc2e28ac489270efc19f830306720c4c18a830d06a6124c25c8ad0892712e427f8a34877f0cfc19c84930b06124c1df833f060612e419c831309fe294a1dfc33f060612e427f833906060efc1f9831314710efe181833f0ab2186c1df875b182d124e19f83c515c60c0c396833e883f0cfc1e2855908fa124c20f8ae315b60dbc58a8a8d075d107e19f855909260c0c19c847d0b060ebc39387290e2a1dd458a841f15e5160e1a9836f06e6391c0218a6e89270c0c19f83c509720ce42498adb15a21a92249c33f0ab22bf418183c509720ce423e82ed09ae2c5438d87190e2a1c5c347872b0ed20ebc27b837309261a94556449389721a9456e8a67087225ec54485110b06)))) (q (q (ReplayFast.packedGroup 6 0x1a3c3c290a30df61f643cc840b0fbd1a3e17a82f70a6e14ec1ce87d886370e1476387c310b60bcc17b868f10721efc60483850c0211e4163831b0d711efe010801310f11ae633482f505f220143c285a50b4e28bc432468f90b619a41c28ec70f86180401082f300260bdc15086b9017a30243df868f22511ae615087c30c021ae4771868f8e060c6e37d831b0d1d1ae617a82f720ce0a840c584510f86216c516809b1e961adc35c874f0dfe3cdc3cc90c504d620523e1ca5311120e1443382f505ee1f0c83383a710e51f0e43383ad0f850e1617982f70709294e17982f714a60e16238838494a73b1c01082f300260bdc529886694df0ee484548178b4a169c40b488385ea0be42d285a7110527ce1fa8ca493df31341138c588403080441c487186a61c9e010801305ee07ec05e8726902b0bd417c8815161221c23fcc2f505f21fe458487e6908b0bd417c85a50b4e2112441c8831612207243fc2af0e8521e60fd80bc8f8b05ec08c4485890a214420e910f10b5121620d848510a51c7e1ea83eb1b411a0e7f191288ba317f43338626891b06247c1448585ea0be458e42598b6609621b0c39313fe1c7c7af431b8d0e21542388e3286170bcc17b830b06360d843418485091a3792242c0b3089212143e18fc108b21f12242c4491f82114c81284851072193c33c85d110fe22047d988788d070c2c17982f70d0608d464b8ca706be32ea341c3610636057c341830a86c30c2c17982f706c10cd611b823519790c6e18582f305ee0d841a983350042004c18d47ef93e635c2341c2f305ee27bc6d143bb83fa20e21b0c361077637441b38c0c86171a0c3f78a7514de1f5c256849b05e60bdc17c88630b3a03cc3438635196e325c656830b194d29be1608a6f14eb298c4314a6f895a126c2ce47ef895a126c77f859d14c62142341c2f30d06368c827870d0dae1fbc408cdc3047232223f7c4ad0936167417b8db105e6368c30a8a771b811a0e11a8237045612b4012849b206a31dc65e859b096309e410d448d86aa38121ddc35f077510c601784c314f6065a1ddc37918350cd61798335174a0eec3f782f3037a12c46f343bb85e612b4012821b1a82089464b4335866a00f41dd86830862088411382230fde06f40d884b105e636fc6c78d0905c207540e88f11107230ac70c8d2503b2123417a82f91612214c13c90d110b51a0e01e833507761fbc0de81b9036212c46c782491a1112c624d84a30a12142c0fb8f11108510c624d84a3086206f40d88d4f19ae14240fb8f1088630bd42588d44877712b401282f504360eec6a28431096339cc17b8d490d3e1c4c1aa904e886306c42588cd6877712b4012821b1022126c17b82f90446089410388291216329c6448cad086229bc65b4335895a009424d82f705f22ee45d983351022086c5cb8b7d044e081c5e28829086229bc5e1433594ea2e1c264803d066a2df41128b56866b0bd417c8b0910a60bdc5d98bb9175e12b401282e9049208745b3827f00a620a41dd83b9060e1c2438a8683066a3fe253ac2f9177212b401282f504422df410d821d161209fc429882907722142537c6350b39201629e853b100a0e944304a6d898214bc6c4876a94cf195432685f2834713740d14a6385e60be467d8deb14c332f41ef8e0c94bb195431c43d188360f4252cc473070f02ec1c3485582062152529cc09149f07fc05e4a4585ea0bdc51547bb83ea1eea343c46b0d0d28e646688ca946b09440d5485585ea0be4214841290530bdc17c8829077a2152518c1bd21e528be5848812945b0bdc39347bb83e61eea422c7cd16121f7a343c2f705f21a1a3ddc1f70f750546079858d02a120f623684488f770e9441e884507561eea1d2c54f05ea0bdc06683a4889304c4224445388be114c4464a2b8a8a0e7240bc817161221e2514cfe70f5a03ac7274a278bfa3a7433185870e9e4282512cf3d02c5288e6bc8231193d288664782391b95287e11b88ca943719842218906943331ec6ba83df1b15285e2148c1c942b0ae468344eb820209dc12e84eb0b7a3f6a509c19b19cd284648f80551281283e2148ea8941b151481c4a0ba16e42524c9c4c91415242e65e822718c923be119822b1b852396477890b11ca0abc4c9490b8542242a293c08f0122149a505c03d14c526061588980940b19d46964a03993e0f9464c4a01940232ec1f48cc694030fac1fa8e1c93ff0db401b83048b630dac1ac8dd4882b16c420a49fd99360fb46fa49f98b863402051c081014527ce1b58d9093e300dc25d84d91f6d27be1aa8db0891b00dc03f80a30d421aa47218713038a123418249af8a8a4302002c005061d10ae08185b1085610524d6c5bd211926ae21c90ce92f70a9c1038f7d1f2e3aea4a2c521087e0d3a483c5770799241625084990a0905b621f816c91bf10e41e648cd844e08dc11c8c5c9197232c11282351a7d232e648822318d5210e2d991308f4b10742e7479d85423b8a3c5c1210552054a1e2c67b07891dbe0de8e768eb723a447988de8ea3026c184474b8af2087a3a4c1e91d1d1d1e28b8e748e87199c091845d15151cd62288eb480ab0a9c02a473388760f1a397cd6f21d51cb62a58fda8e371c6c61a836b18291cae4fc858d14051c9e1798c088e430dc41b78c128e370db41b98df68e2f196c87f825c8adb) (q (ReplayFast.packedGroup 6 0x3a0a251c4a3100515ae23483508947128c0fb884d0f7a0eac42b453f831e12b65188b34895312740c784a50f062dac2f68506894703342a786d8889316ac224449b8366301a242c469090d11f677f90c888eb064c0c882bb1de911ce22e85d088bf02ec88244538326232a14dccf703622e7209dc13b0535111e24e84af0b39102e13d8598877b151c38b40e38cb619442f7403b8076038c35a8306877733ec3cf83d114c10e96020807a870f199c7ea82d8870b07540b24337817a00fc7d243318026183430785008537064c0c8861105350c6e0c581890f710c2e864910485ff060408c42fd855a0aac4844013890a0c2c216801285f343bc5b942f7885a44ca17ac5ab14dd0bce392833685d30b140918690847f16cc12e4201856a0b9a072c58b04e24342012c2770cea0adc173401380260e1417440218b4e099c84d401b8772100c0b886dc80272144010885b10be198c17a80e5095a126c2ca82f91bfa00941c98b110026006c17b88551052213c3ea8853073a169429b909e81cb039442d401384020094256849b0b2a0bd417b82f905e608fc2438651073a004c1c98dfd07ae37fa009c0130036218476d882c847f08fc179c47305d3004c425423f8026216c17982f70b0e0e1a100c4ad0936165442d82f305f200840728de28043006c0104025895a126c2ca82f305ee0be40128dcf1bb20f846494025895a126c2ca82f705d20be4100402190aa214c1dc88288027006c009842f1051004e01284ad0936004c2ca885b05ee0be4010823f05d208061008e0285d30bdc17c83dd13e508fe17982f71bb203962c3885e8043004c01280e5095a126c2ca8a4510b60bcc1aa83590042161c6fb420187be32aa010c88d066221da009c201145a11d407283530042004c52742019e8e0392094c60905763be2072c859145a039409482f505ee080483383a7109d08061a98021002611d405e4129804a216c256849b05e60bdc2ca81290b0e14a470583551bed04a6072835300360bd417b82f9106a0ef423b8a2d02be0e9c43b839d0cae074c7c440e5804a216c256849b0252165410080e510bd08061a9831b08be0eec3f2412985e60bdc1b18129035b075431e4129893612b42cd40e58b0e430a012c0e5148a21bc0ff802481cb21f417a82f7074e2012012c3a90f81006e42d82c7047e0e94331844700361f7440b883d10f61164072852910fa291443790a30a7e0092072c447074a006c11f87dd107a21ec22c881710b6198c2ff8201090a224c31187a10f22172c13987f4804b07dc404401b90b6080411f83a5088e171c23e883d04fe0094256821f08be161c24d85950036008425482e905e6128c17a82f705f204a422987bb039e06b42058e091c1e37c46ff8d531a5234342b580e505fa0bfc26e851b1745102e51682f305f2189a094c45f0b0e198c2ff82f305ea0bdc17c85a50b4e220c40c81290d0e3734205881488a7117c2c38663090a42643d08791213609ac40e885508a6206223ec45f0cc6121442287cd10e220e4135847d2131171e352864905ea0be45848447074a117c42d86630bfe08fc163883d0fbe11ec2e387650a6e0bd417b839d0d1e1f643f0853f03ee1f22352c64910b608fc41e88448d0f0d5478c874f0f360dac3114649888e0e9422f885b0b0e12b424d82010b2a0bcc17b86491c1237c41af8e208c930be41d2885b0b0e111c1a984ad093608042ca82f308ee28b4313c15f054e3bda2e3c5870cc617fc242878f0f363e3c84c862704c220e414e8eb688a7117c2ff82f305ee0be41dc86a51bc6380c3a7835f0f36188a223c85b074a198c2ff84ad093608042ca82c7090a0bd417c8649107a111c43188670b0e11e42298b0910ca169489083b90d4a38343a986fb08fe1e4435c87850b8e21a429b84f10ac5114e2298447888e192611f87d488a7216c1d280551025112653786490d49111e17982f714b10eee228844908a50e96100885e870f0e1c436423f8402217c17b82f9047e114422e846310f6111c3268486847f2144256849b040216542ff885b0cc60aa42c386270f361bc47cf87a10f2204fc13f82f305f23bdc16182d50f760e9417982f90e5e08147888f03188208fc13987e6874b0b543dd848514c60bcc17c82610226172c7c78b731e22169c87787f886370c6c232846111010c6e436846310c50806343820085bb169484e8798840319cc2438ec7070a1f0c42d8451063608041d288690fae0eec0c582a105ba215443243a5863611443e1860108f20b1c42d82f505ee0be439383a50f7619ac3df887510aa0cc479b888522061bec2d2901f1bf11efe0fb87278636114476387c305e60bdc3df880b0f9229144038f370eae1b0439388391e96026c60447bf8636114476383850f860b1c42d82f305ee21cc3f08845148a1f6429f90a30cd61efc41c4873840211443e1885b0e4e20e40c582a110aa214c16ec66b0f320b743ab4727870a3b1c39347bf8f7e3022100c31b08a20e143e1860108f20b1c42d887d10c6205c522886f1e6e1bec0fb88090a7e1e141d4866b04021f0218dc451070a1f0c42d82f505ee19a418d881710e614dc29d839d10dd205e42d82f505f2205a439c863058e0bd417b90a3100b21bc83383ad0f810c6e42d866908a20e1476387c30c0211e416382f505ee0be418d87d7108a) (ReplayFast.packedGroup 6 0x5de0c785df0baa007c130808b053a128c0c9819102ee07842238615058218b43ed8661040e03d429b8be719b60dcc6648e912259078600f87d10582111a0bbc27f0116007c09f82c30c5a198429b817701e620fa0bbc01f053a128c0c582d70e021bf437586df03c205dc103824088fb124c257849308f9096612c801104f2203a257c193031e08e41128cdc88fb064c0c7907e84b3007c00882e104fa096400f801105c2128c0ec8203031e064c080825f0c9e196c2b1849d094a142a132c225186d09660c78193003e075424980d103fe1b8c080825f0c9e096423e853f0f06130c01a8519095e064c24e818f06e63d4c34a86150d52165c3be86c319b2089c68842598022006608984888023124c0c9818f002209641328018802300442498193031e07fc37186230376088466c42598b960044249801f095e064c24e818f104209640fe82bf103e1b8c2cb84f519b2089c1398d9a84b3128c3da80111042007c249829d03b212bc0c9849d031e20341018275031a0b5c3358cd31d221c0432385370f22089c67585c90b2e13c42e340118326063c12c8011101d188e0c781930033334c1128c3a8023007c0ea84930326063c0c8801104ca334c6658be919d200d400c84a98d42390c311401986e61a52008c26501a20064008807b0951188e1038fc48953007c249818f03aa2fa406a8b628927007c25181d90c460b8431384a9040619f40c9849d031e129408088430926097a254c18f0326189c31184af093a07fc35a88430d22044c254859b10ae156481946918c4e063c0c9810104be192632784888927196c249463d836631ea313c4a30336203a311c4a3033617fe2e5880e8bf3075400f44ab89821ea223ec18f032243845b04473999606cc68f445f97d206cc600445382fe1982226c2af08e50d862608360884f15ec399435784ee447a07cc08d01f10c5625e89668617130c71f413b853e23ca011c18b2159007e00f8ec70275007e3e9830b003e07fc0fd8193032204ec77a87e90fd61ff43ce87030df619cc243848908a211ac3f987fb0f3210a43fb401f827619cc0c8849d003e063c882809b0d6a036406e831b090e12245b48023062a0c241e0431b8ce63d32185c13b032211f40eb4169844630e20a9c7231fe104ee0a9813b08a607fc313413b82a6117c3e9885d08a620dc229831b0276128c0ec820302a6117c185819103ae026c419835302d23c843a187030d5a109c3db80bf01ae188c28d8085067a38dc0e3430b88a620cc3f588010fd2109c3e3415382d204ec229830b06ae1fac40087e90ff619243f8845902a61f1c35287b3031a0d647c6435782d204ec42e845306ae209c151883686af21240c7835906aa33d42fc8da903663f3c6e3430b82760d5c22984a303b20c2c22682028617114c3f5819103fe0c2a1abc1690276114c25181d9032212ac10181d7016620cc2ff88010fd21fc43e3835702a517fe22984a303b2080c0c8830b83ae02cc419830a8bf318f45cd44ab83fe11360c881d7208243220b4c13b08a6128c0ec85f90bfe1fac3e886a5040605a422f9041002620ec257849d0956129422686908bff17fc009845310661a9425181d9095e127425584a50406117c35786ab02d21924348c49d031e0044723869103622ed45d046919a0a0dac67c45ff8d7217fc3f487cf0d22004c22984a303b212bc24e84ab031e1294101816908be41042268cf103622e5235cc01308a6128c0ec84af093a12ac25280110fc61a94101845f10d64104723844d1b3e0dac6db45ff8bfe1a460c886910fa51ad60ff849d094a14222ffc4530946076410187d3002605a42ff8667095e1274255818f094a117c820844d19e22e540d887fb0f661fc489484590e061bec79646afa0821132355c86b054620aa352c1910d2302cc0eb464990020a8c3f4463d831e3d9a2fcc85d08a604ec09f88330bf218f43f587e902a6119431387f08c7b0c2c313c4a303b2064457681d6861712740c784a503220c2c0eb80dd0a1243a22fcc453027e20cc2fc88251e421c0c37d86271e8e1d74418846903fe0c2a313c463105d17e622984270c4e18f42fc8463107d17e63f585f91e8d18f60c886ae8c4f114c0ff831a8bf304843c586b70e9e3c6442086bd0d5604fc251818f08d207fc3dc90c9017e035c0d88bea884f19f432481538cce04840c886af151504ee22984a30326064409d82950526189c2fc864d023e04bc31e88471002208c44587e304d2062c0cd8153084e192421b44278ea61d5c37587051f320b7c74188870cd6223c60e84271121054e251863d1002189c411819b08a6211c134819303220a4c09787e3023e09fc0eb809b0556054a324c451090d054e0c5818f03220b5c6668cf50e063b2426186bf1c862ad40a9463d83260644149812f08a618f432482ad0fa11a3e01b8fc68c930ac431ec453094618f4347819b0c9118f60c98191052604bc313813b101a206c31e87ca8d1f063c0c9868799aa089461e464983260644149812f02761fac3fd87c70c7b1abc3a146278326063c0c8829505261954842445383fa12bc24e83c50dc6165c31388010ffe16242294627893a12bc2cb8193031e287c46690fa8c47063c0c881b11999183e2348eb48b97064c0c78f028b8f19c42b145b399d206cc6cc44a3900607d42514595831a))) (q (q (ReplayFast.packedGroup 6 0x8d411b8c7e8fef0d4c3fb48cf86d60d546c2482d87c620b2400c8cf1002280a46ccc5307ea349a467cde51bd60fcc64b456b8ad60e22416c3e91059207e40f827104de250a40fc92904e6269a1edc3db103e378a466c3490696127c465c0151d1d22be1dd89368aff15fc84087ac8763198c1d848ab9ad20dac6ad48939ae235ec5fe8d9106c2360227ec4fd1ea23992448cb8306f22e32447c88f123a0abc1508924911f236446788d0827704ec4c045cb8b9604f2446c92712aa066c4b244b389663be2049c093039d1e962d287a4903b3bf440e8ddd07ad03a60748906911712cc753488985160862443c095069522167158e8e91070d645d04881851640aa43ec56f1ec918ee836863a90f706e40d78b6490f321e40dd81b9173121e66b381bd1701217e42f81bb035e33ca43bc3f507c23682223cb4d036230f216cc66b05b104ce099844690e3022c0d7887090eb1ee404a84468f830b3c3e048738ef61c448274871811606c451f486f9d422e0a436c1b9035e2d9a435c199034e21a60458eec90cf08441b6830890c340fc43048658bfa0e1a431c4e7104921864ba8f9b064916d62da89ac90bf337c0d98d668f831f043f147bd87960eea10fc29101d6087a013c2d10212009c0c380eb04bd04d609a87bc90bb0d5460f485b9e3a058a42cc4bb1ed613da41ec933107a256242bcce1036635d242ac1af1a21214e2a390fe895f12bc1984851859e061a427c6530cbe158a368c1b709b21b4436947e5897a1f92426c64f17b1212e1bf8e8c90930d6460f4847807a13640d987e6814b12f401780a48fcb06dc3f2449b89362faa422c4951e2502960de80a4908313240d8905a907f146c04283931582402a41ec19b12d520ee55e8c229073013c0268cee8e6f0d4c7e943b387263d7c39b83b2906f2fec86c4835834e069424a8ff2906713842df48318b6e3cca417c1830229173e33485ce905b2004660481b859e1984740881a905712bc2f748298c2241aa413c5771dcd2096032832a8c6738ac0d244178b4e105a317c62f0c65208e03283268fff1ffc63e41ab9dda06aa410c2510cc1041e6858106903f0fc41eb481d87ae0fd477e481b8c1a05da40cc3f5185d205e46488c711560154457481582ae40cc0528c608ff7127c3fd481388723fb2407c3df07ea30a2406c577101703a4773480997ae2f941ee8bdc8c6718cc3304807900e0fc41f98d78900f35cc1fa8d96900b0fbc63c480387ea0fcc6f2480187d60fb41f38df08b6f16ec2db81768a43148433047ff844a34da3feca011bd11fee25385be8bab17542ef86608a7714ec7ca47f98bb617ac33047f79c9630223fac4ed146919be337863a8a0306ac2808109030d1fce0ad81868fe3132c2ba8ef28fdb35ac11c8c6c8fd7135c3f347e9895e081a3f3c4bb1f6d1f9602684d915e91f8e08781868fc303640c347df80ae42223eeced70d2908fe7f38219020a08fa282c191023109ae45488c104d622c211fc23f04ba138428247db828e130c83b47d98986131c66340a3806a028a3ebc5170c951f564cc83ab13410a3634a83770d410a26144828d03ad1f4e2bc821a8fa31eac42184e10a151f3e2af90aa86a314841a84445888a114a3e6c8430f72142c27084d48acf178c80e42698336199c134892105bd12fe28b82ef097e159c7338e648f97142c89d904b059e073a198c2cf066219823e4c3931ca91f1e06d81868f87242c11c82251aa11f0609b87bf8266009a3dec095069d004e09880128f77041407847b985a204040c347b7818a061a3dac3bf222d0a1e14387ac8f67118c3d0430189920c023d4c17d1d2638d42a483a281df03bc2bf8f5882e700c41b6817287af1ea41eb8cb507de32521ebc3d707b2327a3d4ccaf198111be049818682cf04c423781668f43198c84b444f83160a842278f0e8b5f062c15585af004517ce25785f28677123c19d479f8ab2398a3cec4a1093214223c5c4dd0d891e16364868915b11d760f181d68e870e0c7e647338942166a396c23d20391c9e0d881968e4b00bc7c98e9b00e51c8e1bc8dd28deb451c3b846f180b63ab2039c02f009a06c403946e38bc629c47b243fb87f639f236cc1d103e11b0e10e825e86530c3c186800b092a0ca235ec46b090d006e3d186fb0f421d1400d46b984722c9a2dac9751ef5041e2da810708251ad611c8c5a8c47117431146b180221fca357c0110fd90cf619e8e491c711aae0c881168d4b132c2ce406580ca40da063c0c71d463ae4396839e8d2314040b146278196009a311c1230dba41e483d45b992ea18fc2dc45b588223dec2da821a8c0707dc7fd45f189861e9a2e5c6070c71171632d86510be100b6016807289cf139c88e401380261bd22d6c0130b8904d600981348a7f004c358450180263d5a259c013222512be00985ac8953004c8a144a380261402249c01321d911f6009902688eb004c786444780263e821bdc0131f4509660098f348483004c782420780263aaa0f0c0130c05042600981088323004c48d40278026009a0bbc0130965004600f849303aa004413082e104b208f423e827d0baa177c0bb84470116007c14e84a30326063c0c884750c5a18d43308c45189230e45e78c370a6e0dec25480350d2a081c748882482ef05dc0f0844708ea03cc41741e1888e007c23a82c10f9d) (ReplayFast.packedGroup 6 0x8dc3adc1bd03662db2313c1b3168904ee3ad88e9027503260648626853f0a7c4704adb932e0aac47a4ac3a22209f2431c901083a23ea33fc4270cfe218c21ec43d21ad2a6613c850c950708d411b8c9e9193271c1d588b8913322cc46482af113127e64fc8cfe947737541ad8c108523061c14888e68213042412f44c5898a131c25e8df49437230c4f583ab139d282e46183ad13d5259e4b38e8e93e3276447c845d13a507c60f88202852b0a648678295052615ec840421f9476087a450cbad03623402407c21b01fa045a10fc1a70c66087c3d84809a19e410c3d640e781ce086a3f3cf750b3e153a31dc1990116056c715815b1415164e4f8852e841f136410743dda1fa377c65883dd193502be057842d023902be2c981fd158602ba237c6710c7502be2c98b69015e1abc23785930fcd1e56404880f1816305233fc17d030a218a057c593153207f44898a1b0cfe02bc2c98795114119fe54181fd0cfd2a0e2c9811d083607f45b4811b127224fc4a088d3124e42ec49b4a1b8b262da2057c1d5015d22ae4a0890b127519fe88f8912815f02bc33f8593158520be475899f133a242c4d240af8b262da4057867f105e023453f8933124e19c454188aa905f233c49941e183c218e220bc927127e24544a088d3082e24da2c9c593023607fc0fe882f223e244c8848a6e905f07542b08a711eca164c2af81ff0d5e20bc237911f143529be4cb89bb116a270c07289bc913b3cbc38d459394e23bfc18181fd1ec6154c057859304e222722c9ceff03a209c453883030b2502be35780af0172124a50dce710fa638ba237c0b7015a124a047c08f08dd246e1928327093e2ba2453c2c314dd2276797891a8b273cbc4c88d6a8b23101c50d42418cee1abc2c885930482158a44acb5707ea2f1240cc81917bd201e44e8895055e229a402c80718de201463f489191222cda56bc51916452b4e048834e8fcf07fc2a991090fce227a4f8cd8906090916260824513fd22862a988a1218e12f45698ad7032d22860ff855311421f9e56d87e701aa2e0c4f88b628fcf2cdc5fc80310fce2fa256dcb8b01aa3002569c6cd0d921c4434484fb09b233844ff8be88fcf136460087e717f1246e6ce8d211af22e3c48d8c0495a335d40de8b82958b07dc4ba4ac3909a338a05ed0b7017920fe68d8d5f19be20fc6ae4ac1971e08e45a54abd8aee0f1a54ac00b065509c654a892704e224fa1a1c32b0c3e01841a183a09573439430f4ab58986398a296c52d032d233e4678d6d1aed2ac66e98d5a8a1f06242874aad913e24d41d5893c95532504785893a953f1ec44424a9b8cfa3c924bfc9931ab523be477897e8cff19fc1734a99909a1eaa133c93f04ce245254bc4e310492a56137827313452a4659b81bd180103a6074818681970e8c0658f22951f27bc63783ed1af121b643690e295171334780454f8a9e2a2a533ca6722812a3606a889e951703340f84a89897613046cc49ef87d20fac63f49b798f6366c1148d348a0f132c28349b39b3a08e463e49a99c563c8a103c5dd0ba6081a209ce570b3e104420984ed20e5081e103856f0d49263e5c4861b171925fe72e8d6291cf420c10e48e585323a1a154c88f11ca239c27a82a892f325e44d448f1853e0ab44c742a991e225fc15489b693232a244d282b111d520b61128d3a8bbf27bc11282391a3117562ef856f0ba910fe416880086a30e3c1c4843f06a1238e4d184f5134115964c888e30aca26ca544c2ad0556240a273c4e7065520a641481d1052d2a0e4a082af11a5188e1dc862285fb0bf44cd48e7911e239427a88e68e4306cc624822519b515b62b687209323264447147218e4237bc1b98c0e94ff158c3d790b894f72f541ad8c84935f26bc2b145d58c26175242ec36d10b923c647388f089cf3af42734a77805218fa53ac17b02c129be30181d694db05740c34549873e0efc2a48f7094c706bc6e945ef8cba194c2f74a1185a2420c7c0481d843a429481543db922a284449f43d7903a0f5c1f983da94c331ec1128d3491bf14841a44445a09a129c46f40e9888a03a2428d0a90aea039e07580e710a20862517c521069d260682f8a2f130129664d3904e94a742942b745218a3a1482527c35120764502522c439079128d628c87dc800f12f4003454d9fa23f6c2a58eb8849f153412781ee9463148c28f85d4943f00f450f4a2fa0be32fc1f88e1e945b42e44a2c9450cc116ee2dd8f268a13127c24b8508944f379c65c83f51c35287e01a803917ad280e0978092921324247fd49f380520a5c7fd49a79cd23fe2484c2971fd9204e1c48813071d15ae2b5838e91db24ac4a682af11ad238e4718909054623b24ccc933138613d44e049819bea0fcc6f649679d7a1ec24a1cdc319120fcc6de4929925208d41118c66925334f41128c8c924b345c1128c54866319dc198479f896e1e7a490c46321251b0e08086c281cb1074072401b88aa006a01dc3df00750ba60c582e892370de448d453f803e14fa401c3ed10052476261848a8f0300dc3c048898afa2222434c04320dd1ede16987b68d7b19cc35e421f8afa087a1e6c43906fa125c1a7801d09320f323d8c19910d10c5611c831488f711ec3d8468383121a0a174c47905d10546158815092371464536490b88ae289a287c2a50a1d03b60768f7891e7)) (q (ReplayFast.packedGroup 6 0x27a44f6895f13be27942d08452851f01e403b80db00221f040fd8313092e0a3a229c53d08a513fe13a882e88a70b14336909e85533bfc21e807900ee036c00887c103fe14340fd802709aa238c1548453029616044228f2709fe244c5088875121913fe0c582d70dfe1e2427f84570ba244ba27fc9e509ea278a0a5c3d7029611fc4b3445380f201dc06d80110f8207ec0138313092a3c9c161885e887b01e403b80db00221f040ff850d03f6009c411856506720b0c6b3433993ae09d44cd42959dfe10a412c80db021e01e403b81ff03f60a540b784ff087a0ce43e08475111e24ea21ec42901b61f8c0ff850d08a60f7421e898088a7036c0fd86af03fe1354214810f00f201dc3e08475111e114a27fc6b1129624ac48888d7128e2524476894d0f8219a40c5853d0b4a3b7c7d8892288a724fc4558938852b3bfc12c80db0fc601e403b81fb016a0c4c24b849d0f820a3e04982c303ad096605a81e5804e4372084c1bb03722ea2013c42d004d03661938325001644aa013c02703ca0cb4088811303f6096404d80d90156074c0ea810908520a3c08f830903fe1434130827d0b321ccc27f8aeb0d7a11442a48f1f0656005c09e8ef5049a28bc46789270f062b6c2d8835906d606f45d0428f822209640f2810903aa009c196809b0612074c0fd81f50226047c0ff850d04fa166427f8aeb14a61144315897d08a6094412689271dea43dc152898484b307ec0ff802703ca0cb42c0811304c2106c751825903ae392c604906884b32a4c575859883cb009c77f8598804f0a540fd802703fe1434088811301a2042406f82590182075c2f886730c72148c30481e48183044c088810903fe2acc0fd850d01a217c408980df018210a40888ea30f6e07fc28686bd057619cc1a5903307962074007830f18122c5a12cc1ff09aa0a544cc882303f6009c0898ea301be09640eb87f71c960c3424b876f03ca2644775828f0ce618e23b7c0f314f5096608980df018207fc55984290222163c75184d5052a07ec01387b703a209640ff899910461af4339834b01e63024187830d000a003c4be882717ba0dcc6594295852a3bfc0fd8990852b07fc77f850d052a282441184d501e63cbc6484295822607fc77f81fb0a1a034414a85f1a0662aa480c8f2f1a2217c4711429583a2044c05a84290222163c77f81fb04b307fc26a88230a1a0344161827f04b240640798295095a253c5f242959e5e0a5226ac8d3120213d447f429596be31647698cc684b3055c3b78c608213026c79e83090fc1009e0fa8b1f0afe2c640be817f2106064c08f81ff0a1a044408981fb203209f412688611d46026c05580b11e7a09640e981d5004e1344191829508a211fc26a81e108fa042409d8926852b07fc2868aeb07ae0a544118a0890c32c7c0fd827d049a406458c817d03fe044408984291e3a02ac0588f3d03a60754013891b10c211fc3398b1b052a265258fcb1f1643075451c4b1f82fa044c06f4b1b8a1a26644c089ba963305f408980b501bd2c5e1ee89ba927724e449d893f162e234a411c823126d2a060ff8eff15d611046048998924f43a449388d3150224f2467c92711a624dc2d7893a907f233c41f46b98d7235641128cc680d3132474f402780d2009a58bc90b12812c560cc808b223e3bc489f4733892a1cca2e5c2b70b9520860f588208a9b12f42ac8bcd1a0639e2075c57501d5009e8578026894b432c47541359fb6153424f84a502691d6606d87b88bf306bc67f44418882221a2c7cf1d1d0a1d620b2c5f904b105667c5815902ca05fc473415982b21ee410c44b98972163a588cea70a1928265048dc895df24f429489408b1f170c2c74aa9979608e45ad409986fa074404c4137926a24f44698aa9126504ce09b813292f3040408b47fb825a38d43fd8a2e81e3060407880c891e323c44bc4abb86d62d02441c88317552ac66248379179d041e7bd81069477161c86847d395de1f4a3dfc18d1d9a035a149c29315761efa50ecb4d037a3232504c239191928166e18db907c2322242ec85d1475220643c8ab08a07282446383ab143911ee281847a887f106c21f45ad9fd216b20dac64d03691e7e1b9879e8a0302cc50a42b7856e281211fc575047d12be0c7850088f719dc25742c9859211ea0dac6571101052e39783dd036a31020a4cb0f029605245e94b0f98da35940a38bf694ef29dc2a74b0987ba06f45b940eb843608640758edc8fdb2c2447987ec961b3c9c3d54b0b9d1e2da2584c231045608cc6484b0799560d6c5f24811a106085a19ac33510212c161d0839f0a960caa57fcb3304722d0a57ec05b07492bee0be8135073d23de44b88ff075623da1eac3d507da36ea2dbc5b704f917be16885ef04f92be67ac84a11f0903a6204840701d12bde13c859895eb03241d14af3990208e46d54aef859e085a576cd3b044a3202411c9d509ea275a2d6c6af1ce216b23acc75910452bae3398486842b00bc0364109842a0422415c3c7077519e633c882a928b11fc4a24ae9815a02dc35549638492258a573c1bd1ba5294e529859a95c7092451c45b78b6e2b0a14ac2fd02760a541eb410995760422570c17d02c12186168832510c226d481f8327094201841484adf849609341488453030d2386470823715bb2f2c0d88d1091d327b4158890091c3) (ReplayFast.packedGroup 6 0x29c21e43b39bb61432053c0a71aae0dcc1d940a788ea2dfc0de802f014e078c68c81d903ee07cc73786c71ab2390c28c844103862fd40ea8d3f0ab224b415183be88eb356405381f500b6078c68c81d900f62bf401f8d4317ea11661bc81c7a09e396c71e413b897a06f43c28e6e814f04ec6ab84bd031e004c4ba8d4703c22dfc79390ff1f6a125424f883104ee31ac6ac82030072154c51c81d103aa34645fa807f06e6398c3b9877b1c861a9c2e381c7014e09fc7df443d96422fd2209c1d11a31078625e81bd200104ee27281a71bb614347948b7f0abe15842a9818f09ca3c8c023845917ea3564261802f03aa07f40e98d3f1a32146421e8d43099a07840a781b91a7202d440d8413027511667948b7f07660dcc6ac43b39ab2130c22c8f230766011c69c81b908cb035473c44599ab207640f18bc91a310ece0098d59098611941d982e103a2080c68c8553200a398a1d9c09b03ae25d46a38f23002e002c0098d59031e11d4101855308b2242406a83b31a9511d62728277034d11967918017001625d427281a7031e020403f8d4b1a320744484845904ee080a22cc55f15e911060ec81e3088101ee009807a80e30354757869b00e1114e0ec84419c7a346221ec4c106d6164a04ac0950fc507c60e981f0882f193c52e417f82fe0582209c0bb016e391a208d0871055103e5418af288132dcc72f8c40877f130c296437b861a0c3c24a8a94868713341ba43399ea21a3a160c5e520910aa67e38f5109150a7e67b822719a9039e56f80e6852b126424a9012851f1abc2b084cd09c615dc0bb8521081e0cac1a18ff284db15642e442698faa22c212bc57502ed071e28c81c6842f104c7a48410839b132c2f1850a82cb19841269138829f00bc38e40fd938222d4078c3ab1371037e007801700f5036e02b80ce818b240c04c88f4818305f407840b584a2069a059c189013e053a058ce2b0fe90266232845911f901e6322909a80ef102440540138026060c03b811702320b441668011027e034413e80791f7a178c1848211149200dc43386ec80f3004c0c18119022e0b34008813f01a217bc7dd82110612219c01b80690dd901de03b80dd002204ac03b8f690026044c0ff910f016101de00880b31d0a004e00981ff0e0d004e06080dd018201dc00880790a7e031400983131ed212741bd869101b61f8c04c85048027030406d8077002201e429f850103ea07ec1608139018a03040ff8013023217d407e8101042e3ed448986ef0f8627bc05a4013818201e403b8011021e1f8c536837b00260f5c35840c58182004408680db030e1abc1bd40c1802202cc06080df1b4a3cac214858e818300440598da5022a004409580110a02059406f8f2b1e3a0314187830d001e125425a8499110a0874216801101be3c740b082c11c4e216c7958a9301a203040a5894f0a9a20520b2c0df1e5610b400880df1e3a0584160885b1e562a4c797871b0256004406f8f1d02c207fc42d8f2b1526266406040938ca2195c31c4011812600443298488826703f408c4093812600440ff910d0a19031e32285c8812707d404940b5926e275c4b6826d126e256c4118a1312d902ae12b85bb1e65024e04980112219024e0fd80930022059403c80ab018e037435780b50a09031e0088a790b3102d600881190202040c07e817b00d607fc05a8f69062612640738483013238ba05ac913016a085c3de81cd1f3a031a05ac9b7104644944f786ee8157036c0b2409383f60044886816501563da405a81f50626127424b801104fa09a40998093051e075a134c75902c902ae0b280dd0155031e49b899b12b623e441189d912da062c13440ab83f60a5400f81f502ca02ac13c829f02fa04cc40881d7147228c404940ab82ca07d40ff8295003e0434008827d01b6061c23a81330156435c0638a7915ee3cbc1dd88231b910a560fd8011221a0a5214fc165021a1f1a14ac16500220a543578133051d0a560b2875904f90596008811701fa03fc0b28da4851f29e416142598d4a18ac72941e59272107449f414b82ae06f481941379f4e03b458e4135904603cc26a40c7894a0aac14f40ab9cae15fc2da4027920a3d92008c02704b200440c18295015607fc06e842d016314341478acb14ca2662055c21101160b3c16680d11d0a075443884c90f4e290452b836b11a9004621681f5002203740088027016202ac0ea801f09250046214802703f6096409b81e51ed2043c03c807703fe143406d8011030e1f0423a90d7018e221c09a833912260aa423b814b090e21143278b0c8553009c0ff8259085201dc03c80c7110e04d40fd8f690a1a2a0442e881e826b3da42868e311376266450c40c7826a031c3da851d15f504de12c802703f6106c1548417004e096415481fb0852437403b8079021e036c0c3813503fe08f438b85ff0f8211d444783bf026d0aa621490dd00ee01e408780db030e04d47b481ff0a1a2bac2a484411502217449942959ed2045212cc02703ea096414a82a92062178404581af150e08e456742a983ea096414a802703fe14348184295885a07d412c82d1059a106c77f8416851f0b44166891284b310b40fd80b5004e07fc286825900ee01e408780db0fc610a477f829500221f0423a90d7087a0aa414783dd14322114793813b122613fc3d589a31202))))) (q (q (q (ReplayFast.packedGroup 6 0x146426c81bd086213bc03383591956023407c897503d212ba038c1f500e104ee09d8cc480e325d426c4007800e2d7c0388c9f0062331c75887130d9e13040e3819680e3071c663800716be07fc2a9807118b20c145f2802b0fb2065c36686cb0d4e1b5c178837301aa04fc298861503fa07444038c90860b163c038ccc70a32071c0038b5f0aa601c45f28373086101c60e38071198e14640038b5f0aa613642188305198901c66638519038e001c5af81ff0aa607dc5628ca3009e01c45f2813b086233141a9836f1e4614fc66041c7800e2d7c0e381b918fd071e0e38cc5000e2d7c14081b11895071e00381bd16bd001e1cb8085198a071c02d8c4b00ba328c00380470aa6331c0d984bd0c4a1da43b8876d0e2a1b3c36b875520a23994297839117ca32ac288884a838f0e9465181c7000d0e960ff8397075e0e9464f43af9ba6021466281b3158a312a1cbc3af072e327a1d7c3531ed10e5e0ff82fb000e328c1b68be5007e4192003cc9f007a021466284bd0aa60e5c0038ad8872f021466281bb18fe044c60e4377811a1abc01f85ad03221fca140c37703ee0a021bbccc706ee139457181a686ef02145af81d503a22f9462c84c3075e0dcc06a8eaf1f860ddc3504281954607ac0f18c59077e09fc1cb802d0502324466381d9010a2d7c0ea8bc917c90efe66383bf09ca2a640d343bf83c631641d78be506ea0a5459043af810a3b4c5af439784923ab482a80170e9617a42b08f0086ef390c13f808516be00ac28c81b1189613944b1802d12ea0cfc1058ca305da0dda1aac729075d0c161b7874319810bae02d807a838f010403d416b897a15641b98e450c9502167dd8c9f0aa23eec64f8cc702d6028401f8be5010a312c794857103b2071c62c40858332004c0b5834502060bac042839b20ae331c7dd8c9f099200f43578aa3060a374c38681af0dae31fc39c83550a9e0e5c588879d0db20a4451c43978a4a15840fc86030a6611ec13e435595460d542a985611cc6039c1df8c5886ab41c4101416b85d60e447dd8c9f099200f46518f751e520c144d38c4a810b0bac65583911f76327c1aa8c59010a146c0b54355998e0bac65583911f76327c28b81d317ca02040b542eb9f76327c264803d20ba328c1758cab06aa0e4c18287090e2a39248058ff1189628cc62c42eb9f76327c2a88fbb193e417465184c9007a0c1438487130e1a1c5435486d7198e15940898cbd0af2312c7fc83fb196a0bac6638c9f09922f941cb8c591cc60eac21e43979026392a175cfbb193e41746518565022632f401e84c9060a1c2438a8cc70af2312c73e83fd1ff20e5c1fd84dd0e1a1b5c175857f0b1f074c62c457f954a2a8428c891d1cc61b1433285fb0ece07543b18205147115e67dd8c9f007a132418287091c863ca402d90470de2076462c8e3d16422f922b2ccc71f76327c01e84c9060a1c24721856518963ca402d904703b2316471e901717c915965318c7e8aa30dac663454d897a397a2a4c559198d136662581b709b2331c37a86848a7f06640458fe900be018c3f9452d82fa38d4582433b9c921c54027839306760c72291c2d3059a147600982028a03004c06f44ff885e433a083c107079513564fd89f7131a25cc4bd89f488cf004c23344a58d5e0ae450a8efb016e064224ec013093a04bc1678a15016e394224ec42d08f31abc5748a1488ef2714156899688eb0d9c73280811f910f866f08df707c23272229c1bb10ad11060f3855081cf15e4073443d806a1a52004c1b30011108e28c8e671cc50d967fe8ac8814f0b1c053435b8776275a19fc003008e07140ec8e8e816b195432787b101690c46327824d0fa50a8647a89830542265a16ec66b04ea0d92053c60108f20b7201cc50d1e0e02ba016c02d007231aa016c0a719ba00b46ab84d9036612f46ac85591fed08561b680d5108102860099064805b31ac01680a116fe3eec6a183eb1aa2044c1188d388143029c66e81b1009a0d6c1a980a10622350a050c35b06a6029c66e804d036231ac2118d4b0142354c1c1833f17e90286635835b0846352c1a980a719ba01340d8803922462fd406a8081028e028435186990429108e1a980a719ba06c41bf847686b7114c0538cdd009a06c4188836b1ab10c462648a50805b31ac0538cdd0846352c0168b7f036201342208d43099a10f41888bf501aa0d6c209443d899a352c21e901117e910f61a980a719ba01340d8833f81aa104a016c423005a004c21e8ad5067e4192211c02d18d6029c23a8353093a2dfc009834515aa0fe44d68d4306021c3c3a682311a72044c6a884230b82407451c449d88ea0d4c63580a719ba06c42208d43099a389423bc37d17ea35646a980d50fb511d621e8b7f0882114e7e98d428883029c3928cdc887b00b40538cdd00263f3c1a290651a8626b401f8bf506da356421e81f71079104e01c80a30d461a64036402d814e33746a3805318d6104c5bf81b10059104e63584411ab2130c2a980391f76350c1b583070e1a1b5c51c8e63082511062208d4308a6351c7dd8b7f014e33740298c6b005b00b434c86c908ea130c6ac4475a0ea31aa229c0a719ba06c47dd8b7e8883004c6ac843d98d600e426483070e12390c0538cdd132606bc51c8d3903aa0b845fa820303a2114a1dfc1d11471029e6ac847516fe) (q (ReplayFast.packedGroup 6 0xf47588c8e820700f461e8c8f06d63ac40818c8d039b156442341038e12392461e82a9169a004c647834509c6417406f906502060e4401f8bd50e463d7c0d78c8518da415c1cd8291039a28e2148c08b05220c447618b1085530aa40358a1d05890b2e045887c85930fbc03842a980d60b140dc8447055231b2162cc8f06d6374a154c4e5039a139451c82491d5a069c00b829503ee07ac3e985e91e010a4e266910a81c30e4c64140c3987a320c2b88c50813b07ac79140819dfe276402881f700a23d1c23489d300a2027404080e11e8e114433e8553221e004c0b783530186158c29b88b90312266c4eb86630bfa0abc7908f430e061bf437f86fb0eca1e2478d84350b4612fc22640c381c202740288c1d0852106c8878eff0256004c2788293118e231445188b31132030a149d10f13ae014460e8429052616944e8429381c20624278809d00a2307420d893705ba266a141c54506e228aa070c12b11f102760fe8051813a07cc028409d825623e477f89d9013a3c844cd409d80a20d4c07089d5013a3dcc4e940e18dfe1e2438186fb0dfa443c009816f024617f422e8f19086a0cbc31f85030cc602744d88a07058a0abc22683950c521d942d184be813b004c464405180a20612040c2c50596255a028d10f1dfe04ac00989d912b623e44eb89d5059602fc29e81890cc623241d58f7313e2274c09185fd0506266c17482fd1dc621fc7a086830e061bf404e80e10df61b7c78c879300a20202141d10f13ae198c0b78a0f13a21694164876512da1e6c7b0829d1db1061600988b8830700d426182a882ff23940eb40b9803e074c05c82928117148c427830903060b440458a37046a08e408a8a410ace296a045c33902fe0bbc1b082d302fe133432f81850742022c41d8a688117061432f83a106c20b4c535808b03620a0a1b0c3610986022c0d8804d08c90d86169817f14e61cdc04581b1009a0ce40bf80d506c20df454e841316050d867e9817e8673194c24342ef86fa3f4a040c2ef01021a2a184cfbb02fd0b4e891817e83e3004c0f842cf86fa0f3210ac4c10672398a105c7dd04160a320bfc01302fe197c32985631601084625d89fe82ff0c241d287510cb20b3c32982d3042a14cc26582110bc6004c0eb88671ff60e240bf87cb1cb22902108c215074a0844520822b147d08461d287510422022c167865f030a0b4c0eb8ffb18120e8482e8a63159a0d941b08ac68a670e943f682150a66296c11c8a368a67194c00c42158422085404543a58ea2084416881d106120e9429985670026219c58085530a9614fc53e8231155d152e54e8231159914fe264808b0a32398c3258b230ef606bc3538a8701e61a3a299c0131602154c43382110ea20e940e885330a7e152628c83368a7f29f411c8ab68a672cbc11c8a9c859b3fac4d440c9808a44ec32e86550cb6193c0ff86af04fa05943dc85bd157a1eec06482a1981229ba0bfc2cd053a05fc150451f8c7a30ea27dcc3f022606c45a743c3880a0f0a049c0930b8d0f0e522801d078513e627a894089d721dc77b40ed802641940768e5089b32004401843f07e2385a25cc94307da0f9c6e244af913e0ea449a4491863e0fe4521406f81aa00ac34f86a90d1a01ba246c2ed0f15091e12386e088f71b7c3738604818f190406344459d8a1e0424686948883010417543fd8b8612e424884f887b301fc2608172879b0f34723800d001e1112064c09101920d32008c103216e00421dfc3530b623cf41b98848875f147c22040b18cba02c209bc429026d0a4632c8290867719cc19d43118cb60c4202fc05f0e910e9617d8a1e836b19640da42078996081a11fc4cb047d0e5e2c88826866f13042c9401180220cda148c57d05210dc62718ab886ab0eb41d489ca8677181c86643238bfa0ec2190c6690cca27b2189c3d916a905260a48b0f17fe051463c43058ab210c2174c9d313b2266c17488f88503443c0e3426b847237d20e3c54b073a0c8c24a8313038e40541c441c7892a152c75c839d06460c4c19084e309de18fc25081a5038e3024101868101be266427587d30b3640ca0e3c54b073a0c8c80a41a58cfa26ba042cea9040501c60428b5f198e01c464f836b038e09ac6624085998e01c464f836b098202146628559007a374c3bb8847037614646258c7f18b2016c0f181a503a22b8a135cdd3036206e4625828118fd071e0388ae7193d01c6038800706aa3284038808506aa0c14009833b06a62d7c5518c7f1e723bc473f804317ca035488784290f722a5c651804f038e09ac655837d1d690d560388013060a0d545f2874309050d560428a8d16bd0cee7e98070860b01c40428b5f099a001c0d88375189503464ee89bd0a522782038c07116be01046628cc70ab2034403d8cab000e01743ef900f194503460688be500e22d7c1bf8f6885e315641c9835906660d543ba40d1998e026c1828b07195600d466284bd0ab2315c27e900301a20bc2182c07116be0104663830519820df41874305998a01c45af8041060a06cc1758c4a860b33142ac8371097a390432586c9091e1a2427d42f180e22d7c66281b315fa312a038c071198d071e040802b01aa0cec34b4071998a01c45f2816b837a04ee737808d8d921a240b5407180e215246624071998a04ec651807100862a8c0e98cc718b2) (ReplayFast.packedGroup 6 0xe6c0e34061802a10a42168ec7025601840b185830ada05f41f289bb0b320f5a030c015090e19443278f4708523c7c2168ec70256004c070801700ca0184097813107ca03fc1d08e35094e17dc36183d7102e26ec1d689d481ff0054070806108520444243864f1d6a3c7c21683250942056456140e1802a10a409583270656127c296838480ef121c3268015085204ac08a8f391de203fc831903d207e127c2508b0500ee112c743408f9d82045a042c6af1df61aaa00ac085057a0b6c00a810d09061214009835d1cb20984236835b1d8e04ac60e8203019a0d2c8878c0905ed021616d801309060d740eb808f03963074042408f80260b6c241835d03ae005450a810d08da3b1c04781f703ce03842b2879d0c25038600982db09060d740eb8015021a285404781e303ce07cc236812b00520d6c76386af01c2134433c85b7219e0eec60489ba86bb00fc0ad8370802b0bfc16d8015202a120c08c817b02c215741ae810108da0f9415e84a5183a0a74241846d06b6443c29d8ebf07750d762418015023204042ae812b002630742368ea9160a080c01487e6802b1abc00580150a090d6e16d812b1ed10bde4e2899708ee26fc39589bb08aa219216dc4831f4a443c17b835b06ba11b42288ec7002625e416d4323875226f216dc2d51e5e244c16d841d13c222ec4ed818d055a0c8a16dc9e5118227b4156818d0cce0b6c79f85d085ef274417b8479130d0bde17b89d71d8e276423689d30bfa0d7400988b9031a0b5422882a304e23cbc1d842f786ba004c45c818d1d8e276424e82f7130e3eb44b6435ba21e11b42bf835d1d8e04ac0098f2f0b32383400283bb06b627644e88fb311710d762368ec706ba3aa408e8fa5022e0984080899b133a26944cf896505ea11242d5874112ee1e3c24e909b13450d76754835c8b1f0194193457f9e560f921aecfa5221e42f2165cf91009e0d72013c0270ce20b2a2bcc57900e215f6112802c8af3089c35a4313977601c41898b588a7725b44eb899b138e274c4ea89870b4e19ac29d457384922222140cfd11fb6127c1408f710736104a22fc57308bd114e42b84530bf115de0d781bb1a1d15ce0d781bb17d9022e5e781b317c10046045801081db022c076437781160dda04ac08b01290596045816481cf022c0734077811601da12cc08b04b115be04588208acf022c3fd456581162c42074c08b01d102f604580bc8aa3022c33f454b811625121cbc08b072d14fe0458abc8a6b022c3f9453381162a7a273c08b09cd081e04582068a47022c41345218116239a281c08b152d12fe0458a2e890b022c536446581161482226c08b1459111e04588de8887022c4454435811618ba20ac08b1049104e04587e28357022c0d5440181161fe21fec08b0c650fe604587e880cb022c03243ef8116241a1f4c08b0bcd0f0604583c087cb022c86b43cd811640aa1d2c08b0aed0e56045856e8713022c4da4371811639421b2c08b205d0d86045904a86bf022c761434581163a9a19cc08b1ca50c7e0458660830f022c0c3431783d643fa184c08b10190c0e33e848485fb271c45c83a913750ba602e901485bb29c418142c987e20b22169cee7011642942bb42d18b1601c2162c2210462319a154c23118bd0a461188c9a839f08cc038408f8116023c0e7428f862e1002050c0410141082e1f483eb00e107361fa8b5a81c3022c2ea8598819715147ba80ca8187040c64080c3191a133480880c3191a040c6408bd501c23eec5a640e18116030c646806b191e03847208447037231b429a81031902073464185b90d660a4c0d48f1f0bda0a3c20a41cd81aa323c0708e41037231b40358447006a040c64080c3191a13341058c51039a1f2464241cd89ca0734779420b809e0bb406a8c8f06e6038472081b918da01ac22380350a323b4c5e4820b04fe07644b18c5c839b022c27281e31dc23fec05a82490c1a28e47618e8a81c31b343538c8f1d5e31447368003098600d462b8c8501aa39e403581031902030c64684cd003e06e42238c6d1e0e0d0c2ec87cf0662180a061c0e1169a39bc27880e1143a323c0e68c8b06de156426186cb0d921b5c3448e630d26189406141cd89e2038450e8b4d191e073409d8bd4839b13c40708a1d191e15640e681031e7a32020e6c1031902323c1a9837d070632143eb8bd481c3040c6408013191e0734148837d070632145ea83330ee6392456a80e11ebd0a460818c8100260a440e68353191e130c0818c8119160aa45ea837f190a145c2ac82c500e2186c29587750d121de43bf82d11912044c3f642d187ca0ff2162c1031f7a3202154c1031902004c6478ad515fa320c0048c3c852306cc57e8c3c839b040c7b48c808207323c0e68c8d05222f54108870d0dae1e7c628870b0d1215641b582a9169a040c02d84c10e4614bc29881bb03c6123c30a8c6d1d1e3ed427b8495094209242e0859714710a460e68c8d191e15641b584c1209e1c3436b8e6303a63142131c4c106be29343af41cd991e0aa45a681031e52076402d904718a2116480b8bd4820730f46478103191a068e1b581cc820730f40818c8309ba014c14887090e2a24bc18f83f92016321416282a9169a044c63681af1e9e068c0ec823d04c63adc44642c599120fec64383cb147215cc88d86a51eca290c221866e8523))) (q (q (ReplayFast.packedGroup 6 0x1c3436b81a4838f31bc0d18c3a834b1e7c070403198de00c40ea81d117a6313c63e8379032103860e88c4e806331bc018806b034a154c05785610abe1abc63e84e501c20dac2888336834b132c63781d517a631f439181b106ea30ea0d0c4c30111064e1a98193000a31d41b78c79059e0d64639419386d631ba0c8c071098e15e40c8872f100a064c4d58c72832301c4637803d0af208143f683010e261c3435486d7123a186c22281908327163439784ff0679049603884c7040a2d2c09281a106e631f2092c07f00e2131c5a5817318de035401a8a85053a06c40de8c3b18f6064c63882ed009e31f428c83731cda3b4c7a9828d0d421aa42c286170c3204943be86c5050a398c29c84db0de604520c9cac5052506460ea8bd282a7291c1c981530e3105ee28d81bd06b20c120bcc88921660d920b7c5d308ca03820b2c20b11b1058e0968ac08007035426190511cf21b340018ae482c31abc259415f9e3e032a0aed0090665056e6ca8d9a82b3334c0d98d34820b0f241e7853f002e0414714825e827f07442a7410f821e1662097c02f21bd04b611881ce819f17843998554803b04fc2ba801d021e093406782bb0266087200ec159002604bc0ea8ec70aea41f431a83cb1c9e0aec2ba821d003a04b41c68363130622d44de88f5137e143c4dd4159819e395c15d87ac819f004c2ba82bb043a005c00e82bf20fa18c43168159019e0f020acc57505760874007813f20fa0dc488f413f85763f2a097c1d50c6a15d40c984cf0576087410c8a29001e00742cd8969025e0e2a098c7b11d1d04be318862d228212a4527412d8aea064c784903b099e11f2067c16503da080c2a280ce815b05bc056412b82de05e208ac16f0f0d043e318862d063d03fe21f880109b20b2465b40f1849221aa073c0e714710386265839502ed02260178726810f021c044841281a30d8428540c989822c4a04ac091012902d61238792815b08242fd8f7680ef40640f5834480cb2e341b98b3680bb0ce4013c0270b31011e06183d51409005625c80c2800f017400a842d1d8e166400a842d000e143400980150852011c03280df079101960958015008e3da4763842d0226019403b84c5027e3cbc03887ed1446057c1b4803b1c1d01de0958015008e10b40898429002602b45374065802a011c089812b1ed210a42168ec7002601dc53780651d6d02b615e8eb680ef04ac00a80471ed23b1c21685991139011e0038015085a1434023805d88da1be40ea8582808f005421480470796446c59080150852001c095805d1d8e10b403b804707ca004c0328ae0808f011c00a8ec7014f10b42cc406186aa03c44e0404780c204ac7638015085a10a402e800700ee004c35784c5016e02b42498191014e10645b98b0907ae397c0a7847f0a6a310402381e9016a38a431d84bf0739029e095801508520174763842d000e01dc09f84c51e5e03fc70a803b1bed01860958ec7002a10b4214805d000e01dc00980610f520584032c2bd0b323cbc38d8a6e80c3389c0958ec7002a10b4214805d000e01dc60489bb137a26fc1dc806500c101de79e830f061a0014713800d001e125c1a783c900c210640688065942a01944e089c5137e270c4c183210aae1154053406586e60d6460c4061984e38445df8e011bf606f406a83930595001e0958015085a01747a390410cfa01940fe842908363b1c0098007109a158c54d906d088e150c2a080770192018485a805f061e0a840af8f89222a3ebc8744061819219f400385630a822a6c03b8543025600542168f47109a3b1c0708869061e0c3450a800b001e075c24c8e2902ba1b0c1e0806081c3005407081110a6a12140eb40e1962a02ba064c67d000e158c2a081fd153601dc0959041002a10b402e8f4700ca21342238ec70026044c0878f69077a39641ae885301b628546048485122e260c41f899705462712003c12b002a10b402e8f47208219f403281fd1d8e004c7e982dd22760d2400380c90226043c1ae8f8b090a3024395881f11e235aa064c015085a44ec0958fd303ee01dc064815d02b6075a064c3c1059a02ba03bc1d103a6280c0b0400783ee05f4820812b002a10b402e867d00ca004c85a82cd06e23ce403b82b9002a10b476382dd085207f420d80131e5e44540038235053501de820812b002a10b47a3867d227610a42af8a711d8e0b747e981fd0c260c7c1b085bf049a03240af8a3880cb151451587af074644ec569406196d20f6a02ec015085201742818065034a00540708113025610a402e8415092a0c34030847f1d8e11b403284e7085a21142818f1f0aa2131403b82b5081224dc47090e880ef04ac763801508520184236847f00ee3c7c53b851c81ff3cbc03840e1802a10a403080e1030204ac140811481c30054214805d00c211fc763846d00ca139c2528f8a80bb005403084291e3e11b40958ec708fe01dc53b842d002605f409784e700ba03847b885670732125c1ab87cd157d03860bd801500c211fc2148ec708da04bc273805d022a0984095800b061e3c7c03b8a7702b605f42a8842d083e302428e8357081641c44cc83dd09a901de2c78325071204bc75e4061802a10a4095807700c20ca4512830f061a05f409681310016125c1a78b0480ef0054214842d025601dc087805d1fb63f4424f852d030e) (ReplayFast.packedGroup 6 0x284499809f000e234a050c28d0082004c1b880a11c3a443c040813703c90a161428936851b37dc146828513250a366fb871b1ba50a160388e1d03220f9c79e83831c410a062618d8c837306ec0dc8b3e84c72aec59d40c1885229e203bc249111201da022c0450181096e7da821d015509661128b7884af2f9c0d98bf2816f17145254085822e021405b8a74848f3dfc3d540b18162091a03ec07d11e504be01e812e849f19d42e54247849e14ca11fc5770b6508ce1c0837681570404055422f84b23d92074c0e9061108b610588188433056c10c83f508a508763e982550159056e0ad81bb10a9086600081bb035e311a10ac3c90e5d08467ed8f1f015d08260c08520840f24f444f83ad126508066598559196107e6102882882df161c0b741f5a0f23c820f6cf691fa619f454d85630a860c3c499800b1615079e2168fd3065a17d20e7c97904f9071e26782c083570acc75b41a79326069602e83eb0001068600082351ad1040e118822b020504c63168631035615bc0984193951e01720c8c7fd140232741f68df6831f04b42bc417b8a8e150c2a288cb217105de7918e290ac505ce0c6816f8cce0edc2e840ed95de24ca028c1fd04f900560b7811300820c3c7de80ed002a0142076c04102de044c1878fbd01da011c028cc1d00a105be7de87ec82933eec08e413b818608c469741258aea00742ce4115834e07e413e40c989c610145558325002e3b9c24c857b14e210341f440278bc23f4c2aa8eff1089007e43d81b904c221e40138221003e2de2013c1b904662e7200fc4e50996007c2ba8177004e1504855407d845e08b4038405d824a01740e8811480bb01746c784bd1a3a2ff401a80c9170e36442ac851906e6192c3bb8c21088235c202ec0c9170e01747dd8d7080bb0bec3f78d9101922e1c02e855303ee3ca403e81d31a3a00f42a4407d9b222ff401b807d03a2347406ecad7042a03cc000407d97fa00dc6c884c10d5e358c4ff8337046e088c38685111b2634cc36b81c70a61017675482fb0fde413c38686d70e12390c6c880130406076402e81d303aa34746b18519123a0a9c0e1405d80fa442c00982031eea076417d8d9117fa224c22c8d1d075e025c72581d106a2017447740c9824a04ec6c7806b01ba36445fe802b1ae2032403787128277364403e802f02d639bc5fe86cd0d961c4436b8eb1066635c47128d8081bb0374092c1d5022b358c073c2350001037606e8bfd1b222e1c03e800306ea21b206ec0e701ba2ff2073cd9101ce36041b38b870056154c06a84c309f9039e0ff8b8700fa035444f86af10da07dc2b0855f1e0e1394770816f14cd037603e9010804f13940c78207004d031630588870696375c2938186815b0c7c14583cc8133039c3f64089976e0e4c5d8407580ea031422e845b138901d64df809913cd00160448075065a001470a82391965029611a823700e10226202837a80eb0cb479e830d061e00147e98f69092a1264005832b080a01d404480a5167a02360468e40814b04ec614823917b902266128003177901d60078075037a2cf418a8b5480eb32c411c8e1280c7089403840318842398a004d0a902b100060188c6f001200048918bd2801331f40c98c7b18fa12dc2ac800117a600c46378009099e01c4031837f070631cc63c85170c3614ac3ba868900ea074c627817b1696037457e407598f631f425b85591876147c3124063806231bc0008f3d17a500260188c6f000240445e9400180c631ec0008b4b18fa00c46378041014231c400482eb1875018e0008b4b00623eec637400198fa130c1b9807518f60354015806b006231bc00081d1189e28d47578bc91f8609fc35481d903621df461d8e631e463b842a9801700c62a2c12d8fe70249000663e808918e60dcc0188c6f00ea31ec26680d50136007c63681d70a4a029436686a700020bbc0a440a5834208dc1118c3b00e2316c2728256811331f41b9807518f60354015803118de130c27e8e550aa60e4c1498c7080eb01d406a802b037a02943f28c71187625d456281f5114901d62ac8c7c806331f403a855305f61564260836b18f602b45a5876b0e261b3c01880890fda30ec2658374815b01d42ac8c7b06d6154c17d904f0e121c540b98c3b015a313c0e981d10fda132c8858c7120163fe46398391012e392c1d7835100b902b61b5904f0e1a1b5c384871500ea156463d80130ab6155c260855305f62a1428c8191123a1604265861522163c5463885e11ff239f42468c77075617ec2d483fb07fe04543b080ad040a0ecc4544173807a1abc17d805b062e1394794904703b2313c131819118e6141c2ee816e80eb05cc627807503a62f4a0b9c03d18fa03861b5854880eb03845a58075189e028e03f84c902e501d60708b4b01aa01d463d836d05f62104827803118761c4c63684e50d52088c11b80a318b601c43f88c7281c331f41b682fb034a1fb40c880e0834b31f403a8c7b06da00dc0d283370a32313c265801301be1f448548c5b0446074463641c78aea132c30a82ad0562408c25185dd047e268410088fe834b31f402d8f29208e076422c8c4e80eb0db401b82fb09760844385870d0d121b5c03a8c7d0f3e06940e38c4f18da398419b853100e2123c30a84f70b82078c4228f2680eb2d2c0de84bb01aa0db403a41a58422)) (q (ReplayFast.packedGroup 6 0x7fc020803f03da19f4243830307063ef47b18371027a0a240c7403f86a63da40fe81ff183a021c2a29117221e00fc1389108810f0d4c0ff8095010e001c869409586a619f4604856d012a0d34226816d14fe125c2eb80d0820f0c0c040855d042903360fe82708167004c45f8353051a24f485f89e905aa09d428e80cd0166047c0908f750f7226242cf82848167004c45f809f13aa11847ae40798162041c03c40b193d207ec45f89e3127a04544f58ec71dfe0afc47f89c11d6e07cc0c480b108b609844ae80bf1ec227544b780f30dee066c05989890d761adc37586df04860a8c0ed411593c60454093c00711fd04564f481fb117e02c40c485fd0cc605444ea410783f622fc04f860f138102c609081231312278c15980790286050406140798d02041c03c811f02422624159861105323adc0e980b1127a126c1e2850c80f324f40fd88bf13aa041c0c480f3029a1aec35f87910f464514754910f13d6106c4f4827300f1041e14e831b056227aa082d14f0c8503fe0c4818d11d5039e09d822b01cd038e88380e281eb3cac36c40a380260dc2045c4c7050101a6045822504ad018e090812a80a70eec096872f05c2028c03180f501fe3104029851d00d2075450f81970d8e24bc1dd81d902262dcc0269007033a0bdc39640ff85c2092480c8889216617ac2ed811103de119a07ac1270ddd018e1138062814704b439781d50f2a07441dd81f701ea044c6208b7305d6028c37740f584c2154c0ea805300d2287c07a81970b82083c17b40f5927e07f413e823d0b1601c407980f500c600b41248c410776044c5b9826107a201a40cb87a70d8e24bc36985cd000e2342064c4eb0185027604480531886046c0de80c902ca139402f83bb01fe04540b781a904a23dec08381eb013a041400b8439073e0b4a0d4c16f07763b8489a81eb002e3e94291411589ca15842af810704a2176408a4165823606f4064816502df17a417281ce82cb06a403387f5077603fc18f81f5084d046e18a8bad169e0fb45d2408980a6044c62180891d2e0a9a044c1130111041e1dd80ff074a0c7c21d84108193289c10589fc81130eec08382a680a7066402980890192059408d90f882cb06640d880c902ca06cc11c8c9b183a0eec00986ef046e2bcc083828703aa41742a782a082cb2e9487a88a0819301a40d981b10332044c27d82f9175222841f98ba7194206c40d98ba901922e7c26e82ed1756157c2b083a502ca0f2c1e38a4316f610bc5d082bd0ad2145c1c982f282cb06c40d98ba9080e0d7c21d90cf04522dea044c05303321cbc0c9880504320c44009886f0abe158406f816e80a7082c0d981b103320c940e68707007a082c2a9855f0ac2014c0c8836b1d621c3436b8ab502ca074419a4053807a0b240d8819902260be41d280c901120fd45ae8b5916a20dac75884dd00a6296438483930e2a12445a94089807a2ec45e68bc709ba014c1b58eb114b21c24044871509210c960cc80010e5e064c10c831100260fd406480af0abe15840078d7f01be0dac1cb8a590726361a0e6ca270226073456e4315841622520b7c52307de101c0b743118e0e0862186c1af16d90c1625084e51fbd092e125885085ef0eec2f683dc85df157c2b080ac85d70b8412490191dc213a4525846685b7004c150421f84920b9410f42cf81763cf20dac677036a1eba03cc0790f650b2e118822118d106e60dc8a90827b037c1b88e5902790a9e377820b0f8508be887850a8317033c08dd10f183a143202ec381090500e60c6818b1135009e01384cb00ba1784196803880bb009c02e82cb045e270c153841d023626f2153c027059626ea117c0270596079c5c181a51375009e1178027023908be11782a685972e34032836f06d62e247eb8b82854f0e3c153838105950a9e5c28b8306a6413c38686d70e12390c5c684c903aa074c3a38b8116de0a9c76442cb97122e0c2658b8d05960f8c02e85e100710b2e5c184c117120d4c180870d0dae3acc5c086210916074c5b7422f899600e43e785dd072a08ba160d10f04e10af65da888285733dc456983c0856b1284253849907f229c2008c42900210a8e10281c11de90a8610182e103ad028e05185de851b0d5407e42858392153a0fac4291f490796141914e82e319ec2f9416f88760d7a00dd10f02de1cd400d416f83ca05bc0b889e082e709d44a04171934a443c4f6801301ca230a0b7c1e5221e004c22a816f217a218c15781711176277c2c3817282e307d474e416f802605bc44b88eb12023ecc47d416f802605bc74e81710eae268c46087050cce0abc89441e58852192477241719322242a0b7c99d13be062c157816e8037004c7548a0f08360a142fe801b1176277c47d81890cc600860918150803717f41dc828d02e2048c48085a50036100c3a081e50f1e008446e428d877217f436e87530e9e1d143cd82f5051a079446e428d87721b743a9873d12410a164818f2f0b3203cc03841e59ec207f414e87a113d2163476741b58d5e17641984137809a297c0ce40a181563ed2007c00f022604da007c0a1001e388c00980df00e2018c01681e51a2606bc6ce82350622372c0da835f0a1a1e7425841e5801e388c031802d0de204de0968d9c801f02840d981bb1a26367402d807b001e018c57c802c81430a1461a8013113e) (ReplayFast.packedGroup 6 0x7e00f803d009d007e027800300fe007c5cd81f703a62ce404a808d21d215c45c9815d172a0df406f9150811b2e6c59c808d000502560018b9b012a43a40464095973615c441a8b93049205744f98b94809f21e4001807f1736074c0468b38807b000c5cd85590129007e5cd8b91007a000c75887130d9e068c5b2855900fe12f405f81d31672007c027838e80ff000c5b8807f172200f45cd855901c101fe5cd8b710006156428c80d101d6036c0728879099e000c06b8b9300fe0bc459c8e251729035e74b80d681cb000c25e85590a5e1df436780e481b7036c5ce40eb800612f428c852f0efa1b3c87480e5a0ea030a068c35306e63cf459c407f80fe0bb426b80d081bf005406d8b9d038e035e12c80c281a30dcc2ac816b097a14643cf84230ee6390c0e28fc503b209fc106896316f102fe0dd8196812707dc1fe408f811e07f4049408f8316023a049c1d5011e02fc2388fcd1d8e07fc7f4901503ee19c40bb80af1ce204a40b0841714e2037a047c67103ee3b1c05f81ff08e211ac8a78fe91e7a3a5480a817703aa07f4049808f085229bc15e84af037a0efc3c140938482024a05fc1ad03aa062c23740298052230a04fc67105aa07fc887809f01a2158c6548eff05fa02fc53783a901ca2732068c09f031a0b54887827105be1c043c88a1709e207fc77f82fd017e1e944e183a9139902fe19189c8813f0b5488786710d5e15143d782b5013e19543048607017e0a0c06880d707462a9c78f801701bf1b0c13e40d7a276035a068c6710f5e0a0c89d854501a20e8c06bceff15a5034635984e3042102fe887809f0ce21ebc0c580bf0fda443c16a809f0c1209f40fb810a817f19543388545086a121a04fc6710f5e062c2a282d504e2034418f8ef9099a027c2de842904fa07548848eff0229027e33887af031618dc2a2831f01a2133477c836122761abc15a85bf0506027c05f847106760ae205fc6710911027e08086710f5e07fc10880cb015e037c15d82468053443c014830313ce00a47b1818d05aa09c416f87010e8a27b40408c1d083610a44f0807587720a3c00d4029800e2714481802908c22762014c9c51206027c86d898b031a0b5413882df0e061afc014829d02aa03cc4ec402980522714481809f031a0b5413882df0dfa1b7c38186ad0e021e444f6894120860a644b081c1017e077c0ed80d70c8e06dc79785c8805306344e282d504e20b7c38189030752273c04f86bf00ea279c86d812313163ea414e8a17229e44ec141802902fd034e2c385a5083a2952059c9c5138622d44de89bb083a28ea04dc2d905ae06344604087800e03fa03cd10f010e09c400388ff010e268405989c113d201e44ea855d13ba169420e90a71dfe27aa043c007010d01e68878007013627a44ea858b012a0a7413088ff01e601e44d082c305b216bc38089e30dca07e411d409b93aa02541308ec711fe03cc15f82bb1342262485f844f08c23bfc4e04095824e025415589a1054a262415889eb056e026c2f280788137025415589a1054a262415889eb056e026c058c57503f609dc85480df101d026e04a82ab13420a944c48297078a02c204ac9d501e6030a043c07911fd01be60185591801007e0378379006e0664001808703fe02545b881e3158a07f45c989970fd60cdc45a8959003e144c748409586f20912043c379138101be1bc8ae70005013e1bc800315ce11441bc803701360664001804f03ae07042b881e31726135c829833710b21c3428a86d7002614c476c879b117e257436f80d303b5013e2288379006e06640019053066e1c3424785190a2a144c36b885916e214c42c48ed903c60e1c3cd81fd0dbe07744aa402f81e626ea001c02f1ace000c08980151b4e030c6df83eb0102000c00a8da71b8e0dac4dd402f800600540818da68007371c037800321d2021c24084c3000643a45cc802f032e1b1c72480f1127a021c6798db5077e1e9c1d58ff10129000e03784c301e22e6401780eb127a000c0e98d230a32065c3638e431c92013c73c83ad075603e2001c003180d03ae0788b99002621e40758c0701f6348c0ba82a081f7004c0f18203043e24a2075c87903a603aa07cc0131fe236d416780f881d7030c494823904920a546e480eb1fc901be2618b991b4e0dac3b58dd30e121c348748e430e2a1b5c0378d230a322ad402780fb075612aa07dd0e910f203ec6d6831d09a624a406d82491f0a372400b90a881f743a443c8e971251013e027833f09de36b2037cda706d62e64261876b00de1c4a078cb990aa6371c26180f11b4e0dac3b587130e1a1b5c7318d2300df074c03740f19252371c8368b9903ee07f407d8c070086074c69180f106a625a450440f18a32154c218887921d2406433b80f081f707dc83680fb1ace0414874867d01e1041604d808681f7026c00f808681b708e4061409583a6348a043cdc7180e021c00a80031731021e60387231b4d01be0378c06807f443c08f8087007e07fc04a8a7101be307421480cf00023b9c0838d6f13750256043914f023e19f42b18543062e150429b8a9b109a00fc0ff8e59020a1eac04a856b116a25644e189bd12d620f42d280fb0169025608f81ff000219f42438a9b229e396406d80870ac6283418b81d503a608cc04a411f83fa0b0208ac1931375025611a883e810f)))) (q (q (ReplayFast.packedGroup 6 0x41e4a089d9020e443c4f6410780f2170413984f50b1600ac2cc8d9a81ff13d406b40978ab201e2017c02f11e9001600280968047001401140ed800a04d206fc00501bd004e002801280f3001403c40e3800a038a01cc005007103ae00289d481d3001438340e5800a0b6a070c0051279036e002815081a7001407640cd800a0a4a065c005217d01860028060818b00140f840b7800a0d0a059c005076502be002813c813f00141ba4093800a04aa048c005024d023e002879c80db00142844051800a0452027c005194101160028106805700142864029800a147200dc0050275005e0028466802308e4006c75b15b9002e8939060800b443c33e800500161ebc538818b1ee60e441a980110aa6020460e8429090e05fc141815f078e0df46208b730f2a013401580d5076a1cc434f82f900d9002e0028303221e005c5388c1d08520f1c30f817f1dfe0b7404081fd1ec60044066802900160034022858700362792022cbc101aa30a2014c9ed134a19ac0144017800a19f4836910f15e23d8c77f81fd01020c0c60e8429071209c40058017003627944ed8a3b13cd005e00d899e801b00344cf83b91339003600580ff003627944ed88fd01a6279a005c0fb01a203e4072862301b50016578800d00220144604808f00a200340028a2b002e044c022867d1536158c18781430a86002c747804e811f003402880110dd1014688781fd132e014433589c280a301440fe8997013e0382028c08f002e07f44cb826103ea02ca022c08f0ac2157c00b86e3001a004460e8fd3181226ec02280e916e61e5406a80e0808b05f400680111fa630242af808f03ea0a0c00b85610dc607dc4dd814d059a0be44994017802e023c88f8ef10125005e008800d011e05dc41b80af065a3f4c0fe80b704e10036047804500a2005c562805101960032028d14f00190116006914f001a151400881fd000e01140b88121114d01160068a712276023c2a280110cfa3074243811108520ae47e98f711486061c1a3854b10660934022404f8022013a00bcfd3015d0036028808f001a3f4c00b80ae801b014433e808f012229fc0bd800d061e02ba00bce4b0022062c2af81f703ae07f433e8007119a3c8c19d80170586087441440bd89da3c9a048c67d0ac50146003910f00a204040488349093e125c0624091812211ac7a3409183fa443c02881010022392c0eb82c310520a24109824d05de19f453f8091030d02660d2803280230044047c17f1839004609291230022075407581250abe15843718098802300440ea812501d630742f68a710dc6023c0c681fd000e07d405e846901020f1c4c880c8817b060405e81f70215004600881250ac2121c0fa838103c90046092855f063207540758c1d0bda1b8c0fe818d002207942a5827d049a28e2092c00703fa023c4c880eb03fa075409c827d047a04942a980c3003e000c25e86d1028a406451c4145847233da09cc42d024a2f6c07581fd039d0496047813881d7443c075410583161fb2075c1d50fda023c2cc40a1908a1fb2032cd751b321c8c600404783e6028201bca39008e1eb48678c1d006d011e3f6806504f202940238c1d012f1434411800280cb1fb401fd10f04f900de821851c806b07640f98fef038500ce0138031031602540004031804a009c01f8d751aee156403c4027804a009c0758fbd1f76366c2ac803f00f1009e0128fbd01d6003a012c02503a200ca012c025020a2cda012cb8d09862dbc0128b8900ca00d40008147030600c44c78559171e009c5c54033806e0002012c065004a2e0c5c681631fae009c59b8b8b096e15640008033024a007c0a2803108ea2dbc5c280970a4a0df41a781e711ea059c2cc4125804a2e0c0b184cf024a2ddc0c9c225000101960128b83171a0dbc0328b891fae2b02012cb8d05f60094082c00103aa00de11a801e804b009401b818b158103ae11c800081bb38f436d8e430e221dcc180858d123900de2ac8b8a804b224459b8b83004a2dbc01b84c103a2007c06e85310a5e398430a848f171e009c5c5842510b103764398b82804b00dc06e402380f20eb406880db01ca0ee41fb873b0e7e1d043a786c105ea1e6401180eb020a009407d418d9e8e14320bfc113007d05de0f680ae82eb040412341718a8a06d2008c0070021009e371802682df07f4838400f801e2f3205cc1d501710536184814d0a4505b617180ac82cb0b8c0b2406180c201e20b2c1eb0439034e15780d282c3330c0d98c488207040c13183731755040e1b6826281fb03f411a82311ac903f664c81030001037e0f5851c80c3018407e83a701bd05761118c5e8027004c1344029802600a2059c0130165026e009809a8073004c01c41558d5e05c2022c6af008905460098206829b004c84740fd802603f20a1c013095d02f600980bc82831abc2db413d802623da09dc013143504ae0098a0a82531abc33c412780262ab2090c6af0885047e0098e58822b004c88c410b802642d2083c0131f0d041600988ac81f7004c45840f98026230a078c013113d03ae00988a881cb004c45e40e1802622d206fc013116d036e00988ba81af004c46040d18026225a05fc01f037a000a04ac2391af102366c185591b09018e163806280ff2da40c590f1061a2e3a027c4ad06e61e0a01ec2cb0ffd007e00f818b01b5) (q (ReplayFast.packedGroup 6 0x443c0158df31ba6065c363892f004600c40eb80330162025a019c029000e07244988fe715d900c607880e105c20eac49a802f00b6015a011c005127e038405280430dde2bcc27982e1005209f480c81d9047a067c4fc8cfc8043287c01680050f8a0bfc0748df3032e1b34388802106a6008c09987b9006242a4069803c806301ac09680308043443c010402d80d6044c216802b005a075480b8019006600040d0823519be068c001402d822600b4053812d221100b62168113004300140358dd30066099c0308270803308ac064400b858a2982004c3ad01e100160748009001600140148019000208d4010875d10bd0086004800b000208940358021013200cc002802903b200640e8802d007a34540548bf0805b00640048501001601ac01980210132000411c822503a200b43c68118805b117c11f815b02b202b48068fe68043002c2808009000a000411a8239044a008442f815b02b242a400e88430b310086000801300d6066400380bd085a03b2005c00504de004a004c009004200240028113001640640208037005e00b2020c0050012140401480191fce0a2480d8598805b098404480508043140408982792152086c2538499011e04a2004c005021a044c1308019001244cc01685810316008412f8069008e16840e081d7053a0114009809b0e021e4401480470382153c03c80cb03b201041d5826d139900860898009226600b4002805b0042015e0988598808f011c0e889290366015c11a805c80af030c111808c808f249406281b304c901160b087211aa9010671e86db0d4e0dcc21e402d822644cc0ca80050052076400c800b143e0984009803701121bbc35c81d1060e177c38485191c8638f40e2808300d602cc065807920661efc07f4009807e0016004811304ee0b840b78079000a02c449481f31f6a15643904005801209ec17082610016029404480048013140401684f1036606ec0008239044a0184020800919d501060308501008e3fd4777402d8082000411a8239044a011469a818b005901162808045015e023c73d40458006366c1598fe6808314040d7822b044208c409680c303160b8c6238c67062e059412d400b8016028c035844100da0bec1708033037606bc022400b8146010417d806b002601ec220805900ae00a436c826f0066443c005827c818b33240d98d16817b06fc36a80388147110402080bd0146140408f806d002a0bec0358007018a01d40668033047e06ec0d78f450c3a3442066c079078a035c27a88e8818b3ef412740bd802a006401481d70392008c7d74097812e08d4416409782ba030a046c0cd125101761128cd480730b5c7ec8038803301ac0ea8019015e01e402e808d0366156405e408d815e035a02ec1d5003202bc80b808d00b9006680a8057202e02340628651221e00ac00c805d847e025c02e408d837603a40ea822b000501860f980a080bb01ac01982e901d2339c6be81d506d601e452c8e2d046e0e441c98d9b00c20234053805c817b075406a80bd220103560ea9017003e08d45ae40bd846a3122037c02501aa01ba055cc4703622d6a02ac029121e001c02a801705c202ac46d80bd00060ac40118074819b06cc61c40bd92be13d403c40b79472342c06040ab80aa05bc01440558156443c0148ee912be06ac4a8896100aa254a056c473037606bc66740ab805202860808ee906ae02ac38b8501015a3c9c05e816d078a0282056c7ab02ea193c15982e680db062c011807500da02dc7dd80ad019a004c156801f0186288441c823909860a6c0a740ad81ea00ac07c85d90bd203ac26680e3015903d601580f901d602dc7dd8a39002e038c07a40f981d60522056d021015901b607584cd031601b2075c4cd045e013c06787ed031e128426f80eb05160fa401540eb89c20824182406d82de00ac036815481b3022c0cb40d78006044c49480b10149003e007823916b9021e0848ad08043405c06b401380f2036407d80871336008c03a80790cca001c4758013133e17f401040139ee6004a06cc997075a03ea06bc75d005103460118a3c819308c406140c7825a26ca053c023014d030605280c8815f0f140154093885a3aa202fc18100be0972017c13f0051008e77f8a79221e00bc0118079075a035a011c673090e11ac22880c1012600bc20d8ec700f20eb4068858b01e6008a049c0eb005e0eb40c240818f2a0db41b983e080fb0604125402f8ce6121c2358ec7221e030401589bb00fa00bc16889c280fb446c4dd8079005e26fc4de83b9040100c60188a890002026478b404599ce08c4623404384d6326a00dc1d5008639fc0638f3d06fe03e479e838306fe010c7a2807d1dfe0d4c00d8a39000e10a4216808103a603641e580450626161c0498463015d01f6089807d002903e631f8028818f3cf41c18eb4812734a470f8dff02a6382203ad10f020e269403a817313d901d60638107134a001c07c80790b2a1c043a2801b0126443c4e289ed01023dcc4f3855d13c2107403a40c7a21e27b408389a501f201e413085950e061bec3808791000e240c085896102220eac4e780930c7e271419783410102279c22b8123086e10cc32280c707a6173a088d10f13da13e403c410b820e0764014410780f22504083826104ee09ec4b889ed0642169c27a8f2f0b9207cc3c7847b12c1) (ReplayFast.packedGroup 5 0x76008802b001200440828279031602dc4c9840e8023004401981f3003a443c80c402d800a02fa00ec01d001200148748235004f001401d401d806607cc008803f008600cc0f980111be608f4124827900620014004808500663b2c00e88090b3200b480d8930803b001409781970d8e24bc4c980270039010e01981f30022010c216827c8087004412480a7006300cc004803110120302008c009002100ce00c803300fa00140538116806700640148009006609dc05b4033803200a410f8009000a00cc0c580a5081e030c4c9804184720a6a019c0190052087c00480051be6007411a8033132600ee05581bd0c4d00ce0028c3f1cbe2d3a00ec005003e43a44c9801c80630014052840f21d2264a017d10f209100b6061871f01e6368c01d8db8804f08d464d8c3f0da62d3a00ece5f19d9006600487ed031600460028019004a000411a8d5b000621e44bf8881034e0f7c1f8835303c2358407e90d507863572004c01105c200240028015a21e073a008c005023a0026004801d147a07540088009019e15d483e801d0b02001400a807f03a2009c171817904a609540c3805f01262112013c0050372004c1378025037a36641ec8d1e802b0024008801d1ba601e403a91090a5208c41b68be28023075400480cf004e00bc14880648013075401882e100660044027802903a2002401681d90362005401ec295013d005600a807115622f3c62480dd186d005611c8bef1a260f64668401180f200c4170803304c20a741028011005a00540de809d036200a400981d11fb21c04375803d01de092474b81e9042e25b475d89d0807b00140068239188d00b6002811b005207440ec8040802300c40198005006e00f401681bd002100b60198993005a374a01ec00502062aa401e8dd2808300140078aff0f2e1c247218e3d168e08e45ba4011802202aa01ec00d036608e45a24033806200cc020403785c200f2019c2e1006606f40d88029008601dc01b4041806200cc02080090086153401b80ef115d00261708261053a00ac0098279000e00e47d58008808300c41708033009e010c2a68037007b037c80c8573080100de6808239187d00ce0028b4f04722eb200ac015132500c60028163025a00040638239012a30140e883d91a4100be0028086805b15b460489ab0101009e03c85591aee08c464e4023847215f200ac22d0e460642004c2051a1610ac02989191d76251a002c009088200140118027002a3ef4052402785c200bc0484023801201ac0138fbd0259008605083da80130014016800903a6405c75480290a9e0242004c021000a002407040218042140450f802d000a))) (q (q (ReplayFast.packedGroup 4 0x1b407281d906a6005600080230dde177c35c807101ba089c5e84007800e443c1708005039d001e0e880e506a603440ec81d1000200140ab90330116177c35c81bd1cde0c2c2458519000e1b1c30a8e430069003e0078001055234c2008c37317a1002e000818f0316002a007c22103250036000892900121534000800d046a05a2006c0010d0d00260008005003e08d41118b488003002400084cf005d0006004800100da07540528003005a28842ac80e08003003c00087ed001201b40458001000a029400f8003018608e472f81e119ee3a5c6d74001801a00241708000801b0034007c5750012443c7aa400d801201b400680290eba001405280c3003e000c11c854d19ed00360028011002a074401481d9001201b4008808b000a00dc713803f047a0034554800f04722b746198d111a56013407b400f804e00ca006c0051c4e01b400e8239001a038406c910f0d8e24fc721892f09e6003c00c819f006100760028e2700da009c07080d9221e1b1c49f8e43125e13cc00e819f189238f461b403397c2311c09b9050801f001400790071a2500c671e8cd0803b001457f86d3179d00660028aff0da62fba008c009000301b40028163018e04b40008239180a05ac6cd4009803a0044004803d0031002600480110316001405280410185) (ReplayFast.packedGroup 3 0xeac00f80030e0624d425e8f750a9e053c0338049009602e4031891e800f001c006800b8042002a006c00d000e0d4c6e9800e801b001c00080e7000e002c010910f0019008600281bb037a0092006c00d05660afc0f98020801b03c403c806d000a09c40374007a21e0034003802786a600ac00bc001012e24a45738008801b001c036800d002d0076004806d000200660de8928802f001c00481d70002005c0f9875d0396050425a84cf1cbe029414f4017800e0024036807904c200040028055005214f449484bd037a39bc078893f0d9a0d5c34e8073029e245402585a70169003600b875d0019001e0e880070dc6)) (q (ReplayFast.packedGroup 2 0x43a006c0011472008c35c81d505c201c4014822703b2074400880148007000c06d4009800228e400486e30031001e00080050295000e000800703aa039c887800703aa000c00e80268007443c13081d506a600ac0018ea90036005a001c0f10176234c0c4802b01c2074c0ea8001000a004c01482ab0072) (ReplayFast.packedGroup 1 0xc00580030012000403686e300190006887800503a2000c00380a71e560b84014800104fa040467280df04a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24280 : (runProg 6 (evenMask 217) (s24280,get4 s24280 0) p24280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s24280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4250 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1228 88),Z5806,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2210,Z6979,Z2210,Z2210⟩,⟨(R u63 Z3140 63),(R Z7806 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4672 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,(R Z6118 u74 74),Z1452,Z1452⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z7118 u74 74),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5155 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1733 u36 36),Z6618,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2678,Z7361,Z2678,Z2678⟩,Z3616⟩,⟨⟨(R u79 Z751 79),Z5662,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1959,Z6818,Z1959,Z1959⟩,⟨Z2965,Z7662,Z2965,Z2965⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4462,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z5855,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z7014 u118 118),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3197,(R Z7851 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z269,(R Z4775 u84 84),Z269,Z269⟩,⟨Z1503,(R Z6165 u74 74),Z1503,Z1503⟩,⟨(R u113 Z2531 113),(R (R Z7143 u74 74) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3372⟩,⟨⟨(R u15 Z621 15),(R Z5249 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,(R Z6695 u118 118),Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z7433,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩,⟨⟨(R Z940 u17 17),(R (R Z5714 u36 36) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6840,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3018,Z7691,Z3018,Z3018⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4534,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1362,Z5986,Z1362,Z1362⟩,⟨Z2330,(R Z7062 u74 74),Z2330,Z2330⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z4866 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u86 Z1546 86),Z6438,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2547 49),(R Z7169 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3458⟩,⟨⟨Z676,(R (R (R Z5276 u36 36) u84 84) u100 100),Z676,Z676⟩,⟨Z1899,(R Z6729 u118 118),Z1899,Z1899⟩,⟨(R u127 Z2834 127),Z7592,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3716⟩,⟨⟨Z1023,(R (R Z5758 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2107,Z6873,Z2107,Z2107⟩,⟨Z3071,(R Z7725 u118 118),Z3071,Z3071⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4592,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,(R Z6031 u74 74),Z1394,Z1394⟩,⟨Z2366,(R Z7098 u74 74),Z2366,Z2366⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5128 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1643 88),Z6551,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2622 113),Z7333,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3539⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z5472 u36 36) u100 100),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1931,Z6764,Z1931,Z1931⟩,⟨(R u88 Z2903 88),Z7637,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3765⟩,⟨⟨(R Z1154 u24 24),(R (R Z5778 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2146,(R Z6898 u74 74),Z2146,Z2146⟩,⟨Z3111,(R Z7757 u118 118),Z3111,Z3111⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4344 u106 106),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u26 Z1239 26),(R Z5821 u106 106),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2219,Z6993,Z2219,Z2219⟩,⟨(R u127 Z3154 127),Z7814,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4700,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1479,(R Z6123 u74 74),Z1479,Z1479⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R Z7123 u74 74),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,Z3320⟩,⟨⟨(R u79 Z555 79),(R Z5177 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1737,Z6654,Z1737,Z1737⟩,⟨(R (R Z2696 u84 84) u100 100),Z7389,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3632⟩,⟨⟨(R u15 Z760 15),(R (R Z5669 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6825,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u26 Z2978 26),Z7673,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3841⟩⟩,⟨⟨⟨Z35,(R (R Z4476 u36 36) u100 100),Z35,Z35⟩,⟨(R u26 Z1298 26),Z5862,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z7026,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,Z3201⟩,⟨⟨(R Z273 u22 22),(R (R Z4828 u36 36) u100 100),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1510,Z6255,Z1510,Z1510⟩,⟨(R u113 Z2535 113),(R (R Z7150 u74 74) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3380⟩,⟨⟨(R u15 Z634 15),(R Z5259 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1814 u100 100),(R Z6703 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2767,Z7485,Z2767,Z2767⟩,Z3690⟩,⟨⟨(R Z966 u84 84),Z5724,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z2034 40),Z6845,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3030 63),(R Z7695 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4554 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1369,Z5998,Z1369,Z1369⟩,⟨(R Z2343 u111 111),(R (R Z7066 u74 74) u118 118),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z341 79),(R Z4888 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6462,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7294,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3489⟩,⟨⟨Z690,(R (R Z5295 u84 84) u106 106),Z690,Z690⟩,⟨Z1918,(R Z6735 u74 74),Z1918,Z1918⟩,⟨(R u127 Z2846 127),Z7607,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3726⟩,⟨⟨(R u86 Z1051 86),(R (R Z5762 u36 36) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2131 u106 106),(R Z6881 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3093,Z7731,Z3093,Z3093⟩,Z4132⟩⟩,⟨⟨⟨Z139,Z4612,Z139,Z139⟩,⟨Z1399,Z6066,Z1399,Z1399⟩,⟨(R u112 Z2376 112),(R (R Z7105 u74 74) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),Z5137,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1659,(R Z6562 u118 118),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R Z7341 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3574⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5606,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u40 Z1935 40),Z6776,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2921 49),(R Z7641 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3793⟩,⟨⟨(R u88 Z1161 88),(R (R Z5786 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2150,Z6920,Z2150,Z2150⟩,⟨Z3115,(R Z7761 u118 118),Z3115,Z3115⟩,(R Z4206 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4432 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,Z5835,Z1254,Z1254⟩,⟨(R Z2236 u111 111),Z6998,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3166 127),(R Z7840 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4730,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1492,(R Z6131 u74 74),Z1492,Z1492⟩,⟨(R u49 Z2515 49),(R Z7127 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨(R u76 Z601 76),(R (R Z5215 u84 84) u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1761 u100 100),Z6669,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2700,Z7396,Z2700,Z2700⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5692 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z6829,Z1977,Z1977⟩,⟨Z2992,(R Z7680 u118 118),Z2992,Z2992⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4494,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5943,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2300,(R Z7032 u118 118),Z2300,Z2300⟩,Z3216⟩,⟨⟨(R u86 Z285 86),(R (R Z4849 u36 36) u100 100),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u26 Z1519 26),Z6311,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2539 113),(R Z7160 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3413⟩,⟨⟨(R u79 Z648 79),(R Z5267 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1873,(R Z6711 u118 118),Z1873,Z1873⟩,⟨(R Z2777 u22 22),Z7568,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3696⟩,⟨⟨(R u18 Z973 18),(R Z5735 u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),Z6855,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨(R u127 Z3050 127),Z7707,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1376,Z6014,Z1376,Z1376⟩,⟨Z2348,(R Z7071 u74 74),Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨Z353,(R Z5062 u84 84),Z353,Z353⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6491,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),Z7306,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3498⟩,⟨⟨Z694,(R (R Z5433 u36 36) u100 100),Z694,Z694⟩,⟨Z1923,(R Z6739 u74 74),Z1923,Z1923⟩,⟨Z2855,Z7626,Z2855,Z2855⟩,Z3735⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2138,(R Z6888 u74 74),Z2138,Z2138⟩,⟨Z3097,Z7743,Z3097,Z3097⟩,Z4146⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4628,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u26 Z1407 26),Z6090,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u112 Z2388 112),(R Z7109 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z455 u74 74),Z5146,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6571,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z7345,Z2647,Z2647⟩,Z3589⟩,⟨⟨(R u15 Z731 15),(R (R Z5616 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1939 40),Z6782,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2943 113),Z7647,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3800⟩,⟨⟨Z1181,Z5794,Z1181,Z1181⟩,⟨Z2154,Z6959,Z2154,Z2154⟩,⟨Z3119,Z7765,Z3119,Z3119⟩,(R Z4218 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4448,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1283 u90 90),(R Z5840 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2241 u111 111),Z7010,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3188,(R Z7846 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z244,(R Z4761 u106 106),Z244,Z244⟩,⟨Z1497,(R Z6155 u74 74),Z1497,Z1497⟩,⟨(R u113 Z2527 113),(R Z7133 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R Z5240 u84 84) u106 106),(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨(R Z1786 u36 36),Z6679,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),Z7422,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3645⟩,⟨⟨Z917,(R (R Z5709 u36 36) u100 100),Z917,Z917⟩,⟨Z2015,Z6836,Z2015,Z2015⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7685 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3868⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4516 u36 36) u100 100),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z5959 u74 74),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2326,(R Z7055 u74 74),Z2326,Z2326⟩,(R Z3225 u118 118)⟩,⟨⟨(R u86 Z292 86),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1534 86),Z6347,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2543 49),(R Z7164 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3452⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1893,Z6720,Z1893,Z1893⟩,⟨(R u63 Z2811 63),Z7577,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3703⟩,⟨⟨(R u18 Z984 18),(R (R Z5753 u36 36) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2084,Z6869,Z2084,Z2084⟩,⟨(R u127 Z3061 127),Z7718,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4580 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1389,(R Z6023 u118 118),Z1389,Z1389⟩,⟨Z2356,(R Z7081 u74 74),Z2356,Z2356⟩,(R u127 Z3256 127)⟩,⟨⟨(R u88 Z382 88),(R Z5072 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1628 u24 24),Z6534,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),Z7329,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3519⟩,⟨⟨Z705,(R (R Z5464 u36 36) u100 100),Z705,Z705⟩,⟨(R u40 Z1927 40),(R Z6744 u74 74),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u40 Z2871 40),(R Z7632 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3745⟩,⟨⟨Z1129,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1129,Z1129⟩,⟨Z2142,(R Z6892 u74 74),Z2142,Z2142⟩,⟨Z3106,Z7747,Z3106,Z3106⟩,Z4160⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4652 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u76 Z1430 76),Z6099,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7114 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨Z512,(R (R (R Z5150 u36 36) u100 100) u106 106),Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6595 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,Z7354,Z2669,Z2669⟩,Z3596⟩,⟨⟨(R u15 Z741 15),Z5654,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1943,Z6807,Z1943,Z1943⟩,⟨(R u113 Z2953 113),Z7651,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3814⟩,⟨⟨(R u88 Z1217 88),(R Z5800 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2189,Z6972,Z2189,Z2189⟩,⟨Z3124,Z7770,Z3124,Z3124⟩,(R Z4232 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4330 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5816,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2212,(R Z6980 u118 118),Z2212,Z2212⟩,⟨(R u127 Z3151 127),Z7807,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4676,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1469,(R Z6119 u74 74),Z1469,Z1469⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R Z7119 u74 74),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,Z3317⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5156 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1734 u36 36),(R Z6622 u118 118),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2684,(R Z7368 u118 118),Z2684,Z2684⟩,Z3618⟩,⟨⟨(R u79 Z752 79),(R (R Z5663 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1968,Z6819,Z1968,Z1968⟩,⟨Z2968,Z7664,Z2968,Z2968⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4466,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5856,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R (R Z2266 u12 12) u36 36),Z7015,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3198,(R Z7852 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4777 u84 84) u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1504,(R Z6166 u74 74),Z1504,Z1504⟩,⟨(R u113 Z2532 113),(R Z7144 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3373⟩,⟨⟨(R u15 Z622 15),(R (R Z5251 u84 84) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1810,Z6698,Z1810,Z1810⟩,⟨(R u113 Z2744 113),Z7441,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3665⟩,⟨⟨(R Z941 u17 17),(R (R Z5715 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6842,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z3023 63),Z7692,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4543,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1363,Z5990,Z1363,Z1363⟩,⟨Z2338,(R Z7063 u74 74),Z2338,Z2338⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z4867 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1549 u90 90),Z6454,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7170 u74 74) u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3460⟩,⟨⟨Z679,(R Z5283 u84 84),Z679,Z679⟩,⟨Z1900,Z6730,Z1900,Z1900⟩,⟨(R u127 Z2837 127),Z7596,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3718⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R (R Z5759 u36 36) u100 100),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2109,Z6874,Z2109,Z2109⟩,⟨Z3085,Z7726,Z3085,Z3085⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4596 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1395 26),Z6050,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2367,(R Z7101 u74 74),Z2367,Z2367⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z415 1),(R Z5131 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u88 Z1647 88),Z6555,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2623 113),Z7338,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3563⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5589,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1932,Z6767,Z1932,Z1932⟩,⟨(R (R Z2906 u104 104) u118 118),Z7638,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3767⟩,⟨⟨(R u88 Z1156 88),(R (R Z5780 u36 36) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2147,(R (R Z6899 u74 74) u118 118),Z2147,Z2147⟩,⟨Z3112,Z7758,Z3112,Z3112⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4360,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1241 26),(R Z5822 u106 106),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2223,Z6995,Z2223,Z2223⟩,⟨(R u127 Z3162 127),(R Z7817 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4706,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1480,(R Z6126 u74 74),Z1480,Z1480⟩,⟨(R u49 Z2509 49),(R Z7124 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3321⟩,⟨⟨(R u79 Z557 79),Z5191,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1757,Z6655,Z1757,Z1757⟩,⟨(R (R Z2697 u84 84) u100 100),Z7391,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3633⟩,⟨⟨(R u15 Z761 15),(R (R Z5671 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6826,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u26 Z2981 26),Z7675,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4478,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5875,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u76 Z2278 76),Z7028,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3209⟩,⟨⟨(R u86 Z276 86),(R Z4831 u106 106),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 Z1512 26),Z6290,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2536 113),(R Z7151 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3395⟩,⟨⟨(R u79 Z645 79),(R (R Z5261 u84 84) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1815 u100 100),Z6706,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2774,Z7487,Z2774,Z2774⟩,Z3691⟩,⟨⟨(R Z967 u84 84),(R Z5725 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z2040 40),(R Z6846 u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3037 63),Z7696,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4556 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1370,Z5999,Z1370,Z1370⟩,⟨(R Z2344 u111 111),(R Z7067 u74 74),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z344 79),Z4892,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6482,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z7295,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3491⟩,⟨⟨Z691,(R (R Z5296 u84 84) u106 106),Z691,Z691⟩,⟨Z1919,(R Z6736 u74 74),Z1919,Z1919⟩,⟨(R u127 Z2849 127),Z7611,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3727⟩,⟨⟨(R u86 Z1053 86),(R (R Z5765 u36 36) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2133 u106 106),Z6882,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3094,(R Z7732 u118 118),Z3094,Z3094⟩,Z4138⟩⟩,⟨⟨⟨Z141,Z4618,Z141,Z141⟩,⟨Z1401,Z6070,Z1401,Z1401⟩,⟨(R u112 Z2377 112),(R Z7106 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5138 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6563 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z7342,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3575⟩,⟨⟨(R u15 Z726 15),(R (R Z5608 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1936 40),(R Z6777 u118 118),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2932 49),Z7642,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3794⟩,⟨⟨(R u88 Z1162 88),(R (R Z5787 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2151,Z6921,Z2151,Z2151⟩,⟨Z3116,Z7762,Z3116,Z3116⟩,(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4436,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1273,Z5836,Z1273,Z1273⟩,⟨(R Z2237 u111 111),(R Z6999 u118 118),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3175,Z7841,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z237 65),Z4732,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1494,(R Z6146 u74 74),Z1494,Z1494⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7129 u74 74),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3326⟩,⟨⟨(R u76 Z611 76),(R Z5236 u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6670,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2701 49),(R Z7397 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5706,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1978 40),Z6830,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3002,Z7681,Z3002,Z3002⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4510,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5951,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2317,Z7035,Z2317,Z2317⟩,Z3219⟩,⟨⟨(R u86 Z287 86),(R Z4852 u106 106),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1528 86),Z6338,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2540 113),(R (R Z7161 u74 74) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3418⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1874,(R Z6713 u74 74),Z1874,Z1874⟩,⟨(R Z2778 u22 22),Z7573,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3697⟩,⟨⟨(R u18 Z974 18),(R Z5737 u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6858,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u127 Z3051 127),Z7708,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4568 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1381,Z6015,Z1381,Z1381⟩,⟨Z2353,(R Z7077 u74 74),Z2353,Z2353⟩,(R u127 Z3252 127)⟩,⟨⟨(R u40 Z357 40),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6519,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z7320,Z2594,Z2594⟩,Z3500⟩,⟨⟨Z695,(R (R Z5444 u36 36) u100 100),Z695,Z695⟩,⟨Z1924,(R Z6740 u74 74),Z1924,Z1924⟩,⟨Z2859,Z7629,Z2859,Z2859⟩,Z3737⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2139,(R Z6889 u74 74),Z2139,Z2139⟩,⟨Z3099,Z7744,Z3099,Z3099⟩,(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4632,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u26 Z1409 26),(R Z6094 u118 118),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 Z2389 112),(R Z7110 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u26 Z478 26),Z5147,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6587,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,Z7350,Z2652,Z2652⟩,Z3591⟩,⟨⟨(R u15 Z732 15),(R Z5618 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1940 40),Z6790,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2946 113),Z7648,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3810⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5795,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2155,Z6968,Z2155,Z2155⟩,⟨Z3120,(R Z7766 u118 118),Z3120,Z3120⟩,(R (R Z4226 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4450,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1285 u90 90),(R Z5841 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2242,Z7011,Z2242,Z2242⟩,⟨Z3194,Z7847,Z3194,Z3194⟩⟩,⟨⟨Z247,Z4765,Z247,Z247⟩,⟨Z1499,(R Z6159 u74 74),Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R Z7134 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3353⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z5245 u84 84),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1787 u36 36),(R Z6683 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),Z7423,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3647⟩,⟨⟨Z922,(R (R (R Z5710 u36 36) u100 100) u106 106),Z922,Z922⟩,⟨Z2016,(R Z6837 u118 118),Z2016,Z2016⟩,⟨(R (R Z3015 u90 90) u106 106),Z7686,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4518,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1311 26),Z5970,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2327,(R Z7056 u74 74),Z2327,Z2327⟩,(R Z3227 u118 118)⟩,⟨⟨(R u86 Z293 86),(R (R Z4862 u36 36) u100 100),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u86 Z1535 86),Z6406,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2544 49),(R (R Z7165 u74 74) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3454⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,Z6721,Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z7578,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3707⟩,⟨⟨(R u18 Z985 18),(R (R (R Z5754 u36 36) u100 100) u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2096,Z6870,Z2096,Z2096⟩,⟨(R u127 Z3062 127),Z7722,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4584 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1390,Z6026,Z1390,Z1390⟩,⟨Z2357,(R Z7095 u74 74),Z2357,Z2357⟩,(R u127 Z3257 127)⟩,⟨⟨(R u88 Z385 88),(R (R Z5092 u36 36) u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1629,Z6535,Z1629,Z1629⟩,⟨(R u49 Z2608 49),(R Z7330 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3524⟩,⟨⟨Z706,(R (R (R Z5466 u36 36) u100 100) u106 106),Z706,Z706⟩,⟨(R u40 Z1928 40),(R Z6745 u74 74),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u40 Z2873 40),Z7633,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3746⟩,⟨⟨(R Z1150 u24 24),(R (R Z5774 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2143,(R Z6893 u74 74),Z2143,Z2143⟩,⟨Z3107,Z7754,Z3107,Z3107⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4656 u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u76 Z1439 76),(R Z6106 u74 74),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7115 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5151 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,Z6599,Z1712,Z1712⟩,⟨(R Z2670 u36 36),Z7356,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3613⟩,⟨⟨(R u79 Z747 79),(R Z5656 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1944,Z6808,Z1944,Z1944⟩,⟨(R u113 Z2955 113),Z7655,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3816⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5801 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2191,Z6974,Z2191,Z2191⟩,⟨(R u63 Z3125 63),(R Z7785 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4234 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4336,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1235,(R Z5817 u106 106),Z1235,Z1235⟩,⟨Z2217,Z6981,Z2217,Z2217⟩,⟨(R u127 Z3152 127),Z7808,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4684,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1470,(R Z6121 u74 74),Z1470,Z1470⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R Z7120 u74 74),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,Z3318⟩,⟨⟨(R u79 Z550 79),(R Z5165 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1735 u36 36),(R Z6623 u118 118),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2694 u100 100),(R Z7375 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3619⟩,⟨⟨(R u79 Z754 79),(R (R Z5664 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6821,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u26 Z2972 26),(R Z7665 u118 118),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5860,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z7024,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,Z3199⟩,⟨⟨(R Z271 u22 22),(R Z4781 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u26 Z1506 26),(R Z6167 u74 74),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2533 113),(R Z7146 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3375⟩,⟨⟨(R u15 Z630 15),(R Z5257 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1812 u100 100),Z6699,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),Z7480,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3668⟩,⟨⟨(R Z964 u84 84),(R (R Z5716 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2029 u111 111),Z6843,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3024 63),Z7693,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4544,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1364,Z5991,Z1364,Z1364⟩,⟨Z2340,(R Z7064 u74 74),Z2340,Z2340⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z334 79),(R Z4883 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6455,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7171 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3465⟩,⟨⟨Z688,(R Z5291 u84 84),Z688,Z688⟩,⟨Z1911,(R Z6732 u74 74),Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z7600,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3719⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5760 u36 36) u100 100),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2121,Z6877,Z2121,Z2121⟩,⟨Z3086,Z7729,Z3086,Z3086⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4600,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1396 26),Z6054,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2368,(R Z7102 u74 74),Z2368,Z2368⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z426 1),Z5135,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u88 Z1650 88),Z6558,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2624 113),Z7339,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3566⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z5598 u36 36) u100 100),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1933,Z6768,Z1933,Z1933⟩,⟨Z2912,Z7639,Z2912,Z2912⟩,Z3773⟩,⟨⟨(R u88 Z1158 88),(R (R Z5781 u36 36) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2148,(R Z6900 u74 74),Z2148,Z2148⟩,⟨Z3113,Z7759,Z3113,Z3113⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4426,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1242 26),Z5826,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2224,Z6996,Z2224,Z2224⟩,⟨(R u127 Z3163 127),Z7836,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1490,(R Z6127 u74 74),Z1490,Z1490⟩,⟨(R u49 Z2510 49),(R Z7125 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3322⟩,⟨⟨(R u76 Z599 76),Z5192,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6663,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7394,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3635⟩,⟨⟨(R u15 Z766 15),(R Z5673 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1975 u118 118),(R Z6827 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u26 Z2984 26),Z7677,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4484,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1300 26),Z5915,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z7029 u118 118),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3210⟩,⟨⟨(R u86 Z281 86),(R (R Z4839 u36 36) u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1513 26),Z6291,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2537 113),(R Z7158 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3397⟩,⟨⟨(R u79 Z646 79),(R Z5265 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1817,Z6707,Z1817,Z1817⟩,⟨(R Z2775 u22 22),(R Z7488 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3692⟩,⟨⟨Z969,Z5730,Z969,Z969⟩,⟨(R u40 Z2046 40),Z6847,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3045 127),Z7702,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4558 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1371,Z6006,Z1371,Z1371⟩,⟨(R Z2345 u111 111),(R Z7069 u74 74),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z346 79),Z4893,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6486 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z7296,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3495⟩,⟨⟨Z692,(R (R Z5297 u84 84) u106 106),Z692,Z692⟩,⟨Z1920,(R Z6737 u74 74),Z1920,Z1920⟩,⟨(R u127 Z2850 127),Z7622,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3729⟩,⟨⟨(R u86 Z1057 86),(R (R Z5766 u36 36) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2134 u106 106),(R Z6883 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3095,Z7740,Z3095,Z3095⟩,Z4140⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4620,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1403,Z6083,Z1403,Z1403⟩,⟨(R u112 Z2378 112),(R Z7107 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z450 65),(R Z5141 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6566,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z7343,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3577⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1937 40),Z6778,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2935,Z7644,Z2935,Z2935⟩,Z3795⟩,⟨⟨(R u88 Z1165 88),(R (R Z5788 u36 36) u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2152,Z6929,Z2152,Z2152⟩,⟨Z3117,Z7763,Z3117,Z3117⟩,(R (R (R Z4214 u36 36) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4440,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1274,Z5837,Z1274,Z1274⟩,⟨(R Z2238 u111 111),Z7000,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3177,(R Z7842 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z238 65),(R Z4751 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1495,(R Z6147 u74 74),Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R Z7131 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3345⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R (R Z5237 u36 36) u84 84) u100 100),(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨(R Z1763 u106 106),Z6671,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2705 49),Z7411,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3642⟩,⟨⟨(R u26 (R u18 Z879 18) 26),Z5707,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R u40 Z1980 40),Z6831,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z3012 u106 106),Z7682,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3864⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4512,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z5955,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2318,(R Z7036 u118 118),Z2318,Z2318⟩,Z3222⟩,⟨⟨(R u86 Z289 86),(R (R Z4859 u36 36) u100 100),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1529,(R Z6343 u118 118),Z1529,Z1529⟩,⟨Z2541,(R Z7162 u74 74),Z2541,Z2541⟩,Z3420⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1886,Z6715,Z1886,Z1886⟩,⟨(R Z2779 u22 22),Z7575,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3699⟩,⟨⟨Z979,Z5751,Z979,Z979⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z6861 u118 118),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u127 Z3056 127),Z7709,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3998⟩⟩,⟨⟨⟨Z113,(R (R Z4572 u36 36) u100 100),Z113,Z113⟩,⟨Z1382,Z6018,Z1382,Z1382⟩,⟨Z2354,(R Z7079 u74 74),Z2354,Z2354⟩,(R u127 Z3253 127)⟩,⟨⟨(R u40 Z366 40),(R Z5064 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1606,(R Z6527 u118 118),Z1606,Z1606⟩,⟨(R u49 Z2595 49),Z7321,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3510⟩,⟨⟨Z696,(R (R Z5454 u36 36) u100 100),Z696,Z696⟩,⟨(R u40 Z1925 40),(R Z6742 u74 74),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2860,(R Z7630 u118 118),Z2860,Z2860⟩,Z3739⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2140,(R Z6890 u74 74),Z2140,Z2140⟩,⟨Z3101,Z7745,Z3101,Z3101⟩,(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4640,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1412,(R Z6095 u118 118),Z1412,Z1412⟩,⟨(R u112 Z2390 112),(R Z7112 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u26 Z479 26),(R (R Z5148 u36 36) u100 100),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6590,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,(R Z7351 u118 118),Z2665,Z2665⟩,Z3593⟩,⟨⟨(R u15 Z734 15),Z5623,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1941,Z6792,Z1941,Z1941⟩,⟨(R u113 Z2947 113),Z7649,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3811⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5796 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2156,Z6970,Z2156,Z2156⟩,⟨Z3121,Z7767,Z3121,Z3121⟩,(R (R Z4228 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1286 u90 90),(R Z5850 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2245,Z7012,Z2245,Z2245⟩,⟨Z3195,(R Z7848 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z258,(R Z4773 u84 84),Z258,Z258⟩,⟨Z1500,(R (R Z6162 u74 74) u118 118),Z1500,Z1500⟩,⟨(R u113 Z2529 113),(R (R Z7135 u74 74) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3357⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R Z5247 u84 84),(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨(R Z1788 u36 36),Z6686,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),Z7429,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3651⟩,⟨⟨(R Z938 u17 17),(R (R Z5711 u36 36) u100 100),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6838,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7687 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3874⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4524,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1341,Z5978,Z1341,Z1341⟩,⟨Z2328,(R Z7057 u74 74),Z2328,Z2328⟩,(R Z3228 u118 118)⟩,⟨⟨Z295,(R (R Z4863 u36 36) u100 100),Z295,Z295⟩,⟨(R u86 Z1540 86),Z6410,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7166 u74 74),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3455⟩,⟨⟨Z669,(R (R (R Z5274 u36 36) u84 84) u100 100),Z669,Z669⟩,⟨Z1896,Z6725,Z1896,Z1896⟩,⟨(R u63 Z2815 63),Z7585,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3710⟩,⟨⟨(R u18 Z986 18),(R (R Z5755 u36 36) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2104,Z6871,Z2104,Z2104⟩,⟨(R u127 Z3063 127),Z7723,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4586 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1392,Z6027,Z1392,Z1392⟩,⟨Z2358,(R Z7096 u74 74),Z2358,Z2358⟩,(R u127 Z3259 127)⟩,⟨⟨(R u88 Z391 88),(R (R Z5117 u36 36) u100 100),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1630 u24 24),Z6539,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),Z7331,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3525⟩,⟨⟨Z707,(R (R Z5470 u36 36) u100 100),Z707,Z707⟩,⟨Z1929,(R (R Z6746 u74 74) u118 118),Z1929,Z1929⟩,⟨(R Z2881 u24 24),Z7634,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3756⟩,⟨⟨(R Z1151 u24 24),(R (R Z5776 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2144,(R Z6895 u74 74),Z2144,Z2144⟩,⟨Z3108,Z7755,Z3108,Z3108⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨Z194,(R Z4664 u106 106),Z194,Z194⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6110 u74 74),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7116 u74 74) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5152 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1729,Z6607,Z1729,Z1729⟩,⟨(R Z2671 u36 36),Z7357,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3614⟩,⟨⟨(R u79 Z748 79),Z5660,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1955,Z6813,Z1955,Z1955⟩,⟨(R u113 Z2956 113),Z7657,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3817⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5802,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2197,Z6977,Z2197,Z2197⟩,⟨(R u63 Z3127 63),Z7786,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4242 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4340,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z1236 26),(R Z5820 u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2218,Z6989,Z2218,Z2218⟩,⟨(R u127 Z3153 127),(R Z7810 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4690,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1478,(R Z6122 u74 74),Z1478,Z1478⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R Z7122 u74 74),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,Z3319⟩,⟨⟨(R u79 Z551 79),Z5170,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1736 u36 36),Z6627,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2695 u84 84),Z7387,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3620⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R Z5665 u36 36) u100 100) u106 106),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1972 u104 104),Z6824,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2977,Z7666,Z2977,Z2977⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4474 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5861,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u112 Z2274 112),(R Z7025 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3200⟩,⟨⟨(R Z272 u22 22),(R Z4783 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u26 Z1507 26),Z6242,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2534 113),(R Z7147 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3378⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1813 u100 100),(R Z6702 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2750 u118 118),Z7482,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3689⟩,⟨⟨(R Z965 u84 84),Z5723,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z2033 40),Z6844,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3025 63),Z7694,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3880⟩⟩,⟨⟨⟨Z88,Z4550,Z88,Z88⟩,⟨Z1366,Z5994,Z1366,Z1366⟩,⟨(R Z2342 u111 111),(R Z7065 u74 74),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z335 79),(R Z4887 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6458,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7172 u74 74) u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3488⟩,⟨⟨Z689,(R (R Z5292 u84 84) u106 106),Z689,Z689⟩,⟨Z1912,(R Z6733 u74 74),Z1912,Z1912⟩,⟨(R u127 Z2841 127),Z7604,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3725⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z5761 u36 36) u100 100) u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2130 u106 106),Z6880,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3092,(R Z7730 u118 118),Z3092,Z3092⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4604,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1398 26),Z6063,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2369 u48 48),(R Z7104 u74 74),(R Z2369 u48 48),(R Z2369 u48 48)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z446 65),Z5136,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1655 u80 80),Z6559,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2632 113),Z7340,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3572⟩,⟨⟨(R Z721 u80 80),Z5599,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1934,Z6774,Z1934,Z1934⟩,⟨(R u49 Z2920 49),Z7640,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3774⟩,⟨⟨(R u88 Z1159 88),(R (R Z5782 u36 36) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2149,Z6919,Z2149,Z2149⟩,⟨Z3114,Z7760,Z3114,Z3114⟩,(R Z4204 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4430 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1251,Z5827,Z1251,Z1251⟩,⟨Z2229,Z6997,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z7839,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4726,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1491,(R Z6130 u74 74),Z1491,Z1491⟩,⟨(R u49 Z2514 49),(R (R Z7126 u74 74) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨(R u76 Z600 76),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6667 u118 118),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7395 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5679,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6828,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2986,Z7679,Z2986,Z2986⟩,Z3858⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4486 u106 106),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u26 Z1301 26),Z5931,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2295,Z7030,Z2295,Z2295⟩,Z3213⟩,⟨⟨(R u86 Z283 86),(R Z4842 u106 106),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1516,Z6302,Z1516,Z1516⟩,⟨(R u113 Z2538 113),(R Z7159 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3412⟩,⟨⟨(R u79 Z647 79),(R Z5266 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,(R Z6710 u118 118),Z1871,Z1871⟩,⟨(R Z2776 u22 22),Z7567,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3694⟩,⟨⟨(R u18 Z972 18),Z5731,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),Z6851,(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u127 Z3049 127),Z7704,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4560 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1375,Z6011,Z1375,Z1375⟩,⟨(R Z2347 u111 111),(R Z7070 u74 74),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨Z349,(R Z5061 u84 84),Z349,Z349⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6490,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z7304,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3496⟩,⟨⟨Z693,(R Z5312 u84 84),Z693,Z693⟩,⟨Z1922,(R Z6738 u74 74),Z1922,Z1922⟩,⟨(R u127 Z2852 127),Z7624,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3733⟩,⟨⟨Z1075,(R (R Z5767 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2135,(R Z6885 u74 74),Z2135,Z2135⟩,⟨Z3096,Z7742,Z3096,Z3096⟩,Z4142⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4624 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u26 Z1405 26),Z6087,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2384,(R Z7108 u74 74),Z2384,Z2384⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z452 65),Z5145,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z7344,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩,⟨⟨(R u15 Z730 15),(R (R Z5614 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1938 40),Z6781,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2940 113),Z7646,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3799⟩,⟨⟨Z1174,(R Z5789 u106 106),Z1174,Z1174⟩,⟨Z2153,Z6931,Z2153,Z2153⟩,⟨Z3118,(R Z7764 u118 118),Z3118,Z3118⟩,(R (R (R Z4216 u36 36) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4444 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1282 u90 90),(R Z5838 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2240 u111 111),Z7008,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3182,Z7845,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4758 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1496,(R Z6151 u74 74),Z1496,Z1496⟩,⟨(R u113 Z2526 113),(R Z7132 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),(R Z5238 u84 84),(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨Z1765,Z6675,Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z7420,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3644⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5708 u36 36) u100 100),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u40 Z1983 40),Z6834,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z3013 u90 90),Z7684,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4514 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z5958 u74 74),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2319,(R Z7053 u74 74),Z2319,Z2319⟩,(R Z3224 u118 118)⟩,⟨⟨(R u86 Z290 86),(R (R Z4860 u36 36) u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1530,Z6346,Z1530,Z1530⟩,⟨(R u49 Z2542 49),(R Z7163 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3451⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1892,Z6719,Z1892,Z1892⟩,⟨Z2806,(R Z7576 u118 118),Z2806,Z2806⟩,Z3701⟩,⟨⟨Z980,Z5752,Z980,Z980⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z6862,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R u127 Z3057 127),(R Z7710 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4578 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1388,(R Z6022 u118 118),Z1388,Z1388⟩,⟨Z2355,(R (R Z7080 u74 74) u118 118),Z2355,Z2355⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z374 u24 24),(R (R Z5066 u84 84) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1627 u24 24),Z6530,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),Z7327,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3517⟩,⟨⟨Z697,(R Z5457 u106 106),Z697,Z697⟩,⟨(R u40 Z1926 40),(R Z6743 u74 74),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u40 Z2862 40),Z7631,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3741⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R (R Z5772 u36 36) u100 100) u106 106),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2141,(R Z6891 u74 74),Z2141,Z2141⟩,⟨Z3105,(R Z7746 u118 118),Z3105,Z3105⟩,Z4156⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4648,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u76 Z1426 76),Z6098,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2399 u106 106),(R Z7113 u74 74),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z481 u12 12),(R (R Z5149 u36 36) u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6594 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),Z7352,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3595⟩,⟨⟨(R u15 Z735 15),(R (R Z5653 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1942,Z6806,Z1942,Z1942⟩,⟨(R u113 Z2952 113),(R Z7650 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3813⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5797 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2159,Z6971,Z2159,Z2159⟩,⟨Z3123,(R Z7768 u118 118),Z3123,Z3123⟩,(R Z4230 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4458,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1287,Z5854,Z1287,Z1287⟩,⟨(R (R Z2263 u36 36) u48 48),Z7013,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3196,Z7850,Z3196,Z3196⟩⟩,⟨⟨Z262,(R (R (R Z4774 u36 36) u84 84) u100 100),Z262,Z262⟩,⟨(R u26 Z1501 26),(R (R Z6163 u74 74) u118 118),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2530 113),(R Z7136 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3359⟩,⟨⟨Z618,(R (R (R Z5248 u36 36) u84 84) u100 100),Z618,Z618⟩,⟨(R Z1789 u36 36),Z6687,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z7431,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3661⟩,⟨⟨(R Z939 u17 17),(R (R Z5712 u36 36) u100 100),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6839,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7689,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4526 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1343,Z5982,Z1343,Z1343⟩,⟨Z2329,(R Z7058 u74 74),Z2329,Z2329⟩,(R Z3229 u118 118)⟩,⟨⟨(R u15 Z308 15),(R (R Z4865 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u86 Z1541 86),Z6414,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2546 49),(R Z7167 u74 74),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3456⟩,⟨⟨Z671,(R (R (R Z5275 u36 36) u84 84) u100 100),Z671,Z671⟩,⟨Z1897,Z6728,Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z7587,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3715⟩,⟨⟨(R Z995 u24 24),(R (R Z5756 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2105,(R Z6872 u118 118),Z2105,Z2105⟩,⟨Z3068,Z7724,Z3068,Z3068⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4588 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1393,(R Z6030 u74 74),Z1393,Z1393⟩,⟨Z2365,(R Z7097 u74 74),Z2365,Z2365⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5127,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1631 u24 24),Z6547,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),Z7332,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3536⟩,⟨⟨Z717,(R (R Z5471 u36 36) u100 100),Z717,Z717⟩,⟨Z1930,(R Z6747 u74 74),Z1930,Z1930⟩,⟨(R u88 Z2892 88),Z7635,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3763⟩,⟨⟨(R Z1153 u24 24),(R (R Z5777 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2145,(R Z6896 u74 74),Z2145,Z2145⟩,⟨Z3110,Z7756,Z3110,Z3110⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4668 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,(R Z6111 u74 74),Z1447,Z1447⟩,⟨(R u112 Z2492 112),(R Z7117 u74 74),(R u112 Z2492 112),(R u112 Z2492 112)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5154 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1730,Z6615,Z1730,Z1730⟩,⟨(R Z2673 u36 36),Z7359,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3615⟩,⟨⟨(R u79 Z749 79),Z5661,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1957,Z6817,Z1957,Z1957⟩,⟨(R u113 Z2958 113),Z7659,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3823⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5805,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2198,Z6978,Z2198,Z2198⟩,⟨(R u63 Z3128 63),Z7793,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4246 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24280 ok24280)
