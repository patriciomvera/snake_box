import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 7674737355146901635140) (lf 57349)) (node (lf 2214830105) (lf 138546787024920) (lf 2214830105) (lf 2214830105)) (node (lf 516155) (lf 909832137485139980) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 801722100888141844) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728186064937) (lf 819747494782468136) (lf 57728186064937) (lf 57728186064937)) (node (lf 114362699776136) (lf 122608163455024) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577896691) (lf 111055640854564) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 102265520603188) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477585) (lf 954865381221548084) (lf 4362477585) (lf 4362477585)) (node (lf 64327672045637) (lf 15839256684) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 107763280150566) (lf 8389615675) (lf 8389615675))) (node (node (lf 85232590957988797898440714) (lf 79168327057424) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 66524279136297) (lf 1135030259721961536) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890978005) (lf 1098953083654569992) (lf 123709890978005) (lf 123709890978005)) (node (lf 3318163) (lf 108858631045168) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3342667) (lf 9002947965552190685254) (lf 1335435)) (node (lf 319523) (lf 14362001432) (lf 319523) (lf 319523)) (node (lf 680003) (lf 1004413777510744084) (lf 680003) (lf 680003)) (node (lf 13282196222757368004680) (lf 846758097833033748) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5033517067) (lf 837759150552727568) (lf 5033517067) (lf 5033517067)) (node (lf 1053937981793255562) (lf 109962437656616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405666967755) (lf 14966734898) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528305913909) (lf 1098976173398310948) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10134659219) (lf 1135007172595253302) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 14227767348) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364932) (lf 9002677715489687502856) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672658419804) (lf 8707709972986590625834) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 8264898028930557345808) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 136351858475176) (lf 117661569302606) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 1062926485121433612) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 129749620686896) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 927827290380206108) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 107764957872164) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 7231970434992514236436) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720901) (lf 136352529055768) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094042125) (lf 900815587817979950) (lf 4094042125) (lf 4094042125)) (node (lf 14027448521) (lf 12819333180) (lf 14027448521) (lf 14027448521)) (node (lf 1135041812513980628) (lf 107759119400996) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46732801187861) (lf 138549404860480) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299797) (lf 9150485880549023481910) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553853078) (lf 8707628889501600137224) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1139548161054572732) (lf 882803388063301680) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121508719763613) (lf 109960827043856) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150619963546) (lf 136354475212896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958095056) (lf 909804095509233676) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326245) (lf 1098976173398753330) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3260771) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 109961632350236) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 12819152934) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 11140382756) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 1135014318951071772) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 113261375242286) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 108864469794886) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577650871) (lf 16375513124) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 981901280086278228) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669463) (lf 9298167921729048674362) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191345281055680184474) (lf 7305757404690416893960) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 936852081955274800) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 10469212184) (lf 1319067) (lf 1319067)) (node (lf 4362575901) (lf 891817738707189768) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 8707745985290935238668) (lf 1892515) (lf 1892515)) (node (lf 3195187) (lf 12348883000) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 114362363281476) (lf 155655)) (node (lf 2214797329) (lf 1116992771199516696) (lf 2214797329) (lf 2214797329)) (node (lf 1564855) (lf 1062954524816015372) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 891794094777729044) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (node (lf 12349415590) (lf 954855485616848936) (lf 12349415590) (lf 12349415590)) (node (lf 12175328519691862294538) (lf 1564720) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 120952453464100) (lf 16577880275) (lf 16577880275))) (node (node (lf 114909770817673) (lf 1335348) (lf 114909770817673) (lf 114909770817673)) (node (lf 92487031301390908245950482) (lf 524340) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879316) (lf 1099000919389798492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599003) (lf 846770192460939306) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 1008885487810838544) (lf 14698127515) (lf 14698127515)) (node (lf 66524816023605) (lf 119860189937736) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733455517) (lf 81373255860236) (lf 121510733455517) (lf 121510733455517)) (node (lf 3383707) (lf 13959299120) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 134153707094086) (lf 7158066364012550996100)) (node (lf 1400995) (lf 16912449560) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 14966489108) (lf 1728707) (lf 1728707)) (node (lf 13282196222757367775272) (lf 990873288056373268) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624254603) (lf 981874338628845584) (lf 13624254603) (lf 13624254603)) (node (lf 4094042155) (lf 9298059825442386935848) (lf 4094042155) (lf 4094042155)) (node (lf 113813078204559) (lf 891817741928415288) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676543674628493180980) (lf 936849882931986468) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013723795) (lf 1008908582051905594) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299827) (lf 16643981364) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002017000365523092) (lf 801715503818375176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792886373586534460) (lf 7674737340853250474026) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736230924) (lf 7379481334988652527632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 138552290541646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 6936741460621285212172) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 9002839868166017318962) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3244381) (lf 13221601413) (lf 13221601413)) (node (lf 96218610196615) (lf 837755296893321244) (lf 96218610196615) (lf 96218610196615)) (node (lf 118211393167559) (lf 115461539381284) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501035) (lf 9002893894868871446548) (lf 8389501035) (lf 8389501035))) (node (node (lf 85771571798154) (lf 107212853116956) (lf 85771571798154) (lf 85771571798154)) (node (lf 7315365925) (lf 1008901980485484590) (lf 7315365925) (lf 7315365925)) (node (lf 123709085524113) (lf 909834889686761540) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147495) (lf 13288128548) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 13423370312) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 8265096208204882935862) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 67626206978123) (lf 936823494652854280) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056879) (lf 1098976173398310960) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 9150485859658302554128) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362575931) (lf 9150593983432754987092) (lf 4362575931) (lf 4362575931)) (node (lf 843877) (lf 76972793659404) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 7674728341350577111096) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 26940786663433) (lf 116558702215196) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 882810541734133802) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960209) (lf 846770192460890148) (lf 16040960209) (lf 16040960209))) (node (node (lf 1187857) (lf 92369916002344) (lf 1187857) (lf 1187857)) (node (lf 855780147877691534) (lf 123156980039726) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056162730178) (lf 1099000918181838922) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259515448) (lf 6936741474914936373286) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 1135024766928781398) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 1117002666804314176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 7674728314962298044424) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 103361072824368) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 92363272028184) (lf 1826977) (lf 1826977)) (node (lf 8389107765) (lf 105012488110088) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 114358605185036) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 882808888037507132) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 120959433146436) (lf 1204357)) (node (lf 6509830161) (lf 116553870213144) (lf 6509830161) (lf 6509830161)) (node (lf 96718788228421268288241712) (lf 860280997248581652) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986798631) (lf 1062930883167944724) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812294115631238) (lf 3383707) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1400875) (lf 7379535391378320605224) (lf 1400875) (lf 1400875)) (node (lf 1053962173196812426) (lf 129755190755376) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 828760191729549348) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155233928) (lf 119859854393396) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 133603213631667) (lf 138546787123252) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330785941) (lf 6272523563778688778248) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250203) (lf 11408900138) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 7379400270195359711248) (lf 14698111115) (lf 14698111115)) (node (lf 66524816023593) (lf 8043708267617806041160) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218653) (lf 801717702841630732) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375377) (lf 14093533232) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3227987) (lf 134154378182736) (lf 2483101701)) (node (lf 6778429477) (lf 92369446043676) (lf 6778429477) (lf 6778429477)) (node (lf 11953940559313576148996) (lf 105014769303588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 6936777493816350752788) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 13086654488) (lf 13624369291) (lf 13624369291)) (node (lf 2885984269) (lf 123156577386536) (lf 2885984269) (lf 2885984269)) (node (lf 1712209) (lf 12819300408) (lf 1712209) (lf 1712209)) (node (lf 139104933028069) (lf 936852081955274788) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161436819) (lf 548928) (lf 14161436819) (lf 14161436819)) (node (lf 33538930286629) (lf 1135023662652096564) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248573974) (lf 9127100424) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067180221) (lf 936842187961401386) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186381) (lf 9664102416) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399583387) (lf 136353669906516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 765688909446594572) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 107764085456946) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 9150422815860589019164) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489772093634) (lf 120959097602084) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 9002947938064399990804) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 10469531676) (lf 5301739535) (lf 5301739535)) (node (lf 11068532865974057336844) (lf 7822257252446690033710) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 1728595) (lf 13154902084) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 13959299108) (lf 16712130803) (lf 16712130803))) (node (node (lf 116558232961156) (lf 14631067738) (lf 116558232961156) (lf 116558232961156)) (node (lf 65424633258023) (lf 1008908577555349562) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 1098953083654111240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 936849882931986480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939724) (lf 117657408552976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 1826879) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 7231952416195958210572) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 108863999754296) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666230281) (lf 3178869) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 136349911810076) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 12819185706) (lf 114912455614661) (lf 114912455614661)) (node (lf 1949904) (lf 93465468026916) (lf 1949904) (lf 1949904))) (node (node (lf 44533509398541) (lf 11274838056) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288719401) (lf 9150593962542034059310) (lf 3288719401) (lf 3288719401)) (node (lf 8929206034056095482002) (lf 14966997074) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905708437688) (lf 936839987327270950) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10330428900450345598996) (lf 1117015863829921888) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 14362001472) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 108860778528776) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 936856480001851440) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826971) (lf 95661806960664) (lf 1826971) (lf 1826971)) (node (lf 12685099164) (lf 105012755988492) (lf 12685099164) (lf 12685099164)) (node (lf 7315726437) (lf 115458116829196) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 111063291478076) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1098986069003403332) (lf 1204359)) (node (lf 15100813457) (lf 1008916274136809496) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 860288693830090772) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 93468420816916) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 107212047581200) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 963862685005905960) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 882810542271004722) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329415221) (lf 936846584397053988) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3422724115) (lf 138546787147828) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376418857106) (lf 981894675969933364) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206597) (lf 8707493781512778776584) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072701) (lf 6936777505910978658346) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 6715371526736136437776) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416630952) (lf 9150593976835685220424) (lf 12416630952) (lf 12416630952)) (node (lf 9298167940976811344028) (lf 936825693676011532) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3277077) (lf 15838576688) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 134154512400466) (lf 4630618117)) (node (lf 30239321546759) (lf 837755296490618908) (lf 30239321546759) (lf 30239321546759)) (node (lf 954873085387358340) (lf 105015708942372) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726091) (lf 97866467393556) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957195) (lf 1597464) (lf 1140957195) (lf 1140957195)) (node (lf 7315218445) (lf 9298113868637915480104) (lf 7315218445) (lf 7315218445)) (node (lf 53331750363153) (lf 882810542942093372) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298276040563618513108) (lf 1098981670956531748) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 29139004497941) (lf 119857706909760) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 1008906378532094006) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 6789149491433807593480) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664395965) (lf 134151828045866) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638229) (lf 9664200720) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001260109995) (lf 138552827412566) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 828739301008605196) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178789) (lf 9002947954557074407474) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 954848888547180572) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 134155384815652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958119) (lf 134150351650836) (lf 1958119) (lf 1958119))) (node (node (lf 11745239183) (lf 1008895937198424092) (lf 11745239183) (lf 11745239183)) (node (lf 91276186993368266130636814) (lf 1008901980485582894) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 120410953392339) (lf 1098986074036666436) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 14093533220) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 16912769148) (lf 1677910035) (lf 1677910035)) (node (lf 101717107957911) (lf 9298059835337991585850) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 101164197019656) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 1098979471933243440) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 9150539902853831098384) (lf 270359) (lf 270359)) (node (lf 68723570860061) (lf 860280996443275272) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 9002839847275296391180) (lf 1876131) (lf 1876131)) (node (lf 3440943) (lf 936849884542795832) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 7379481348182792060968) (lf 31338833158153) (lf 31338833158153)) (node (lf 114362699792580) (lf 105015306240048) (lf 114362699792580) (lf 114362699792580)) (node (lf 7852679219) (lf 101158828245028) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849072140) (lf 11678277678) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 26941189333009) (lf 1116992771199516724) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995624981) (lf 14765514844) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 6936804525309719674918) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 1135043456478969976) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 16912449600) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767837) (lf 936823496263729160) (lf 53332555767837) (lf 53332555767837)) (node (lf 3219847) (lf 1098986069003108400) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 109955995041816) (lf 1564815) (lf 1564815)) (node (lf 138551150198940) (lf 860285394758287372) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852630117) (lf 134149814779916) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 12617318460) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 108864805060676) (lf 90117)) (node (lf 2214830097) (lf 100059853537304) (lf 2214830097) (lf 2214830097)) (node (lf 516151) (lf 12818939916) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 828743699055018004) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 3539321) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128457) (lf 92363272126504) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 107764957872176) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 114354578391076) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417976457) (lf 10939269172) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416572945) (lf 1008908577555300404) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995510293) (lf 15839518828) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 11140923430) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 79169132363792) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136281) (lf 113263120072776) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218715) (lf 666609713080860684) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326211) (lf 1098987168514752560) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3359055) (lf 115462009143366) (lf 1597579)) (node (lf 352291) (lf 14630469656) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 945860935041040404) (lf 1614019) (lf 1614019)) (node (lf 13282196222757368004648) (lf 882786895388868628) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9597722763) (lf 89619861864464) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578863022218) (lf 7600959370658021179432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858300559) (lf 1062954527366152242) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329300533) (lf 846777889042399268) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10403094675) (lf 1135014320695902262) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864371) (lf 14362001460) (lf 64325255864371) (lf 64325255864371)) (node (lf 990909030104334484) (lf 747672307484622856) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792889672658419772) (lf 9002857878166480322602) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 9150341744470226436112) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16644513960) (lf 119860592590926) (lf 16644513960) (lf 16644513960)) (node (lf 794719) (lf 1098955282677268492) (lf 794719) (lf 794719)) (node (lf 3424537) (lf 134148204068912) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1008892084880834588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 122608700391460) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250155) (lf 103364025614356) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 138549404860440) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315365937) (lf 11677368366) (lf 7315365937) (lf 7315365937)) (node (lf 15101206735) (lf 14966816828) (lf 15101206735) (lf 15101206735)) (node (lf 1135043461982748884) (lf 1062957271447273508) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 83418980840614172431630340) (lf 13422362659) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 123157516910646) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 828737101985349640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548160517701820) (lf 936846584397054000) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 103914386137229) (lf 7600959357463881646096) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227823600260169882) (lf 138553498501216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958095008) (lf 936825693676109836) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162407) (lf 7674692312553558081592) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 9150485866255372320796) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 14966636582) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911055) (lf 91266444738596) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 783718705078321192) (lf 13892706439) (lf 13892706439)) (node (lf 131403384971431) (lf 116559910174766) (lf 131403384971431) (lf 131403384971431)) (node (lf 133604958691475) (lf 14966931530) (lf 133604958691475) (lf 133604958691475)) (node (lf 9150697582724241866934) (lf 1098999263142838308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 1008922877850550356) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 13422362688) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 103363220307976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 945859281344233520) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 783718697226534936) (lf 1319063) (lf 1319063)) (node (lf 8389140541) (lf 1004418174752014344) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 129754720993336) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 936856481612562500) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 12482723864) (lf 4362346521) (lf 4362346521)) (node (lf 1564847) (lf 1098983321835044876) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 936830091722522644) (lf 1892455) (lf 1892455))) (node (node (lf 756683911430455428) (lf 3391869) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11342758024) (lf 819747495453573160) (lf 11342758024) (lf 11342758024)) (node (lf 1053962173398212802) (lf 778288) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880243) (lf 6979715108) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 1597492) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 92487031319405306755432466) (lf 116553870213172) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509764628) (lf 1099008064269221996) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980598971) (lf 882798990016774186) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 1116971880478343184) (lf 12550627475) (lf 12550627475)) (node (lf 31339638497305) (lf 123158724870216) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053766813) (lf 9002677717688710758412) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211529) (lf 990906273405468720) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3211601) (lf 1098987168515031110) (lf 1089541)) (node (lf 1466531) (lf 1008922871206674456) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1062954525352886292) (lf 1613893) (lf 1613893)) (node (lf 13282196222757233557544) (lf 1062930883168043028) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476787339) (lf 1008895936393117712) (lf 11476787339) (lf 11476787339)) (node (lf 3288686605) (lf 113260972589096) (lf 3288686605) (lf 3288686605)) (node (lf 8781650092566125297806) (lf 1004413779926663224) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028083) (lf 12348489764) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 1135009371618508858) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 16912449588) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 828737101985251336) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139105067245805) (lf 108863060230186) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86322065875085) (lf 95667175669776) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 117661971955796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 7305676342096147333132) (lf 1843423) (lf 1843423)) (node (lf 3473693) (lf 103366038880306) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 7379535384781250838556) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 122609640030244) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484331) (lf 108861583835156) (lf 16980484331) (lf 16980484331))) (node (node (lf 85771370446980) (lf 89620667170844) (lf 85771370446980) (lf 85771370446980)) (node (lf 7315169293) (lf 1135002771930906670) (lf 7315169293) (lf 7315169293)) (node (lf 14027399313) (lf 1004413780731969604) (lf 14027399313) (lf 14027399313)) (node (lf 8121147479) (lf 1062958370958917668) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 13825761358) (lf 85771907383428) (lf 85771907383428)) (node (lf 1499191) (lf 900822184887844922) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 9127198728) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007735) (lf 846777889042399280) (lf 1007735) (lf 1007735))) (node (node (lf 6936696433977169445004) (lf 9298059812248247402512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026781) (lf 8265123247394833252438) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 1062926485121531916) (lf 942183) (lf 942183)) (node (lf 3375405) (lf 107764488110136) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 117658213859356) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 1004413778987139114) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973843152) (lf 891806189405683748) (lf 15973843152) (lf 15973843152))) (node (node (lf 44531361898505) (lf 107213658521640) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176664260774) (lf 136351119769646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8043744303020015894674) (lf 13960208464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259417144) (lf 828753594659766310) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429905047) (lf 1008926174237950042) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 1135017065582231616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 107761266884616) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067553) (lf 1062952873400696880) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269911) (lf 900812289282998296) (lf 1269911) (lf 1269911)) (node (lf 68723570810909) (lf 1062954524547579912) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 8117504218126684389388) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 9002893916859104002108) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 13154189380) (lf 1335429)) (node (lf 6510092321) (lf 123151745286168) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 105013292957716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 1098959680723779604) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812294115631236) (lf 3506559) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3959808043) (lf 900812289283194920) (lf 3959808043) (lf 3959808043)) (node (lf 8634058124478159274122) (lf 134153237332016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 846774590507466788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155217544) (lf 123156241842228) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 837769598262853778) (lf 13422362676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470319301) (lf 630578717843881992) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846250171) (lf 93465468076074) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 85771570872336) (lf 14698373275) (lf 14698373275)) (node (lf 66524816023577) (lf 9150539933640156676168) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053717661) (lf 846753699786424332) (lf 139103053717661) (lf 139103053717661)) (node (lf 3408145) (lf 990907372917112880) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 1098992666073170000) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 9297915703657241051164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 12818186276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181262891) (lf 7231925398996240449556) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 107214597963800) (lf 13624500363) (lf 13624500363)) (node (lf 7315218469) (lf 136350717116456) (lf 7315218469) (lf 7315218469)) (node (lf 53331750412361) (lf 12348809272) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104933028053) (lf 12616957988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7748434236364146507923) (lf 1597504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 7822257256844736544822) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116164807) (lf 74773770305544) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067049149) (lf 8707800044979138199594) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230797) (lf 954842291477315600) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393259) (lf 138552693194836) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 8707628891700623392780) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 9002893911361545863218) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 9297996768450533867548) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7896134315035445444742) (lf 122610311200804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960527) (lf 115458653700116) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 13087506460) (lf 5301985295) (lf 5301985295)) (node (lf 1433647) (lf 900815587818078254) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 14966882372) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 114356189265956) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 14631329882) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 1116994970222854202) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 9002812823478508863496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 12348489776) (lf 2056439) (lf 2056439))) (node (node (lf 8117414155484147122316) (lf 119856431841296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860085) (lf 1564767) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 7305739392490930634764) (lf 1925349) (lf 1925349)) (node (lf 3506477) (lf 9002902921859335503928) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061861) (lf 138548935098396) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514274869385) (lf 14966669354) (lf 110514274869385) (lf 110514274869385)) (node (lf 1933520) (lf 1062942977795899428) (lf 1933520) (lf 1933520))) (node (node (lf 44533509398537) (lf 927833893154439208) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477615) (lf 100059853537332) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 1004423677276291154) (lf 1744981) (lf 1744981)) (node (lf 136905708437688) (lf 11140464678) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10330428896601853558792) (lf 1117015865977405536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558581) (lf 14630469696) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 891787499989942280) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657838145) (lf 13153894448) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 11677319192) (lf 1237135) (lf 1237135)) (node (lf 16912982202) (lf 122604942032908) (lf 16912982202) (lf 16912982202)) (node (lf 7852597349) (lf 120955675049996) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 9002947960054632546364) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 9003074065242245660740) (lf 1335431)) (node (lf 123156108116112) (lf 1117002666804314136) (lf 123156108116112) (lf 123156108116112)) (node (lf 565315) (lf 860290892853379092) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 8707628896098669903892) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 734172510832263184) (lf 2885804043) (lf 2885804043)) (node (lf 129205167055019) (lf 1008898681950699560) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 1004413779524010034) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867093) (lf 11945787428) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570207763) (lf 138551552344116) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 1008916274136809524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 666607514057605128) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329366109) (lf 6936804527508742930474) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 756683906530738192) (lf 51131384569877) (lf 51131384569877)) (node (lf 136351858475176) (lf 9298167929425630068808) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520860) (lf 9395535884) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293461) (lf 16375513136) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 14764802140) (lf 2483200005)) (node (lf 56628540153895) (lf 85766202359836) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 122607894986788) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 801722104512135188) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957189) (lf 117658683621400) (lf 1140957189) (lf 1140957189)) (node (lf 4094042149) (lf 9298275998224501112872) (lf 4094042149) (lf 4094042149)) (node (lf 1513262256791076936) (lf 891817742196850748) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1135043461982863588) (lf 936856480001851428) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46731190542357) (lf 123156241842240) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864341) (lf 1116992771199598646) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 747672311913824264) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104127525053) (lf 1062942977796407338) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506840682645) (lf 1008885487811166224) (lf 121506840682645) (lf 121506840682645)) (node (lf 7010609527555859234970) (lf 123159932829786) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 846753699786522636) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195173) (lf 11946229810) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 1008892084880932892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 122606686961702) (lf 1646665) (lf 1646665)) (node (lf 1958095) (lf 1098959680724336660) (lf 1958095) (lf 1958095))) (node (node (lf 13892722831) (lf 1008913529384468508) (lf 13892722831) (lf 13892722831)) (node (lf 91277957943850287122169870) (lf 109962840309806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605092925651) (lf 1004413780866187334) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 14764703780) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 16912449603) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669491) (lf 117660227125306) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 828737105206640648) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 882808885621522480) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 9150593946049359642640) (lf 221207) (lf 221207)) (node (lf 4362575925) (lf 105012487651336) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 103363488743436) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 9002947957855609290808) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 95668786282536) (lf 57728185999397) (lf 57728185999397)) (node (lf 936859236700815496) (lf 122607492284464) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986896947) (lf 103358119936036) (lf 7986896947) (lf 7986896947))) (node (node (lf 82209907429036952849072136) (lf 13087653934) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737416622097) (lf 1135007169977434164) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158341) (lf 14967079004) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615731) (lf 101166210285606) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 1135043458626453624) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558553) (lf 1008922871206674496) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 9002947931467330224136) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227907) (lf 936857579513495600) (lf 3227907) (lf 3227907))) (node (node (lf 1826959) (lf 426008) (lf 1826959) (lf 1826959)) (node (lf 16912982172) (lf 860290892316508172) (lf 16912982172) (lf 16912982172)) (node (lf 7315693637) (lf 1062926485121990668) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 129754989428796) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3506497) (lf 891820485338775620) (lf 548869)) (node (lf 4362346525) (lf 900819985864507416) (lf 4362346525) (lf 4362346525)) (node (lf 516143) (lf 14966423564) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 846758097832935444) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999369) (lf 900812289283096616) (lf 57728185999369) (lf 57728185999369)) (node (lf 12175256455500754599946) (lf 108864469516336) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 115454224236580) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697043081) (lf 13086752820) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 1135009369000722484) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 16376127604) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 134151559610406) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 900799095143333904) (lf 10537361547) (lf 10537361547)) (node (lf 35737953542185) (lf 116561655005256) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709890977949) (lf 666609713886167052) (lf 123709890977949) (lf 123709890977949)) (node (lf 3350935) (lf 13556596784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3457359) (lf 120959567364166) (lf 1335443)) (node (lf 417827) (lf 15033171992) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 1004418175557320724) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 936830091722620948) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403029131) (lf 10939924496) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 8265042157312772997160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405666967751) (lf 1098983324385181746) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329169461) (lf 882806686598234148) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 102265520652346) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834789) (lf 14630469684) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653364884) (lf 765686706262540296) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852675792889672658288700) (lf 7674728333653995716650) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 9297915697060171284496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 123159127523406) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 91268860657676) (lf 778331) (lf 778331)) (node (lf 3490073) (lf 6936804531906789441586) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 1134992876326256668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435608825863) (lf 111063492804644) (lf 43435608825863) (lf 43435608825863)) (node (lf 15772246187) (lf 9002857866071852417044) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 138551552344088) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315267597) (lf 927837185984856110) (lf 7315267597) (lf 7315267597)) (node (lf 14027448465) (lf 105015977771068) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 1098986069003108388) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 13423108168) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337380) (lf 136351656640566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 846751500763267080) (lf 1794139) (lf 1794139)) (node (lf 1139544861982818492) (lf 11945787440) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 121506572181645) (lf 7822320286348798918672) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (node (lf 1013431976714698912) (lf 9395634188) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211559) (lf 103366441533496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 9298059818845317169180) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 105014769352746) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 93461709930532) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 92369915904040) (lf 13892968591) (lf 13892968591)) (node (lf 131403384971407) (lf 117659421818926) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 1062960575552520266) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 129749620686884) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 1135023667417153620) (lf 14429642899) (lf 14429642899)) (node (lf 135801968418983) (lf 954873077803057216) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 846751503716155400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1827007) (lf 12616958000) (lf 1827007) (lf 1827007))) (node (node (lf 1319055) (lf 92362466721816) (lf 1319055) (lf 1319055)) (node (lf 68723839311901) (lf 12818907144) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 8707754992490189996044) (lf 1925315) (lf 1925315)) (node (lf 3326259) (lf 134152767569976) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 9002947964452679057476) (lf 1106053)) (node (lf 6509830169) (lf 109955995140120) (lf 6509830169) (lf 6509830169)) (node (lf 35738222010417) (lf 105013292859412) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274567) (lf 9932406804) (lf 7047274567) (lf 7047274567))) (node (node (lf 900799099506311300) (lf 3416479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166412513416) (lf 100066832859176) (lf 101166412513416) (lf 101166412513416)) (node (lf 981897982089117834) (lf 1826864) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315731) (lf 129749620228132) (lf 16846315731) (lf 16846315731))) (node (node (lf 936828446616682632) (lf 116561319460916) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 92487031319406406267060242) (lf 123151745286196) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510330785989) (lf 5460866824533992112136) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315739) (lf 891806189405732906) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 702640710196887568) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119897) (lf 136352864600136) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218709) (lf 765688905285795852) (lf 139103322218709) (lf 139103322218709)) (node (lf 3293449) (lf 114356189265968) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3244369) (lf 134153975529546) (lf 872488965)) (node (lf 3557105701) (lf 756690503600504860) (lf 3557105701) (lf 3557105701)) (node (lf 11953940565910847266882) (lf 1098983322371915796) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925227) (lf 1098959680723877908) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 1134996725959720976) (lf 13624270987) (lf 13624270987)) (node (lf 7315267627) (lf 117659019165736) (lf 7315267627) (lf 7315267627)) (node (lf 8781650092566125265038) (lf 1004418177973239864) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641320661) (lf 101162049536036) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013756563) (lf 109962102112320) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412517) (lf 1008919572671742004) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996332616565440534) (lf 882780298319003656) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139105067245757) (lf 8707755008982864412714) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 79169132593168) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399648939) (lf 119860995244116) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 7674611223571009454092) (lf 1827035) (lf 1827035)) (node (lf 3490077) (lf 8117414167024857743410) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 127005875314855) (lf 102265050841116) (lf 127005875314855) (lf 127005875314855)) (node (lf 118210990497927) (lf 1564708) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 9002902902068126203924) (lf 16980484325) (lf 16980484325))) (node (node (lf 85771571798148) (lf 10469269532) (lf 85771571798148) (lf 85771571798148)) (node (lf 7315365901) (lf 7822239238048180518958) (lf 7315365901) (lf 7315365901)) (node (lf 15101206673) (lf 945863686705791044) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 1098987168514752548) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 14228414548) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772796967) (lf 12482773050) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694811) (lf 990866690986606600) (lf 67626072694811) (lf 67626072694811)) (node (lf 1007727) (lf 882806686598234160) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 113259361976336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311931) (lf 14965792804) (lf 68723839311931) (lf 68723839311931)) (node (lf 942115) (lf 1098955282677366796) (lf 942115) (lf 942115)) (node (lf 3391789) (lf 882806689014251576) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 119857237147676) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 936853737262678058) (lf 57729259970569) (lf 57729259970569)) (node (lf 1949932) (lf 936842186350477348) (lf 1949932) (lf 1949932))) (node (node (lf 26939175837705) (lf 11274616867) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176664260750) (lf 138550143057966) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 14966980688) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554745) (lf 846767993437683750) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870385950048390) (lf 1117012567442522202) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 13825065024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 882780300735184904) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 1098981670956531760) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269903) (lf 11274616856) (lf 1269903) (lf 1269903)) (node (lf 8389107741) (lf 1099000913752653832) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 8707800028486463782924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 108864268189756) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 129755526299716) (lf 1597573)) (node (lf 10805813393) (lf 136347495432216) (lf 10805813393) (lf 10805813393)) (node (lf 96718788228421268288176160) (lf 860285395295158292) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911047) (lf 6936723450620822208532) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 3959775243) (lf 11274813480) (lf 3959775243) (lf 3959775243)) (node (lf 1695823) (lf 860290894866645042) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 882803388063301668) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 123158389325876) (lf 1204243) (lf 1204243)) (node (lf 1089973376620322978) (lf 954873077803057204) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 117112149942421) (lf 76974940848136) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846119099) (lf 1062942977795948586) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 6420223621556246741008) (lf 1286173) (lf 1286173)) (node (lf 66524279021593) (lf 9298113886230101524552) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520916) (lf 882782497342259212) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3457297) (lf 14764703792) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3293523) (lf 120960372670546) (lf 1409392645)) (node (lf 1368103) (lf 783712100559470620) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 14965669924) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 7305712375291212873748) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 13086752792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4093992973) (lf 138549740404776) (lf 4093992973) (lf 4093992973)) (node (lf 44535523123217) (lf 14966784056) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641205973) (lf 990895278289027108) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 113260637044800) (lf 1220629) (lf 1220629)) (node (lf 64325524332597) (lf 900819985864589366) (lf 64325524332597) (lf 64325524332597)) (node (lf 118211661586583) (lf 1062924286098178056) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 11409358890) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730843) (lf 1008885487811067920) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393243) (lf 119861129461846) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695248) (lf 9002776796880513089548) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490079) (lf 108863597101106) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 900805692213428252) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486430125394151096454) (lf 12818645028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 120956211920916) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 927831143905607708) (lf 9731956875) (lf 9731956875)) (node (lf 26941189349415) (lf 11677466670) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438002440724053245970) (lf 107764958167108) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 1062963868517138468) (lf 16712130775) (lf 16712130775))) (node (node (lf 116558702747780) (lf 15033720928) (lf 116558702747780) (lf 116558702747780)) (node (lf 93696104730989123407757334) (lf 1135009369000771642) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 7231952413996934955016) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 101162049536048) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615890572) (lf 123154966773776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094124061) (lf 860264503768612872) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 101164465455116) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 111063023042616) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926016521) (lf 3309941) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786647049) (lf 783718697629237288) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 990896932791222314) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990771) (lf 1098971775351734308) (lf 1990771) (lf 1990771))) (node (node (lf 82208726765350394861289480) (lf 1008898686447255592) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3288719377) (lf 900819985864507444) (lf 3288719377) (lf 3288719377)) (node (lf 51132995625029) (lf 1098993770618060882) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712122552) (lf 91266444820518) (lf 16712122552) (lf 16712122552))) (node (node (lf 10330428900450345598984) (lf 1135030262339436640) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772813337) (lf 15033172032) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 114358336749576) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 990899676335603760) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 100059182432280) (lf 1564823) (lf 1564823)) (node (lf 138551150198940) (lf 860280996711710732) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 9396092940) (lf 7047258181) (lf 7047258181)) (node (lf 3440955) (lf 115461338054716) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 114362497499206) (lf 1597575)) (node (lf 1335331) (lf 13825064984) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 882810540257738772) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 801722100888240148) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033287691) (lf 756694357259911184) (lf 5033287691) (lf 5033287691)) (node (lf 837765199679471754) (lf 1116985074618204200) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644899552838074382) (lf 1004418177570586674) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727597867061) (lf 990889780730806308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570256915) (lf 100066497396790) (lf 5570256915) (lf 5570256915)) (node (lf 33538930286643) (lf 1135017065582231604) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206549) (lf 666607514862911496) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366077) (lf 101166478721066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 7379454313390888255504) (lf 51131384569869) (lf 51131384569869)) (node (lf 16644513974) (lf 9298276015816687157320) (lf 16644513974) (lf 16644513974)) (node (lf 1135028616763703452) (lf 990868890009763852) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326229) (lf 120953259130928) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 134155183489116) (lf 4630683653)) (node (lf 30239724199943) (lf 900805692213329948) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670170696942895236) (lf 105015977410596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943819) (lf 9002812830075578630164) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946296333) (lf 117660831105048) (lf 1946296333) (lf 1946296333)) (node (lf 3288637453) (lf 837765192095268910) (lf 3288637453) (lf 3288637453)) (node (lf 1513254010252492816) (lf 1004413780195098684) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1135043461982863572) (lf 13153894436) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 29138736029701) (lf 136350381572160) (lf 29138736029701) (lf 29138736029701)) (node (lf 33538661720085) (lf 109963377180726) (lf 33538661720085) (lf 33538661720085)) (node (lf 999917328870719638) (lf 765686706665242632) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1139548161054703836) (lf 828760191729549360) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 103914654638221) (lf 1116971880478670864) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029098) (lf 136354072559706) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450596896) (lf 882782497342357516) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260709) (lf 134152364916786) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 1116978477548437532) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 1004413778718703654) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958063) (lf 91262686642212) (lf 1958063) (lf 1958063))) (node (node (lf 11745222795) (lf 1116999920441557020) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122137102) (lf 7600959373956556062766) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211795902611) (lf 13289119814) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781975) (lf 852004) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 16913031292) (lf 5838675991) (lf 5838675991)) (node (lf 101717107859607) (lf 123157785346106) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 9002839845076273135624) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023647) (lf 891816085010481200) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 85766202163224) (lf 188431) (lf 188431)) (node (lf 35738221977629) (lf 122604673695752) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990887) (lf 107761535320076) (lf 1990887) (lf 1990887)) (node (lf 3522863) (lf 115461069619256) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 7600842277067709333544) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514207752328) (lf 105015708942384) (lf 110514207752328) (lf 110514207752328)) (node (lf 8255332403) (lf 107756703318052) (lf 8255332403) (lf 8255332403))) (node (node (lf 79724190736521) (lf 981891932828155950) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477609) (lf 102258876825652) (lf 4362477609) (lf 4362477609)) (node (lf 46734814781461) (lf 1564776) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615723) (lf 828753597881057318) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107144219) (lf 702640708586242064) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023607) (lf 1117009263874179136) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 120955406614536) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 13288128560) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 123151745187864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564735) (lf 882810539720867852) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 765693303332306964) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 134153036005436) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 111063828348996) (lf 90119)) (node (lf 6509830173) (lf 12214255640) (lf 6509830173) (lf 6509830173)) (node (lf 1564859) (lf 105012756545548) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 882786895388770324) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261111941) (lf 3219847) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335497) (lf 11274715176) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328513094792527882) (lf 122609103093808) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 393252) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817677) (lf 109964249595956) (lf 114909770817677) (lf 114909770817677)) (node (lf 32439284441139) (lf 109955995140148) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 16376389748) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 828755793683021866) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 9663873040) (lf 12550643867) (lf 12550643867)) (node (lf 35737953542169) (lf 117661166649416) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053766869) (lf 7674512144379207122956) (lf 139103053766869) (lf 139103053766869)) (node (lf 3449251) (lf 1098989367538040880) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3490127) (lf 13288407110) (lf 1597587)) (node (lf 1368227) (lf 16643981336) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 12819005460) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 9932505108) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 927831143100301328) (lf 11476770955) (lf 11476770955)) (node (lf 3288686629) (lf 9150485872852442087464) (lf 3288686629) (lf 3288686629)) (node (lf 114912858267791) (lf 1099000916571226162) (lf 114912858267791) (lf 114912858267791)) (node (lf 112434528969722038816768052) (lf 891813885987192868) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 12483584058) (lf 14161191059) (lf 14161191059)) (node (lf 33538661834773) (lf 15033172020) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098995421161226388) (lf 74770012209160) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852675792889672121417788) (lf 107763548586026) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 783705504295010320) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064487979) (lf 136353267253326) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 765688905688498188) (lf 778327) (lf 778327)) (node (lf 3244315) (lf 101167015591986) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3178845) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 100066027552796) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 122609103093796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 107762072190996) (lf 1941613) (lf 1941613))) (node (node (lf 79174300680324) (lf 756694358065217564) (lf 79174300680324) (lf 79174300680324)) (node (lf 4093943821) (lf 954858784151732270) (lf 4093943821) (lf 4093943821)) (node (lf 15101206729) (lf 891820491177246788) (lf 15101206729) (lf 15101206729)) (node (lf 8121147507) (lf 936857579513495588) (lf 8121147507) (lf 8121147507))) (node (node (lf 117108525670547) (lf 13422362691) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 138550679928886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 882780298319101960) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 1062947375842476080) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 8265042144118633463824) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026805) (lf 9150539936938691559502) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709957996704) (lf 990868890009862156) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309863) (lf 9002857885863061717048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061863) (lf 113260167282716) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259986953) (lf 860285396771553322) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040714415) (lf 801734195516096548) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 837761900606865448) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 119858445107246) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 1098989372571549770) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306077753) (lf 134148204068900) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 1008923975214694486) (lf 12282159239) (lf 12282159239)) (node (lf 135801968320663) (lf 1008916274136809536) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 7305793433487435923464) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1126035162746568894) (lf 990895278289027120) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1564833) (lf 819747494782369816) (lf 1564833) (lf 1564833)) (node (lf 4094074909) (lf 14966390792) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 111060070252556) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 107764756545596) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 115461874925636) (lf 1138821)) (node (lf 4362346513) (lf 524312) (lf 4362346513) (lf 4362346513)) (node (lf 96716463925156082222497824) (lf 122605478903828) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047274535) (lf 81370840072212) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12349415560) (lf 9150404808059149271080) (lf 12349415560) (lf 12349415560)) (node (lf 1053955576127045770) (lf 12818645040) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315699) (lf 134148203610148) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233932) (lf 117660831105076) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 102816619585683) (lf 136347495432244) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206611) (lf 630578717038575624) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315707) (lf 936842186350526506) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 702640711002193936) (lf 12550627467) (lf 12550627467)) (node (lf 35737953443865) (lf 138551887888456) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890928797) (lf 76969035464716) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326217) (lf 1098992666072973360) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 13959495760) (lf 1409359877)) (node (lf 3557072901) (lf 7379454319987958022172) (lf 3557072901) (lf 3557072901)) (node (lf 11953868501719538221060) (lf 1099000914557960212) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315742795) (lf 6789203541226405904404) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 107212852920344) (lf 11476885643) (lf 11476885643)) (node (lf 4093992997) (lf 119858042454056) (lf 4093992997) (lf 4093992997)) (node (lf 8781650092016033906830) (lf 12348547128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576213) (lf 1098979471933243428) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 1335360) (lf 14161240211) (lf 14161240211)) (node (lf 64324987412501) (lf 1008922871206674484) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672278) (lf 936823494652755976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067180253) (lf 114360618450986) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230805) (lf 900799095143563280) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001394393267) (lf 123159530176596) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 93467883945996) (lf 1827031) (lf 1827031)) (node (lf 3522845) (lf 9002857882564526833714) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 8264979100320919928860) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023109831) (lf 1826852) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371817700) (lf 111060607123476) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3154255887) (lf 10940022812) (lf 3154255887) (lf 3154255887)) (node (lf 11068532865974057385996) (lf 102266258800686) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1008921229322158224) (lf 1004418178778546244) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986667575) (lf 13556596772) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702747794) (lf 14228676692) (lf 116558702747794) (lf 116558702747794)) (node (lf 30239992635415) (lf 954865381221597242) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072629275) (lf 74773770403848) (lf 67626072629275) (lf 67626072629275)) (node (lf 974959) (lf 891813885987192880) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939732) (lf 116557896908816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124085) (lf 14965792816) (lf 4094124085) (lf 4094124085)) (node (lf 106994141370981130044981282) (lf 97865930522636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440941) (lf 9002893914660080746552) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999399) (lf 123155772080156) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 945860936517435434) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973843152) (lf 11408850980) (lf 15973843152) (lf 15973843152))) (node (node (lf 44531361882121) (lf 11275624488) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176664227982) (lf 8043735274921919152174) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206032956583854226) (lf 14094426194) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712122612) (lf 891803990382477350) (lf 16712122612) (lf 16712122612))) (node (node (lf 31337759285257) (lf 1135026963804553306) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 14227767360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 7674737322161552801800) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 891820483057057840) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 1116985074618007576) (lf 1564827) (lf 1564827)) (node (lf 139100906021021) (lf 860268902083624972) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 9002947933666353479692) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 891816087292264508) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 134153572876356) (lf 1138823)) (node (lf 15100813469) (lf 13422362648) (lf 15100813469) (lf 15100813469)) (node (lf 96718788228421268019740704) (lf 1004400583371014164) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911015) (lf 765693303735009300) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 123156241842243) (lf 2885787659) (lf 2885787659)) (node (lf 7181131819) (lf 927833887450071080) (lf 7181131819) (lf 7181131819)) (node (lf 44535523139655) (lf 1004406082942500914) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867123) (lf 891810587452260388) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1812111379) (lf 138549404860468) (lf 1812111379) (lf 1812111379)) (node (lf 1089971177395601554) (lf 963880277192015924) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319253) (lf 8117197971152999383048) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298289549712696230074) (lf 1098971775351783466) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537050976269) (lf 756683905725431824) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614297257) (lf 8265123239698251857992) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008927827197329564) (lf 891789696731217932) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3490065) (lf 852016) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3342675) (lf 14093713490) (lf 2483134469)) (node (lf 30239724216359) (lf 95667980976156) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276696404162) (lf 122607492284452) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16846266603) (lf 7674647256766074994708) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 1335320) (lf 1155085) (lf 1155085)) (node (lf 7315365931) (lf 9150539916047970631720) (lf 7315365931) (lf 7315365931)) (node (lf 53331750412305) (lf 105015709335608) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664461525) (lf 1062952873400696868) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46730922074131) (lf 117658683621440) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339638464533) (lf 12214337590) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 1098953083654012936) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664527037) (lf 129753781469226) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88521223348365) (lf 900799095143661584) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 123159664394326) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600452128) (lf 801717702841729036) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522847) (lf 9002902918560800620594) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 10469507100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 134153237332004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 9932963860) (lf 1958123) (lf 1958123))) (node (node (lf 9731956871) (lf 954870333855924252) (lf 9731956871) (lf 9731956871)) (node (lf 25841409253391) (lf 927837185984954414) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020455122562727954) (lf 1062957277017636932) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 1098992666072973348) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 16644595832) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 109963645616186) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 7674674271766769500168) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 1062950674377408560) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 136349106503696) (lf 270363) (lf 270363)) (node (lf 8389107771) (lf 105012487553032) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 828739304229896204) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 114361557975096) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40134926082057) (lf 3342709) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128485) (lf 783718698434543656) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455598217) (lf 1098983323848310826) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852679251) (lf 97859890708516) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907356971112272592904) (lf 1134999476013858856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 35737416622121) (lf 12214255668) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045651) (lf 1099000918718709842) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712106168) (lf 97867675353126) (lf 16712106168) (lf 16712106168))) (node (node (lf 10330428900450345582600) (lf 1135030264486920288) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279136309) (lf 16643981376) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057749) (lf 8117504215927661133832) (lf 68725987057749) (lf 68725987057749)) (node (lf 3187075) (lf 107759119401008) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 4295393304) (lf 1826967) (lf 1826967)) (node (lf 138551150198940) (lf 105012756086796) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258149) (lf 129751768203276) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 120958896275516) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 936857581124190278) (lf 1204363)) (node (lf 303139) (lf 14227767320) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1004410478975811604) (lf 614467) (lf 614467)) (node (lf 1108016365720617126) (lf 828743699055116308) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5033385995) (lf 89619861766160) (lf 5033385995) (lf 5033385995)) (node (lf 1053944579064422562) (lf 1134999473396121640) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912858300615) (lf 12819251250) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528306044981) (lf 97863514603556) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5570453523) (lf 1008906383028650038) (lf 5570453523) (lf 5570453523)) (node (lf 31339638579237) (lf 13825065012) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 6567707497755597504520) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329235005) (lf 103365502009386) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85835946946058649289785356) (lf 92368640737296) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 136351858475176) (lf 116562057658446) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232471708) (lf 76972793561100) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3375385) (lf 1098999263142838320) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 10469408796) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026937276495052932) (lf 122608163455012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 123158389325848) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315267621) (lf 95661807009838) (lf 7315267621) (lf 7315267621)) (node (lf 123709085573321) (lf 1004418178241675324) (lf 123709085573321) (lf 123709085573321)) (node (lf 1117027414004498644) (lf 990899676335603748) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46732801155093) (lf 136352529055808) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299813) (lf 8265042165009354391606) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553951382) (lf 7231889363602151653384) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1139548161054703804) (lf 846774590507466800) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 121506840682637) (lf 1134986279256588304) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227824150620029082) (lf 138553095848026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890896033) (lf 891789696731316236) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309861) (lf 9003001997752602951730) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 1134992876326354972) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 1004418176765280294) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943823) (lf 828753594659684388) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 1134996726765027356) (lf 13892706443) (lf 13892706443)) (node (lf 91277957943849737030778894) (lf 8265042160611307880494) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361361107) (lf 14966898758) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781943) (lf 15838576676) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 1008919577168183374) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669479) (lf 8043735281518988918842) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 7231970428395444469768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 909830483788398640) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 900805692213133336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 882810539452432392) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892547) (lf 8117450174931155845132) (lf 1892547) (lf 1892547)) (node (lf 3162419) (lf 120958627840056) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061833) (lf 8264925063722461151272) (lf 31339370061833) (lf 31339370061833)) (node (lf 114362699792520) (lf 105015977410608) (lf 114362699792520) (lf 114362699792520)) (node (lf 7718199347) (lf 108856349163556) (lf 7718199347) (lf 7718199347))) (node (node (lf 114908697059469) (lf 107214597963828) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288670225) (lf 12482723892) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 1826920) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 7231970444888118886438) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 756683904919994384) (lf 6107389979) (lf 6107389979)) (node (lf 31339772715033) (lf 1135023662652096576) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492372788973043740) (lf 9127657480) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3293443) (lf 990900775847247920) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 136347495333912) (lf 1318945) (lf 1318945)) (node (lf 532543) (lf 891817738975625228) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 81367081975828) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 9003002003250161090620) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p27725 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f8c24885550ab63f7c38d873d12b501e684887c31ab242a47f285ef0bae174c03c8fcb0c0e3aac7f1827d091e0b2c6ea80490a5a1ee43bb881509a604747eb452d843e08cc164834301963f140e18e3e89a71f0c6ac846f0bae174c848848f092a1eec3bc882b097a057e07480c6823b428c24f84671fa101e684885d70ba601e424840eb907622443cf407980f242a47f2881b21221f0c6ac846d2126202c3bb88150856175c2e985d1091e428c2408b850a4214ac268855d09b204d45c380eb009a014485640eb88561f0c8548fe521223564236909310161ddc40a90a30902125440687790f16175c2e8906d1fa203ac22b815d00d601f41388efa81d71f0c6ac85d70ba232c465a8cb31fa214b422b84a9107601a4035878903fa3bec3cf81ff04e205c403e4079a1523f9440d90910f8635642369093101a1de43c5880b0eee20bc40a842b0bae174c6578cb3212e15142aa90871fba19dc26b84d30012057c08e848f21463f5c2408569170a16242c3858114c22e3c5c582070ed616e4844885301d61e1c03c87a302e1425e84885d70ba6124240dc5070a0213ec71f8fdf1fba049c40d50938bde175c2e984330a0213ec8508490a12302cc05488699e3a424c6ea481b8bae175427984fb213d1f0e84b8fe31d561f0c40d8dd5014e21a240dc5ef21523f943e186071f96206c84888110f021efc755821f2172007c2ec85d521263c748528233058e0cb47e2909b1f4d425e84b8eaaa123106c21684f3212142c62eb85d108ea115284bd0970f873aac3e18fcb214f181c85347c39d5600fc20d821f21523f942f787c3008638fc1a1908f10221e043df90a504651f0e755803f043e1f0c8548fe50bde17642eb8029216220443c087bf214a08cc1a1832d1c7e04947d350b18836423c21a8e3f09f6049c7ee50ad88ae3f423e1c7c3215a3f142ec85d3196232d475580371baa42c478e90b7054542c63e190b921623f8a85cc6071d5600fc7e550ad8f863aac01f8fcb0c0e0b247f147c38f8642b475550b780ba016c00690b3216b0ec40fe50b3837a040c06150b1855a3d4a856c05f1df6088400c90a91fca17bc2ec85d504ca08cc19f832d1f8a3e9c18c83ad10d33c741538f528f873aac02680611fa21ee43bb87c300be3bec110860d04ca090c4348f1d05aa3d4a434c0611fa21efc3c08811083a17bc4348fe30c0e3f2c22f843090d3174c2ec80611fa2183402f8efb0f721ddc3e1804d0442099412182d3054a09141a5885d083a017402d90a90bde175c6588cb510d2116c2318fd7215a173c3178fd50922064c0fe810905120242857c71d0d5142b600c8fe50bb2175433c83171f4d21a63dd877910d201847e890ab8c1a1892854ceab0c0a429e7f182bf1ea5206e22d881aa14b09dc7a950a3892a127c7e8860d00a2111a850cfdf0aaa3f7284ec6e102d60daa84dc3ad0631424e1588eaa9037206c84e8fd490373f8484990a110161ddc40d841b0ba20254011801708be3f4422a8495090e18cc78e80a71baa3aac15e8f52a12700e40198dd51ab2424c84d50a1a1423f943028fe3212e3aaa850c41b0bde10d4279908f0a0213ec71f8fdf1fba428401185d5003e13bc0c884ed0ba2005c0078cb1196a115429a80df03fa06ec0a9509da13a42867e8845f1fc1427e7ee855509dd42762e88023002e115424f909b9fae11a47f0509990362214405509785660b2c78e80a71ba9425600b800f0119424e00b800f020a0232848c41b211e38fc00f800f085a10c428080391fbe37540e2814ca11f17fc01e85070869423627f811b0289422e370816b0a7d422610381df0b721ec4448884ea10f15142aa8fdd084219dc08d84d6a10b05143ccc7bd10da1e62841c049087542060ae86cb02ea1bac83fc7a510b2220283ec65b0cdd055632e82ee829f1c242b1409382aa00440a7409181260034048507b8b56171a83bc42720ed41e683a814aa0ef1914059848ea0eb048c09081fc906720cc3e144ab8cce12aa176c40b05d941ce2d88667095d413e115904e8f9316c425547858f0a1f22838c885103541be3bb8814a0d32054419c88510cd20762119068902f205c40e477d8efa20ca002c005000241b63068446a0d71de443447e38efa1f8a40bc779102d1f1644387c4a0d3182428f843e85d3102c1745067910a1f0a832c8550f2b21bc3ca506382ca05a4014416782ce058c01450618e1206242b1505f819e0bec07d505d80d60962444c7f11122222282dc3ff0829416609283168d8701fc04280288d7b1b0c2ea86bc86ef416482d838d06ee280a82dd05916760dd450a505987120dcc1c38a08a0af36cc6d382cb1e2936ce15f82bd054e36ca82ac22705c20a72829cedf1d0e0b146cd4b4f879e2d3a828cfcb09ea3f72827c1250d0e0c5a826c1e303d60742825c18503121242824c1e503da07426b8c45f08da35c27d4c35707393a8e7d48ea320923ae418f8fae9f533ea419a831d06623a827e3cfc7066a0cc4747504986460ce474950479cf60cb479f4ea39d463ea67d48329067e3a427d4ceaf064a3ea27e3ce79067e3d62751cea31f4a0cb47e35045870e0e24460504380c6019c0fe5041809210fa686c04702a500d601a8d0d005a00c46c14d0d806a346c01b8d0c806b00bc01a803b1a1d0ade15b82c30592399281fc2130825) (q (ReplayFast.packedGroup 6 0x22443c1483b912220ea411c89110451fc644887f08fd722443f5486390da21ca0c0c8790301212643c8848905b21e4416481f90f2207a415c88710551ede44287b68eeb22143ba482f910a20ba3a8c8950ea12186449875090bf223c3a845cf90c2173a42ec85f0b9d1ede42e85ce8f6b21942e747b390c6173a0efc7b503bd1ec63db81de8f4f1ecc0ef47838f62077a0c0c7a70301002e3c1800a8eff1dfc005477b8ef6002a3bac7750015146e025851b087d0eae20083aa8aa316942a8452f8b4e14ba298c5a70a6112762d4849c893716a424d4485883e1212244c41f0911135e21084d6a223168c2dc45b58b4616d22dbc5a30b6d43e621190f8a1eb16b487a50ed842643b2871c40721c510f6211843c829f16b40a745c78b56171a868c22721a141062119040942b08a450a50c9880e432286cc42921b1256e3b9895aa12f109c84b50a18d2242827f1c4271fc5423e20d908e8f3f085c3cf50b180c242c21d4c4010751421e21390868f13108c3c450838846420a78ec5ad1e3905562058154a0c3162c83042eb88160baa257c5b1095d0a76114829c854308a4150429f84520a7a21dc4230875157e2d6855e8873108c21c443f884610fa21bc423086d124e2138492891b109c246448b884e122a82cc22b20b112b62d884ac86d310241b4436d88120db21b7c40906dd13a621484e88787101c1e143bd880e0ef21ddc40707750966113825884ab089c12a425b844e096a151c229054541560559054862708ac189431784560c5a278c42909e113ae21484ea84a7089c1294457884a115a2a1c5af0a8515062d785408a7f16bc29f436b88120daa18dc22b06350c561158314863308ac18c42a584520a9222cc42508b11156212845488a310942284453884a114a247c427091d1246213849089df10a4277453b8b5e14ea29ec5af0a79170e2d585c28acf16b42b345638b5a158a2b0c5ad0ac115962d68564a097109c82545c18b5617022e2c5ab0b8943c621290f0a19f10a486750c38452430a845c5af21151e061158780a13b102484e481d80962072887c65d0ce14436088806304ad442e0b8910990a61e8e43f87a2a20f049c0a95105807a10ca41fc859107d1fb643f87eca207018c0fe51018cba19b287fc0711a8521d63538433102221d2504c119141143f63cd8874a1f7186c37850f98c0e10fa87bc64b0c9a17b287ac191029d43ce02f806b08f90b9e3b382e703f943c6035861d08b143be07080dd005110ce20d8432a1db168c3b985b8a1d738a47b381971b8d43a687484ff09f6391a874ce530a0e403a873c7090b161d02276c42909d9439620580d902a91ebe3b7857921ba081c42d81a310121eba547c213151d438e38583bc8b7b168c2de443d808a10f2870c6590cae17b286fc85310fb21fc43e50dd8b46081c2bc85b887030e04501ca0313d20df44f34a0387260e0c5454381872a0e041c88a02a1b7017c021808a96a71d4c39e4a09883600f40a190a9086513b634884ec93df28244f74a5d8852108c2934a5196a629741e48a50967716bc36e844b0a8113b609884ec951f168c3b985b9195e416a50ac4270c8a17b21dfc407077d2826504838f06f62a3a504ca9d06fe2cea4f7ca0913de0de450a50d9824e13ba86bc015003a022a86ad0cd21a1434e76c84f51d79434602f8258a19f16b42d784e8a19b186c30b8766861308941844b5387aa0f845a942cd85860b346c750cb8852049c27650c98e160efa7c3c42909d93e0e435878d909a1e3233dcf831f0e125c7c74611819e0b721a8c6110cf60d442e782450f0a21921e0c4070781431e203870b078143160c381d0a187191405982a2a1831da434e872485df102c17750bf8bea189a85ec2eb2177199433085ec885f106c21745c7898e171a587c9c1017a298257ccaf92026119c8014af988da11848134af388da17d4219437786ee27d44ff8af307262be24ffc37b07062c3a4fac37713fe27d41be89f6a1731d4c37a50b78bf610d2408c84d10211e6e426879aa15b181439b86baa153204c3cec7fb0f39429e2e985d50e2d417630e905c882b1dac1ff821307c61052851c76d08251f7e0668766822722143ef410d82260794086501ba14618042fe901aa1473b0c2fc8ec4a14304c4278435388060d4a38dc71b1019256e1ff895aa13f00cc218509b884a01940728458a12f02a424650938b5e418c014818303f942463fe87d591221f523d4c88d0f51033638387050bd90326064800f0199095e1138256a10f02a4247505d844e4172255c5b101ca12aa7f1c0a909213c7638684df0ac532ce2d1821312b616ec657c80510af216442b495b8426105a40dc04720ea00a21d4c70302fe0ea240ac4070e261f0e32b87668f3f16ac2c785c28f1716b420387150ecd1e26025843a8f0f1acc3a047818d2204c418b41d58d0217b436986be83a7074c0f081d48ef30cbc283811902891dde2fb82328e37221c3c5407980f23f8208ec047029501e675590a70f863564755827d043e04748548fe50bde17642ea807904660d0c19f832d1c7e3f147d3812506320eb478e82b11baa1576023855b8386052a03cc7c31ab23f2c236811d00f23f5420f85ef0f7e1e0440884308a5b1c2c3b344d38392032a08ec0311d5501e684890a91fca175c2e98079083610847e58fdd0c0e) (ReplayFast.packedGroup 6 0x102c914523b880e102c8b2523983860fc291bc687062948d61e58b04a46707140495231803e0542917c409073934360e28d0ca45b1a1439a86c0a457072c0cb8a45947628e41e68a44a453029c14e50bf88be183485f5227824e0542912c8630f79488e022843ea4431cdc1f9437f8d0a43621bcd22106f20dfc4fb522193ca0dec541521f88120e6290ec75f0ddd486e204840b00be094a4ffc4c513fd48661ef886e88031004380885e8fd71fac3fe52178452089c175468b8d1e1a2a393c7010e4d48563049082a4271abc35b90baa4230864266907aa2e7034c8b9520f8eb619b2906c6cb02ba14c2412c21101a220942de520b83261c542b146f38d661bca8dac76b2369482606a80d70051447e88f8416a40f1b7c1b752058ee6480a8c4c211096e4622901c211097216f2900c3ed0526459a8ffc15d0d9614ba3fac7ed0fe947f613c8e8aa3f7180c21951f98ada2ef28fbd1f723f23ab413a8f54a3f30a0c13e8e78a3ef350c6ad82771a551fbe2de91f30fde216a8fad0630a81206e05382291035479e1c191e6a3e70e0c8f8c15b0d9a0d528f7d1ef05960b1474551ef9b920afc6cf4fa19dca3e8415e8dfaa0a7414c8f782cb057e37128f7cf99057a37da8f6c27b1f2d150e0b58542a3d708340ba51e98d961ba28f3c15b23c504be097812b03f947960ae91e38ede4576106915ca3c3003400b80caa3bb082c8ee51df842e163c2e251dd87be1db41c38412a3b7101c0c381fc978f061c1e049d9978e12dc4ec51d9856230ca8ebce7b1b760ac478451d588e60a2a8d6c1612359474e1e4913b852644ea88cc1b920e905fe14983c90e0605fc88c83ab0fe61ffa8e8c0a7239f18ec15050c787de431a3e5c21322311d2614983c9059e1f2c3e887d510060b6c3a4905aa39b061c86451cb8d0e1afa8e4c4d90a7d471e30286baa38b013c12251c380e605d28e0c643054546fe09c8201034546f637f8726a377010c04648258932209442a43a9860e0ea28dcc125062546de0b58540a36b44448328724a36743bc17751b18852109c2b051af8d0e42b28d6c6cf06a546ae00c814a8f4f1e9c0ba51a98aca07b43e447a78f461e9a8d3d06b10b9469612382ef03e60db2844c0e52111468e835880ca34301b411a828ca33f085c2e2519d809243e28b8c40722e1466e0218af3005146667fe8e430a0e3f9a8cbd065222146560f68110a3270f848c651918c32115a88ac2132229463e2e985e30d7d463682d81a523171eb4402518981a203e28c3d155086546160f2907a830b093c18780288307060c0c286c2a12703048495183830606140145181831607f28bfc15b02e9431e0c390c6a2fb060c0a381cea21316f48848176a2f703940aa517985263c228bbc65b0cd945d636c8766a2e7195424c51718e1e0efc345c68b0ecd45be32a82daa2db189c8b5d06b0f7545a62bd876b0805459e0bd87010755459631d829e9b5b0af46d65163a0b61c9c8b0c8650ffd457e14983aaa2bb16f48848174a2b7012421c515985d20bbc33082a2a2af01b408845b7834a1ea442885b6a2ab1f0440951538faa1e428a8c413216e05d28a7c0d3093545362b3856509b2167a8a5cd991b5a0a9c6e1514985f6033c8a25147808e03128a2d05b223e03e28a1d0e10ce1450622a853b02d944fe2588672a27b0b2c6d6513b82fe1c0c1d5513980be095a89bc607086d44d688f905aa26705740ba5131842e16442e2512f842e41ea896c1890ac944ae30e8456a2531cdc295512783261c542b251258eb61502891d1192243201442b85bca23f1e5c402511d81b20bb288dc59121650b4682d82d10fa2200a88cc77320b5445e06c909ea22b1dcc82d8caf0805444e0bd81a4a1ab02a406550bd8432170a264c4c9043241ea85bc7a5100942ce10b85c2a147208c3c8509f8cba0bb2844c66705d90b7632a82dc8f571e543d5506d8efa203a832c86510a1417e83280faa07f201442b90ec9967217c4274af380b601740fe47b38efe1eca430c1df10c127fe32d84ac93df005c04548758bfe21d244ac0d101f5224e32d8670912339f42ff8e8e911f132c339488d8cba0baa445c1310d220c62173c40b05cd221e2d1908886a308841a84885881642f243fc22721a916e63b785b890f30ffc65947c380662bca383c7070f850b3616482cc8c231014308487386ea27fa1c0c38113dd21be1ff90a290db106c85b48598836427a426c41d20d91dde10f8776908701048594779807a1de22ddc6d30ddd105e1ff841685b7101416d4487841e417a201c5a30b750d562018354848b0884122424184420902121c22104850b7620282dc85b3101416c441f883e121a16fc40505bd08ce10f8232861b0894186430b844a0c2a404c3ff207d104e1ff841288230ffc208440f87fe103a218c41b086110b620d842c886b106c21a44d588421352223c41d088d154e2d28552893316a424c47b190121ec2403c809100d1fe640487f88fdf20243f747dd90121f720efc85903bd1eb642c87ac904f216441347fb90b2210a3cbc8590f2d1e9642c87a480171fec00547c18ff61f023c7c7fb0f1d1f963fd87e48eff21343bf4835909a20d2412c86f10491f4643787d0907321fc41c47e990fe1fa241ec87f10792196446888a8fe722343f947e7911a1f9a3e6c88d0f99217e448885e8f07))) (q (q (ReplayFast.packedGroup 6 0x97c157923d18c928d616a8c128ff71efc40884348eef101c3bb8a35182a0c9458083a70ff528d619e8b208eef327c3bb87fb09fa141c2818a35157f0b246804a3599ba31dc6378c750c0a48b23fdd23d18211dde19283a7080e2bfa33ac7710dd2105c2a9c8071105026e3b8841680a7088404d8053001513562a384d6813b02745f89243080e1024205831323720c5400f85e30d0e0a9461884d507e631246208c0d09fa1d64203876508160fc40e4906118a214a439e9255188a151c5af829315dd135620385e308160a946188c571892310460684fd012e30f41a084d505aa30ca26ac40708162b1c55e8abf0a520f341e58acb0b2628d204ec305013a180c3008bfe8843097c5fb43fd802e031a18dc04124a5031600f80c4813b334401f8c1d2486025c04e837104c20ff46119265185a306427d867704661ef4431831a87fb025c04e826119a200fc19b82330f7a218c60183fd180e178c343877719250ff62838c070cea0c6e35386e5195102766688c1d06360ff4613924324ca00fc6828bd319de0d0c04e823287fb025c12f825d08120e6463e409d8cee13fc08d8421012e08841fe87b90f7e1ef4417879b10c6135426b908d02861a9c35486cb02ba1bfc2ba817d04021da437590811102013c3fd81df0eea02742a94c6d89fe19dc8574c1d880e10248dc4beb84662f6612f826118f91dde203840b17d50c6e203840923720c6a2a2c4fb0d4d0c6e6138c1d007e025c1328cc90eee1efc408908f080e102418d923718150c6e01f809704ca1ddc3df88110f36151418d84070812102c05382a50bc60c5218dc41b2486101c2048c6f18ee046c27e8687028a1f0c219831b032a2f642348011003e03140828c6c8a8b00fc04b82650eee490c20384090a8a48dc67a4545812e183c2038409023613f418a86750d0e1512664c4070812102c1a18313062a007c2f18687054a324e63b8631854e324a2a2c41b012e08843dc882f0f6e135c31886330a8a342c92a8ce6983b0c142038409199246e45ff8343183933269218ccd08422ff404b860f04ca0c1411084070812102c18991b9062a2ffc08a801f183a19d42f1803b09fe0a943bb8c690f7220bc3db84d70c6218cc2a28cd724aa332266ec407081618ec5f54cc580a2331266cc2bf0566319266ac07b198f3e0c3124cc5892e111a0bfc2f302fd205e40b841e98330ce41a18c189977147c0a84bd7807e00cc5eb4cb7966a0e0c5b4471b806610cc38d807a995310241bb4c618bb6193a5edc4070812102c14f92570539025e04b8bdb18c217dc2fa8c4098c333543018c5497b7025c5ed8c60992b071c0a64c8582ba47a45f4d07f02e12f7e31c908697b72f6c626437986f22a025edcb45192a2f6c5ef4a098a0e28225efc75f17be1bbc9174be1807e49ac119407d80a201f25efc75f0de249645944bdb968a32545ef8bdb17c233f401f8cdc97c300fc64a925d19c209f42368cc697b7181492e8be917b62f8466c926d190a32a439b927319752fa63028be919b249b46478cb70e6e3314939c40d16112f6e5ef927304f62f6a939c45f24e300fc663c2330f7e20442184bdf97be1cdc65c82bb19052f7e66a925d198e18149368bdf00623372936c4090ebe102c02f8cd904b6177437a86ba99bb183413e846719b9497e2f186ba992b3134203926d192a0c94682925f07e63302937c00d0032054292fc73719813366143921a97b7097490d825d0812497c13b827d17b5325666c8ca5080e48ec63382af24423252936ccd9065a31e4153923b18cd49ae3dd9263a0d642fa8c3d1870465469e3068cdd980208ca66cc4070812102c64cc3150626177400c825a97ff101c2048cd9246e32625f5c0a705492d163b1866c84472ffc406409798c2497404b85ef0c12181c20584090ba2095412e825b00be101c2e98017054a175400c831b168a013467e8cdd080e102c1528c71189a119c0188d050446183420e8beb193e0cb43bb87b920de1edc42686330c6212542478ce497d719e464f4b4597d62f5c1598bd890e7469c3134097812e21cc63049f58c66107a439c4090ebe2f9490d82870dea0ddc658409798c210243af809710e6309c5a286f5196205bc4fa4b45a43e3134439925d19ba32249179263087e012415e8c0290e710243af881d0dde0e743af86ef081232c492c8a2710e62d125eac011087d025e036925d080e10242058789210610ec006800f002200ac129825b04ba176c2ee82a506362f5467e8cdd189a309c6388c9f083a014410f85f7012e0cac08c92698eea1ee411952678bb6123a932c407081248da931c25d080e10243af86e50dde1ab418a8c2708b600bc67e8c9f189a1834195916d8bee45b43bb52618b52034c0ef525f873232da603c40708120c52600c7bb17ff41ac3124bd5880e102c1528c0717de2ffc5fc8bd517e23004233832b00a2123c3bb84950f7241bc4264c01980e2fbc5ff8bf918022f545f88bf5083a0894195811900a202843bb877f0f7d4976204840b24b71874035825aa4b332c468286e719f9495e2ed801704b5495631c8fe2a4a70234928c0170189493e0308456a49b02843198488a4971cec0e483f6a493065438c83f6a48f101c205863b21f2003c15252458c1214648205243880e1024098869106354906022843aa47f1314088523d880e) (ReplayFast.packedGroup 6 0xe348f2455b8a8e43f431885f70ec207ec2d682ef10c2334c01f843312a2254c5738aaf13a6202c04182f5105e156c26b8c7a972333fc2d785ad0b6211f4878828b155e218613b826518b518c62d68b88809b151c65490af180a33fc2fb8c290b5616bc2d685b121fa18c45cb8b9110c2114c664804d19a633b45f384b704fa1c6a430c54719da218466f4cc98b5e16c4609463199fe16bc2d8847909021094220863100c217742f0860b1991156e023875703e204944228029014e156c1e04cc9a1fa011c2fb875703e2334c652803f19920994405880d105e41ac26b862719421b940928845215a00a405383c0a1fb13d466950df89ea2b32850d0a119fe17dc857927119a5436e28b8c22a15f207461450a1985232a467f827704ca09f46028c5b04ba42045eecbdd020a436a840c7610ce141fe3039082a0db17dc13b8624892716b42d880a9092540fe67380ca9a53117c6694d1f9952301268dc1c307f5342e1c38cfd82e242dc2094cf58a1e30b2675c60f0c1a3292673c01f0295339660c8cda99c304940a54cdb8ec219b22a8c4970aa133668d184328c4318844064599832a1c642cc485988da216266bc60f009e09c41214cd18bea332262bc1c70b5616b428e8c56999b18ec1514cc9886233162348cec995714446114c5d8c661eda3bec2130ee640fc20b467d8b5616b428c867d0ef921862d685b108c6125c5c8454b8b5e16c4307860d18ba43c466d45498a9615244304ca9991a0af46274ca58b5e16c463190f119bd328e02f808e99270cb46504c2b809643e2436c5ab0b5a15cc4364bb9985a33c2436c5791775135e2a384d68c4341ac31048458d0e210609283188ff332f41928c5d1956326c1ab904e8f6316b42d890968efb49142d581e903e216b440e8c2a8cfb1ce42ca455180b2184c223441b8cee2ee484640538cf21e742ff841b065e1de408c86a90d4e08040be867d06160c242ba855107b2056c42088450fda1fe43d891f300a6459a244c15d041a1dac8859110800718bc418877d103e203c244800310d932263ab85ab0b5a16542cb81c90e7d31f62898c2c98c317446304c77964e28fc2b78b2498eb1cd42d585ad0a3a165228dc6070a3531be23b924098cf16b42d880b30c8a124a62bc7390b3131463438318989316b42d8848d0916003c2e9843e988b16bc2d68c1c988315bc5114bb9a1fa1aa25dbc0d322dd2e862d785ad176a15b45dc49d18b5e27442d785b1176e12dc5d04bb78b5616bc5db4c3da2c21c92618c45b0b5e16c467f8be708da119c6698cdf08a6114400685d10875308e2d785ad184530b634290ce9857072c2cb4c23824e13aa60ec4292141306e1a18232983316b42d88c158c72122a609c06108a51ca63b5872898231b2c0ae87710726105c40087a3107a21f40ba853108ce1baa606c71503260f02605c76d0dfe458a33ec67d0e020c2a603c22705112fee035912a8b73168c2bb869b0b72437c3744bf9850618925fac3a505452fc61588d4097df2fbc196832f1a352fbe68f83431a512fae377875b0cd52f9639d8ac696671c242af4acd8a8e2eb2563c63b0c9d2af631c848e946b191424847fb85063a3a3e2c5950b3e06242b347c38c1a119c66247b38c1e47123ccc357062d150e37085428eef174c2e8849f08aa005c247463188a2116403084808843007c065423ba0da10d2110c7c50f750276626809d0442334411d8421193e18c4192832b183518c66608c9f0c0600fc20d84f315de1efc3cd88110866116c3188119028a065467e87c308d22f946068cea8c63025c203840b247a30441d38a35157910865fa8bfa847733441108c4d013a08ec31887b3084118c62038c03247a108491087768843180c01f84f30ff6180c01f8beb012d0b5604b8b5f18e108ee6268cd10c0600fc11084f3013a2b1c5fc8bef02320cac11d8c0b05aa1e64318423b8cf20cac08c8097084208ea563cc4d04422b1c6048acd0a552b462a986e8959b101c9254ac79a0248f466c47b397e230541a18ca48eef1ddc615832b19451dde3bb82b318211dde19582b318cd18c62038409046609741f986b307350b562798407081205140ca83f50d660e72110c22119a10a5e00f80c6852b180433c82330612044c3dc423b8076180411d823284431ddc626809d1806088414a8503184d0a561108c2719f2141c6038d04847308148c64221a47a0884608923d18ce0cac11c423b880e1efc3de879b10c6051492486a88473102c5858ac705e63192110c22116663054652834318f2025c20582d5158d08865998c1317e20884599863084430464301803f0836025c1108407081619e43fd8233159a08e411d823715a20a5414b87b298270a9c6094bf1865a0cac6164b33880e2fc459982b307e61cdc6154b338142025c20582b318320cac08c8acd158e180c01f841b044208dc11e9268959b101c204840b16660a4c5664c19880e48846514bf197e230241598ce4981b041418d4c09880e48825f8c2b317e20a9c6484bf18e6e2fc226bc11f09ad301e20381c90e720fd226bc67f09ad1dde3bb8cc097ff181436047b5812e08cc12f8c7e8eef1ddc601423f812e0884203840b047e08f43da87750c5a02541524bf5855e0b245fa923b18111dde626809d0eee33425f8c60517a718e43274b5f85aa3222577c0970466)) (q (ReplayFast.packedGroup 6 0x442c2de4531888614c2810c2132009407e0f9810aa01743b46578516a00b1dcc89085169f073e0c03d40c5838603140a55001839203227e0c12f09e13ee63ad86ee9f6f036410a81109f43029c0634ec783c207b40854e5b82520c5a728c3c1178e063c0654e4d820a38ee02080c6894312848434e3780c21152111c223086138d671a82c30582368271acd93058a3ada516ca9f07da28b26bcc0d91ae7085408544938232124a6b7c01705412bbe171829e883713fc20d47b595de1ed26b6c20d22111d2617987489ad31d543384185845606126b3c20f22892fd61078bf4909313d44244c6d868231b214ac32d052916e63b485b8904b12dc4124be18bea2f8268dd1ef1f413456107914890ff486c43f48bd840e22f20d2c56f03491fe62fb87f882bf17d40af452d880e14b2684c40524c133ce3018cf28f6709c43d94809840e45a228bc77310110dfe28b837e93ff036c4ff4d038b5a4182679c03f0861333e0f081ed021d332e17982f111d133261f98cc787f6061c1e148598bea216226ac4ff09a932fe8fb8273050234ca65ec555092132b68ac829c993b1b848db43538d9a0d4a64dc585233d323605380a305d932260c4856298fb1d6c3aa869321c131ee034845298eb185422a4c7380ca07f2635cc6b13aa12d45d24c6b897212cc4e64c5f84fe0a148fe449d81a6195424e4c5b98b6317c07780f31b89317e68a80f11a95316e7c48d7501da37a2629cc531c720c947064c53867a0c9c74d4bf585f6103c848861097db085406b81fc88cb314c5f68bf508ce11925f6cc5317da35a42318d6c98a7316c5fa8c5308c9316e5f68d6698a72fd4237900088cb11948054bf588d62fd2624c45f08d23b1a61fcc3f08be11748194c3fa05611a4810467d823219f2121c60f048530ee61d832b06863ee261dce51065a38da616cc2d065a0cac7264c2d9c6a0d0c7db4bf997f23f041a18e3a97f30cb41958e5a97eb11b4230901e88cb11bc232900497db2fb46bc845f1add2fb6234845d1ae52f665ec809697c71a2c18c4bdd8b62036c0fe4bd5841605c252cc227084a187406648bd8ade444245dc8bb117a17b24bec205041e082c4be48498a8e135c2bf88491061284652c8bd5161604e45084bd5828204ec4fb4a5993ba28ec09f8a5887970f1c1e58a42977319c414588798cb2096a32fc65f0bd920d6103877323251ec63b988788eff029c15147758eaa1cf2317c219099a043a0d2c17d040e06922e6c76f23d1135601d83430835124e33c8308883b0d0c1978c3682bf117c882404d809a347a08dc5af0b5a15bc5da40958b5e29aa026c04d0092182421f80950bee313a04ac04d0c1232949228cfb0f62338c63e8cf10a8e046c6768c6f17ce485422d809510d633ac5fc8c8c823716b42d8815e812b013463e8cf10a3e30a408d84f3248a33ec3d88ce30a8e182465285ad0b6220d424985cd242a116c04a8ced02bf125c5d140958f1a012420e8c6f17ce3234028802f05061dfc03d809502bd124e08d84d4809b329420e8ceb1a52334c2fa8775195230a402690db177230146278d0319e2328410f803f0cfe124c3db880b0861124e316862f0926338a5dcc77518523294694804d19a6318c827884506ae17d46278d03196a00fc13d843110261f0411983310566330c5cbc3ad18e52e4634284f08eeb334c09b8ca51a5217d401e8433101a41ac6758625189e09dc646467d8076421411944eb820a133a21ec5f70c4904de09b843d19a6141c683443d887a13cc5dc443d826e13f4669413789e604dc2ea8609219e10f462c84ff189510f609b84f30baa433c3048b970c0e322460282cb1a0504de3b0813709e610f423b804521f219aa09bc4f3194a16bc2d68b91208204dc5ea84ea826f04dc5f184ff0cfa2fb209bc135006a13cc6248c4f00a2119c20e8ceb0bee09f409b8cc700f904de13e85f7043e04fc09b82330f721dd4671809918092e5e5cb8d0909fe33ca5cbc50509f233da5c8c4f3172230b467d85051a0d2e4667d84f919e1254e1f7874091d7070c8a34861822608943db830b0c5a2fd23fcc27d046518c691282328ab707142cb442d850e4342206c5e30baa193a120c03f230d01366148ca919fe16b486d804d18962fcc92a881d18ea311c6218c530bea13d4216880b105e135c61b8845048210343ab81f123a20f0439b8d1a8a97029c150440da09e0d5c3b081fb05dd0906614904f0d0e21141158ca917e6011c67f87610eae07dc0f8875d18760db41208c3f078218ec05382a1186a06148d28281081a23aa120c75d0a950136614804d0481152e37a90ac848331d467d404da14233fc2fb8c29195216b48578c0524aa156c026854b199600fc27a843310162034833906b0c6221843fc8cbd04ca0c9464d82af209e31ac1a5863b014e090415048618b5a49543028737190e0a9c5638c6a8c63152c2fb827b063e0cc43138c9b197a1b948d7455b99fe17dc86d875d199e00fc218880b20ce156c37a8cad063e0cc464e91af197d156e0238cff0ab6070c81f455ba1b61d5c0f88cbf064a3274422904f07820d2c1ab863b014e317c150860f04ca09061698240809b32a48578c05009a12c42a390a119fe30a43188b9100da04142ad886104ba09dc5ee48618a8e01b42d585af0eba16b45da8bbb155e0a1c37a8a23177a) (ReplayFast.packedGroup 6 0x1ba267ec387041604e41ee8cfca34314fc29d816908a9458e21484250a7544960b5836f2116442e11584290d2217b281fc1e322491fbe3f791a123cd4076020808e9e630d047704f25865e3a6a781c20d0276442c86e4ebba2c609dc12f8f02997f157c0c8848e8dd71b2c3754c4989b6422a13fccbf04fe47da5dcc0e703f916d634e876f0b692ae6350869d157116d62da885390a6214443e88650dd21d2c86041a98352193432e8bb8987f0e1c5944bb98ba6278a5cec5411e4a14ea578c0ab054106a632e81a915e22bb25cacebb18920a9c7984af185e62de256ccb9d172a1a8458e4a7f978a1a845954a77971e12cc5d449e3a35e142a427d02f2012117c80e450ba4f640fa0d4d197242206a2232c15d22a10b7e3528b28835306a428581a905bd11161f19020835306a43ad884f0352197423286730c8e278c56c8af10ee20f8c1058393088a29d24f8c9f105e229da4f8cad905fa29fa232c1a9232e2ee44f882f30ce6181c32d85d116da2ddc8868b6308ca12cc71b8c3f0d3a2c224f8c6730c0e196c32e910d13e12ee65dc908585e249f25dcc65d126129d61f1839310dd24c656a82fd14f5213e33988398c0a1bba06bc11101ae2ee2391c87d10ca1c8a284c50b13e506a60d485090a170bcc507450983520b7e32e89f28353465c26584b10cba0b7c0d489e315d106a632d893105e608343b5865116da2d8c58480d30b7a214c42788391046126c220844316e206a45b78577027e1a94285850906ea13442a18b36926308343b5865d0b7a216c4038ad523ba2b0a16fc2df1262278e1798b7492630b7c32e8ae8888b20043ff887d10ca1c8c564435187c60d161c9908485bf08343b589e304ba465c26584b10cb619742f7865113e20bcc5bb8b6d12622d8c2de80d310a6213c42887e910fa1f5441188650936111458483e9071a1a7439186e9057e0ab4324834506a20b7a4f8cad515b62bac57083e307264562391c69d0e45278e32e8a7513c60bf417889f093c7278c17989e894eb12c432e928114ea29fc53bc2f3153529d6106876b0b7a216c403927d14ee477453a528185fa0bc456a527f871a0e4c541527d85e62a52569d27d05fa0bc4569527d94f20bcc549487b90f649ee15382bf1e6d49e634e8a84a4ef09dc12f8d3aa01b1b9c8174c3f8c0a30fc806510d81121202882c2751db936ce89c910c84d30a0c13482751cc535061538d4088cb1194882828a8b5336cc2d4500d8c0a181c334900ca32f465c32e8d6d93720bcc4d541a98eb606a2285c20d0ed616f44298839027e15dc3528d6d08c2142a8cbc65d1d3f0c0417a8ad49d33162c8964be997d21ba273ac3ad053d382e3b785bc934f007c00c80e6932b382c4ca82fd05e2269a4cace0b132a0bcc4cd4e0b85fe0c0417a8a769c1305ac1b74729a32e1ca26c5c6a1027e384c15e8d8a987739d41558da297f338341538e1891032fe47048e9f1dcd126661d8ed71c160cbc74c41a7834e12623d2c69d0ed21e843d2886511021c8e391874b0dd13a7e19783431d3d3b4e15d82c11b3531266248ed2a4eb15ec1f2900aa4e73b8415e8df89e530e741444f2582ca13ba75dcc49054e3ca422f8f249893312475d526d874647da935c1eb06dd0d4e0ad8352a227081c1ea9112a4d30f6c81052618ede1fba92cd0b717a9383e3028fb88fdf08343f74e0997f2383a616cc2d1c11495e145824715f1494e3f6835495f30e74147411795f2045a697cd2f1d7611b4769409f813e07f2925c03f08693e0e0288f832155492683a816ca45f0edc0fe4de186960e726a9c16b06d908ce01f82329a7f00640464d219bf6378422f8de497df1d541f7874283b300c401f8d3e83af07243ba41a98d6a1bba0d3cbef1a420cac6a94177834e075c0d4417382ee07640b941a383b6068a916d0f121360ba290dc45501c20ba28feca1716c60e4c5c651f383161b0a8dbc37700f10a0602091b700823e8417442678502099c7314243a0ce090a6c6c77122a116a62d48d8ca2a3082c8a84ecd85320fca74bc32f1bf938267668e09065e3a5a8a3c0a5228d479605480c69d87222c1b74d1ba3ca346c22f8ec3058a36528f7c10520a528be4f58139145d47966cb82c51d95471602090fca36f037406351af8a96414a8d1c193078544ae0358256a19f348c1358d32a143019c895503f9dbe0ab47374da1a00242cc064487b90f642841568e7108ce39aa6c6ce73055636826b8c0dd207d20ce419862490f734d43f5c2ad1a4916a616282ad1b1912665f78d3688031dc410587ea827b104c2a986ea822f35fc6b88d6a813f07b486782e880df1a743b480d10b520824374888110f61e9441381df0802217c0b881750932045c04f86ff027204f403781810ef5464e0c9818907f1463610686cd02b61dbc2de8853230f1e8c3f6887d06a605c419786e8a2df1d6c37a51698ed21a743745167801e005c04751639dba09ac7305005842640128acc20b200b12cc80251498ede08342de4ec39dca3b2c22f8ec2a28f06c406140c5808e03128a2c00d21f944ae1ae8258a2131e7c1fd510580d6115287ec0a50362032a850cee5214234d287ccd311d7a1184764471b80a21c6a3f5d1f30fd6104a867c3b1015e4562857c3b1054542862338ecaa10b082c8025061838e024a81fc0a705d140ce0e4852aa057)))) (q (q (q (ReplayFast.packedGroup 6 0x664744428584d249dc86742798bfe3b9a136c9ed24fe2aca131c26304da34cc691826f1a5509b6136827b04c234ea136cd391ab5098e131828504da09e473150998c2e095a69cc2651a71415e307901b84ca45b2448c8910c02180c7bc4fd99e220acc7cc4fc99f36141c7134d4f9a9e09ec6934421802210827bbc6770d5129f684c841e92630bcc53e44b389660bcc4984f3b9efa352c2338f969df7352c6abcf9704e23bca2dbc2070b6d35267898f69055e3a2a6a3cd471a923e342368f709a8f355c234846f1a8d355e6a7846b1eed2f761f5835102222f740324d359a963a1c13e8f9684c73aac1318efa82e32e145c48b8d14c22d8c50b877102e134467e48d5708da3f62687cd110566343a68cc2b11e752fc668c8bf11a693e06159905685c70b8c3814f7b807a141c43a4f2f8d223cba2fdc5fb20353dbe7be8f7308be3e5a15bc2b7250d292e5258a5507aa2d2a78acf151ede3ddc22e8f809e2b3dc47bd845f1f190ade15b8f15055e3a32943cf091ed60acc73d528587262892941c56f1759292e1f083c9149549ee0098021019549461498bb6a41337243738dcc852b046414a52019f2a3dcc7c290df1f2147d61f0840e9edf118c2348f6ea24344844ad51f39ea647a67cb86e71f35448e1098773224547268719285219146d67fe86e71ff146be212842308f9465e0988526a32b10a400a8423004e052c291512da392166a889c69b0aee46d2881c5852165154e2a99168a1bb023414550b5898e11fa037c38d0d9605740375085896e2872122c05904890f4e1e883d314bd41162c2912c8ed31dc43b45031871a2c22817c4c70b81407e147835d051540362a991e8931f082c100898e9faf3f5c80690309c170844705472190ca1c82804c7630ec22ba4881825a9f9f112464e4f2f826213ba6aecd5d08c23f3a4c5cf2f131626f41c6898293170e1c1c4898a9e5f2ca44d6839313013c7663589c09e0701040464ed1993a0e72708c1270a4137f644588450a4537a600692509703117c61647698ed22e026becfd11fc2117c7e54d75820a19ca6a0cfd71f9611747e8418f831e47ca65fc36b050e0dba5fcc30716852d4601f803b1c8d296e52d8b5107b22e025b0c56f16e52c66334810c9607185422c413d8ee204f2574c06710f12b8e26e853e959f084c103820d13b9294e58e8b1b0ada2c62527d0f9185a069c2309017065a3ec2508cd75201211b481749e38c2a114249fc1e3203d2416812903b08ce35f247ed16323e922d645a904516520e4c45848b5920a24fc1c688b4878f0f1c1ee83df14a50fae0f1928287970f2c5b08a4f07d62c0a47dc5270b29138e3aa875b0bd21a4c2718028917b18f424742e5814a028c0fe409f8ec61d8417182e5013d22263b1876105822bc485a47af801a003c073406580ca11523d6cd411a691c0e31f82a08a1302bc0fe44df8356032a06bc65d01ae14221a8c1e1232904ce32b864e81af035c381919709be421410a81a906a2132c044810d02220a2c147910d018207b40f982271f52108c90490e1028e138c09944df86a2035c17982f1152a4a1c8cb43518cb60d4438191970f5a035c17984b30cae197426f88888e07137c06b82f305e21c0c54a44b396ea2db42598b628e07465c1a887af01ae0bcc32e8657125e295c0d48b0902721c0c45e814b010a011c08648bd804e049c09290e10d5e31f2444ced1057a0a9c6f4854b1e5d1ebe32b80d705e6197450880930e072fe4706854b057a362226fc6690cae19744f143518cae19740d4864f13c50d16114822b1272468c49241a18b1e42f206bc65d15d60d448cb865d0342035c51b87ad15d1035e56a8393041606841a285a30ee20ffc32d81a90eaa19444988ae111f623e451b90e1042a164c35784df0e820f141f78413200a2b3c3fe8adb0e06035c42f8c490d962b921a2cad50342195c32d8755126228dc571834507b62b0a1a2cae107260d148059005096215ac56d8ae7011223f474c47ad8b2242f20d0cad50f5a1dc41c9820107c2104c402885703521d540d0900b117a15a43d743518cba0d4457547f783c646ba1a8c65d15da0d448cb865d0f590d4632b865d03522b5493d83508f5b484457447278af6480439387f7058a1eb4889472787da4804444872681af022426580d691fb421c08648878ada2c92331c69d0ede198a41fc56f02fa221a3d7cae309be20fc3d742ad855a37f241fc429084e157c47e44df8cb6195c3aa8ae71e3a137c65f42ad855a38423d7c8f921c10b0631f829e834308342bc87af0276437478182c110a2076c3d481a08ae720fc402417187c204ec2b981709a4301740b64d1b9a360af46905299855a39a270dc2bf054e386a3d7cf0303b604ec3d75187870608343b7918707b6200428b518782b61b348c352978ad214a2943c4cb01124a1c33952958e6e1b02686c1251a194a4e10283dd08254a4639a864e89cb1394349528f842212dc2de528d898e19ca945c13907ba05c61008413100220143d187ad02e12fa60ad86cd17d147fe0f1853e81d703ac8ff52898b0e3c72943c10d233a1202942c18f05414a0e0f98110a4f712c43278672a35f07cc0874ad18726477434e8ad08fdf1dbc3f7511189b614fa429c22704560da20d1c63f0a9505c60d181708cc7214c888465f8cc6197a374c7690d36) (ReplayFast.packedGroup 6 0x2afe626923917fa207455f423f847e31c255fcd05080e10248dc8c9f064a48e45fe8759244a33e428d8abea44b0f142b4871f0e822c441e48b0489ff19dc27f860100761aa491287b4a47310ac976923d180648e404e523da47a340491d8c7105623132976cc4d198248f4680840b25da300c8e882af18e14bb61638c4ca473101c91c523d989a4bb4638923d0596300a976c2b318994bae1a1832d184e46e464f51758b5e45d295ac65d256938a627980931c5132f62958cbd0a4d4ba60b586e1213a0dbc12383a2a5cf14e422c52e5842a073a95dc043257508e63b6817d0aea08e2971c3a306d94b8617a80cf01f14b7e1978e8ea5bb17442ee86c08a130a740558508a5631b5c37a4395a5622ca41ca8a86a5630e2c1c68ab294ff4ac416f8a7e917324cc4978028916f22e445b8028987f4b7461f8a26a5bb0e241c989fa8613047c18452db941e2cdc1ba8b08a49349240fe45e78bce17643274fb3845234ea724ce071f660cac72452d99d7a09e62fa8278a5af3f2c7ee84fd1c7d29f624b8a7ca5ab174422b505da1164172969cc9d1bae354a968c40b259f19743b34cb9872e1bd2641c6d706d531a6870866c97fb2d146418bfd24760aa46344bfd99722ff4641923b055631a25fec40717fa48e404e52bf898a1f22943cd751e05481683a90b7808605422e6c80510ae4814400887d107a1e8c1c9876f241a057437585cd216e47ac2f98051250d06660cc8d85033636ea679ca69176615ec5d744eb8b5616c42754a7d94fa33ca318c6010c623dda437c761255e19b2391c76d071221bc40087230ffd1ca63b587288b0b062410b8585039d458635a86ad0bd9199620586650ecd160e2c185c0831b06440c6505b80824afa644d16120b51a0e341868519114b360c98715077d488e23c922308fd4b2e3048436905b109c302882ca5934a8c342868103ea14fa963c4b1112506360c6802899cf003c67351ffa0f61b548ff52c5a4820432386c70d0e2217b2961c65b0f9120b631c85ec903320b440c52c18a22436295fc0a900514af605180a90f914aee0938028861319fc1844f1d9e3a2e2c25b8b82a573102436b8766a56f1b143ad8355046a0bba94fc301253d4ad62668670946b02cc51a51c1898a03640aa913d80d644f26dac1a90ce130ee61d82bd054e36d214bc011052d410e0098021018d38ce821825a9c0f381c1a1832d1c65378e6ee8de308be37d289ec61d08a93aee75d913c8a831b742a04e9587664702703ce07065e3a52954c65d02aa2e4e95482ea95b32b6416f8b150d3a2e4a16fc69b05bd4ab683b92ad091d4ace34686890ecd4ac65d98b210d3a2ec2957c60708754ab606e82eca557143489b52a981ba0a8a953c2010406261a952c9c1154201c450b52a38d061a043b3500d841e1dc48068416a5431c2c1e1529f841e4a761f1905a996b051c0a490ee85bb034c16e4cb1996a32c40fe529b8caa08dc30852879002201441e8857241a4a3c85590691099453e36986d10bd9077620b81dd10021e8c8a750b7871e42da93fd0f70da21aac37840fb841e03ea761c6e11d8549de2c685c0a3db1b5437751cd8d6616ec2658fb90dde19ac36890f6a387083c038830301f7447c07d51a18986224a85bc071060647ac85b895aa29f08248e14e97896219c26c8c6b30ddd15361c9895a8a5f195420285a5100220143fe883d1a12217c2a6852e9b07360c1978d909ccf3a5c7334fd38cb613143384efd8d561bba72ec53500d2115a6aec6d50a812e762e885d523422e74277801908a92e566a58f9708da3dca130cb9504c209ec1378e5c957318643b34ab795722ada4f1cd5d1fa5199e5fd82ef0cce278a55dd217005243bc02f82ee956f2ca455b86a51575097e12f82731df92e462958b910a4544d6107905aa257447c07c5121841e44d407a4b4f8d0a13a2580cb4f07b60f245804b4f969e2c2a7e4cfc91ee53e7e7cf8b0707c62c727cfc3db07d22daa77dc5dd00c938a677d8f751f3e141c7144b959eaa2e5473c4f939eea3e4c27e8e288873012c21c4c3d87be1db461e91dca2231d543364ec382d632748458dd71d853c4e3a986ee9deb084c8904ee58eaa19ba52dcbb722e6209c3ed419d809a33fa0ccc199033a38821e5c3cb14b531b66e482b11e25135630084d48bf317e4636417f842605fa2fdc6470bf51da63b78768931f08244c74ed58db244421a9c38306a53a6632a914e95df18fc57747f980621fe2731c7091d31354e3708d529baf187489544a18c7a12826e9c3ef239915262d285489ba3375c6e9845f1ba137ee7aa8f4d08be3d3a130cef504c23a2a6f6d1ed1d0d31d62528c74972b0994775426d84da0e461c88b9516ed0e461c88395141d2e561c78a2689672b4c2598b949a4b34947318ded05623b5268ccee51a3237ea938c0130036023a8b6c06118e944f67438f9704ca3bca87ac6072481433e0ba90b7081d3e0602f90989e6f180c9384f3396de0f845344df79bee3da277dcefb1c5a14047114efb8a0a140c7bc4df79cf609947764d3b9bee34ea731cd251e650a161428efa9a4b3494159913c9a4b366415c8e6c9407280c5594d0f9a4a343a6fbcf811cde0ae46cd4d2585720b2c6924d3b9e6e37dc1588ede9823082c60849f5814227d269ccddb1d660ac478f4d2ba1ea2af2691cd8f1bfe)) (q (ReplayFast.packedGroup 6 0x3fdc11dc23b09ad000e18280270846005421384291d7a3b3c76c80031d660f9c1f4832918a621247708edb0c4314740a8400383363aac013801500060c74770832f1c1a0c7e0e3814a863b33742128ec908463af42e58e0d1dba235c2fa860d0c42057a001ccdd08523b642138ecf189e108c75e85e90046046476d92eb09ae15f441880030a42207c76f924d215a39bc37691cf1d2a4b3a0cdc0230bca109c21492f303360c74190831f1d6638347678ed91dc2337408f867f0b963b6c97584d7106e20c43f2881f249a39bc1518933074a0dcc18645cb8a3a32520cdc19b12660bf46f642738c0608ca0cdc19b04e610947438f7d17c23e5a0cdc2730b9609cc0cd842508523b6476483090fc241ac85f8edc833724cc139837b0602252421285cb11ae066c48345cb804617942148603054e08cc3dc87bb022641ac2e590371e6a047c33f92f68b97008c2f28425085242fc31190231e56172c08f92f785460e9418542738046106421184250852400c8078ebd023e19fc1398f7320260a9c30685f71e4e188c430886684e7108c1398ebc8a8b17fc33c83090fca21dc2a252f58dae0da2979c3230d2a0dc437b8b28a4fb061c1dd51b1804e00740118015116e49f44854fed9fda117c7fc50279292108c2128de3020a25824b2c949002a116c00e808e92c3213c22e8469204d235e764845f1db915f64b088d72362491c4b281e10b8615f2139c2731ee54bc62f485d709e61b044b452efa35e24327f9c33f067a39621e3cff3078d4bb62658478a35f05444b450d3884610a42c78520907f1dac41f4cdd804e108c00a842909e6434c66e8153038e3b6a64ac027002a32524a4d1af12914bae21384291d9e151c76c52bf84ea358a4a4c9490846109408b4cb98dae32e2940c56d091149f61c383d2a1d302f46e242458c2609124b4c4230852248e87490171cb213f481c42619246150c4b4425f84be0982599c1c70a4d258e0a58a5c87a7009c00e8023002a22e21d3c3d3074d1eae1af8258834b1eac0d24663841a198a46dc5e90bae108c21486bb0a41235e2138429166515f646b857d0af6258a46bc8d70aee236a933c1eb03c6073a8b1c6d522c540d681a901109f640f292fc423085240d480884fd1ca9491e0c491b0a31346248a98bb6a0e703948394e9b867e3a6a921c5d10bba31a28bfc4c7193510e68ad84390399372e6e5917f1c0e490c8e0867095373b4c75949a19536268291ac2ff05fa26e27f9c3e5047d0f1e11f83c724693f6e2be8a6e9daf3f6c76b83311fe549165fd917b1825490e6e580909d433a8419f83a69d433a8470983291c013a8619383411d4148f63978766a25b44b42cf52398c0a397a917c49f157948ae95984eea3d71cc4630518181b613140874b05a29a166a133c6190daa493a12fc25f04ce2c128bfd281230144763388e078cb645b238ece070e39372e6e58475223a45fc338865b00c247aa912c38706ea2a2a8f5c75b0c6a45bc58186ef0c0a44941cc51ad8c6a18dc3b35181a4fa29ea1c1c15b070647aa54dc3011535238e474889d05f6238a5dcc2e5177145fe23a8acaa24b112c3709124a23b375c23a910e8e531a94394505d827e38e672c8e0d065a38e27d7c33906623ff27a4c2e123023332762c3011529397e85d85ed0c760bb2724c639197a181441686af0c9d1ca62bb8728934726f417e89a29c7b0d8c9174e35a30608540fe810f017e059a718c72b0e5e14aa704c6350c7644726edceb3057a376a6e5c4750ce517e625585f899df45ec45e8cee9a0b174c92f4d018eee33e6098908a99df41dc1754cdd9d7a3b6427e8e0c99831a142774c9f8d561ac42f64c719be213ec6fc4c4d8c321b5422c4c279f7219c2601c59f0b36155429349818c7626025afc0390bea183c1114b0584be397c1358eac9597035c338425f84ee097a55fcc8d01952926342882c948b1d6c3384981999a0a7c05582ee8483180c12049198cb62c0a3fac6d50de91efe06d865b257d1ef631d877e8f6b132c887479ba2c247b2166c3c5059a0aec71a42cd859a3a341638dca8eef1b84704471f9e920cac716471d9c923b121d4c30707521fd48d645f9a0ba43c227fc49f2279135605684a309190f663bb849f08760034007926708a90f4e196833f068638c21d3c3a706560cf47d743a79c8a0c9471e42d5848e0bba0cdc981011227920cbc37b22fd04663b1866d189a046466084072442102c6828197158648ec16a4197880e10249754119a4722ff40f381ef078a2afc613811907a60e9c0cb819b1806491467c43d3839e49140e543a7874e101c51c83c914750e9e08c8abf184e0c9c9328c9e847f29141e383d31491046655f8c27078a101c204840b1a0a0d04626803b0c02135491287b50f721ef43e0886307b2340438e85f9160a246457d8acb19de490c64f81190cf20e9c11f43d9957e309c6828341078a313401d860109aa48943da87bf0f3648e45fe8407233a13fc38f8cf90a1a33bc84683e507b22bf227fccdd18e2025c2058b5f159513566268abf184e34141a083c524722ff43ac87190e821cfc30384d5208213fc2868cee89ab1d641e2873f0e821c646268abf184e34141a0923917fa101c0f381ef1806072c0cb8a3909aa33bc921850d193e491c1d38c70a44b2afc61383c5080e079c0f7922b1805) (ReplayFast.packedGroup 6 0x1c745c088808007005412e801d2362002c37285e9004e108c212894900060c5c7d38fb11f763ed414390bf07a63d1477b886705e60164121401d80160eac1cb8015803a108c00a84251292023c97690d688271dcc77a43aba562002a1d2c0d1096e417c9474349817a0a4c6d3430d9a1e2fc2130c7550e8108ce17d82dc8017002c4a7800b0bd2009c2eb80150d7e46ba10fc6a1071240320edc6fd0df621720d0c7530e8105ce3b583e321da41948de400b8016255a0acc20d2055008e2c985288017242c0058027003a008c00a88b68017056438c8027002a002c2c9814b14ba08cc39c813907ce390a005c94900da0e3421184290a42148c34a800b026a05cc3d087e7068e0f6c1e9415982b2246c4bd88c5071a09842f485d70d76108c21483d30ee2076c10583db11c2104c6858805026a215c29485690b1e43b44bb41598bd2175c35d8027002a0f4c45a8159165222c41058a75100a215c0d0891521a6258a0d0d0ed0ada49d448883a5119105661e9876d116a109c2eb85e90d76056446091dd100a215c0ed88dd03420e944b9896d0ada43b20edc0270846005421481952516052c94b41a1a1a623720acc76d02b2076c8b48883100e4a4c28b929f034222fa0edc5e90bae17942ef842508521b2c36688bb0a8622ca0acc69d0eda1064211842923ba082c56888010ffa1c8c3a586c70d921b343d187e90fe219242fd8c3d0ad214a409a8bd506920d1c0ed8159043e0acc2e783ab0fc60c3221acf071cf20ac46dc442787c60f4a1d2c589248d0c7e11a82dc81ef1e4407b41a1915e068444c4261884a10a40ae815b04c10c76390885086171db407d430988863a6211dc3e5237e462c8ee423391a6164c4ae42318dfe1db4392422f829a3a1a112c50b1fb23a1a0cdc50b056d05360a68daf057a3c420a6c2a70562371208fc1f10ecd002e00580030dca0c142f480270bae0054310890b18a61aec39c8eb30656390a005c0030016047c0a686e50bd2175c0cd88db0d71053601380150296047c0a68423085208920cdc14d084610a488d819b044b148c486419b86e21a542128429026a2454458876f041a2fa464288ff0a86243a08fc69500061b9418285e9004e175c01185e50846005421486bb0d7e1c642918135029606546e982a3023e08bc19282310c4642b40e18d3a823f108c21384291d7a3b3c76c88491db5002e001800b12160e24499400b884608ca001c19b0006002c112811e84673aac7e58603007e08ea112c14d084610a4594890d22c6148c359890f026a246c8ca88b1248e1e7c488928112290536013801509e60544211842909ae497c27c8503201d047e0058003004e108c00a84290a424bba005c003044a252401184190846177c212842708520c7418f857d00163af47678ed91d923b8408f85ff0a8a13ec353834b10e210b473086130f6e21843198e6e80170c74214800b058e0af401b814d0c0608cc279896920c23fd427d8ffc8467108c2128f6f085215f421a414d88463dca005c429063a15f418f8003044a252401185e50832108c2ef8425084e05340059003200e403c80b811f0c021a9c438811306120c2c1a583a5085a0a8c7808f270c263172005c31f000610942148603007e002c12e82330fca1eec8119263206d05360138423002a10a42798969029a07146388ddc801710a42be831f000608944a480230bca106421185df084a109c2e59003200e403c80b811f0d4e21c443b811306120c2c1a583a5085a0a8c780800b1e4d172e214857d12ca10d6219880b1026044c21a457d8cfe19e481c4435863e000c11289490046179420c85df084a109c2148875205a40e4814811f06120c2c1a583a5085a0a8c7828f3900170164050800a863f000c0cd842308523aac7e58fdd1fca180c01f867f09f61a9c43a88770f8209cc12e8964863b066c18e831f086a172c7e244359d560aec7a9431f863a10a4211819b25ae108c0cd8fcb1d56000c2128d7d1fc24294120431d8006009c00a831d0c420c7c3f08434863b108c18e85f70c06404a18ec31d0af91f86211803d00763af221ac003063e108c2128429086a1ce4978831d0fc2408c8078f91206e09dc5f047e18006175c2f284230fc20afc15e87e50c9e40523f2c0230846005421287e50866409c0638de28fcb25242ef880b1026044c3e0830904e60d2c2168eba8fc3000c4a484230bbe10947b98f7d1f2e2f840af8ebb101610b4089834b061110d621a857d9d0e3acc2eb85e505864a4476f44358bae179421a82bb05924a447cc44358bae17947b282bf25223fea18fc4251c96108c7238e0d1cae2f8413b8e268007108c2128003045e0c94116823106560cb43118435063e172c39c8e471c964bc472b845f19b242fa18fc027002a0c7c72c443580060cac21a84d68477108c21384291f963f747ea8fdf20a208ea26bc423084e10a472385231c9e394c72a854709ea15f221ac003045e0c94118832b065a188c01380150852052c0e184d7086a37c415e8f9089af0054013814b0386109c6f382bd1f0910d600a80270296000c117832504620cac19686230386108c21a8ddd057a3dca21ac003045e0c94118832b065a188c00a80270296070c0a884f3086a202c41784d71be60af47ca4623804e108c00a842708523f9c7fa8ffd1fe2390c0a884f30a3a))) (q (q (ReplayFast.packedGroup 6 0x25041f789250526296c5db84830fae398c3f9913b127101be2ef82f900de168c108876b00fa24d4350891d0caa08dc47483a5044e09a203ec1df078a177c3e59115100a1ff42b68797104e1f54243894b0bbe089c8b98e99176e0b7492688210f0a09a4122406f83be0f142ef82271276257c3b68d15226a20143fe8797104e1f542438e9905ba00b413482270456247c3bb89670886177c32a8897080a087447a82450cfe1f1c4b8878d00fa01bc48942f983be0f142ef82f91276257c3b69135100a1ff43cb87d5090e1bf403688f50a63089c14542f983be0f14891892e85ef0bec49742378bbe101411582270eee19fc49b893d0d9632cc705419f8a6208dc114819f0042004c0618d25033e008400981df0bbe08ac012801b0452191c398873b0b8a07fc0f083c31296229446788b9124e034c05e8748833f067c263801b044e004c86e419f8bbe0b4c0cf82f911c60bdc451419f8bbe173c067862703be0f1411580210452004c06185e1118e23cc10180bd01f21e443c987d50f522edc14988e7254205e44728d8f033e36da2f0c2270509173e3138227050a227211bc531046d0be62ef82d305f2238a11bc9090bd6006c2ec85e1046e1aec36085cf098e1704287851923fe116423c45cf844e173c24cc01b0026023211bc22b046e006c2f08499098e115461680130bb210ec38e888108be2512298c2292086446c29848e18c0a4a52270c4e1028e148a46fc06918e5237641b81cc8c8b21c40e640b3816619141504491a4aa1244320874291b71ac446bc6ab1111234e11a819d2199232e75c832f1d2523260718028918b084488948c395a60c0406c899c89bf14ec64e86d9062d050e05480491fa6031a000c0010012050a052c0a509bd18ae3ad86f08c53144486540f781a20574039843301ed185609f838702ba496420745c98c56172431445538c2a2ae21c4c3890aa64862001c0031cbd23060018e34917f000c91c48bb8006327a45ac003248522ce00191b28f37000c3cd48b180064aea457c00322c12266001905a8e1b000c3864889800631a20c6c0030319221600191429107000c55d4877800632d243ac003212521c6001918290c3000c93f485f8006453a42ec0032399063e001818e8307000c0c1465f8006197a428c00318f9212600192129037000c40d483b800642ea0c2c003030920de001919a9063000c87b482f80064382411c00311091f7e00187de83ab000c0ea40cd800603320b3c00302cd207e00190628d87000c3614029800600a22f6c0030bd91f9e3f382a71b591f9e73682ab1b311f966c18da28fc71a342ab84f08fc34b7c73b47c1844e3aea1fac14f07e91eee10590ce8f430e841c088688e9f00e46ce426f812e31541378c38823f07bc08f4727878a3a8211cc3e504711c8e2d792c88e4331ac78e47018996470237ec2f92535027e04f863e8853062c21446fb8c324b9a16ac65d05a909e630182788d9316ac96846c78da23bf2353cccb0bbd19260538e9487b311c41ec45a580060b4c2ef90ee80a716940294171a3fa05c2271c5eb09c518fe31f88888c471db456845fb870e4a2a2bec76b0e4d150e1c98d8c84d309a46ab44018c2e40221ddc37b08010d3e844922c869b0e348c641df8bbe08a41a681df05263c242ef82f3125d077e115822903be438c493434d869a0f241a683cf12050d36115822903be438c311892485af369c1578d8e846f0094009814a840b177c17982f51145077e2ef82050526077c11485e7046e3c82102c2050bbe08a449282f30bce0ada11bc22903be177c1498e69057e191c15b4205840a08ac11483bb030e49ea102c57d03bf077c115822907c60fb42fd927d1195077e11582291282077c1e483e1125649f446f41df8bbe2504179822903be23dc1028237124219248bc892a840b177c4a082f30a85077e2ef85eb04561764114891703be24ac1498f191cd20c1c19689211e4619fc35d41df8bbe250417982291e120d341b889410bbe0bcc11582290776061c46f8205081e20140b7896f0b4a192449081791282237c10289170bbe101401282270026230c0a5815b0272077c16b8e14869b177c4a082f3045608a41a68293125605bc1dd8649030e25bc0bc892111be1694102891706e60d3c402840e869b2504115822704523ba478c8f1b069a248433f89790726230a350c6f90dfe1c041a2434f8bbe1014115822704520dcc7d28ef91e360d3c16b81de8cff08ac113839725e9169e2d386cb10bd1926115822704520ef41dd875324d5189e00d80130115188e1ed89008c431db494f461381a203ea2fdc94107ae24922f4c4ef124517961c791c28bbf23e42ebc227045222322e7c285051623ba0cfc32b033d172e94c8eb68afb08a42be85cb1b260aac73445cb854e0af46d4457d8452475a2a2cfff1d6a0cb47d64543844e3bb2298c5e71a7505be0c9816e8a171dc407d43038ee60c0c07d44d7842e163c0e6449b8dde1bdc230c6d7073110ce22188231076126c3a7853088530c3c1e14427877e0eec321854a81b7036c91f44258cd24a8a211c1e503da16441f781ce8833183c2fb82650c4d0f4e369861e8757411c7b64199833243aa121c8390c9d05be11582290e2a0f0a02cc16f1a95009e4be840e803b00746af84671fd10076230845f1ac900562ff84328017) (ReplayFast.packedGroup 6 0xdbc11a819c823716ac5ae83cf060e488464b40d3812a01ec2d5802f12aa1d943ab81f703e21d7408d853114de1abc39b883107ce325c1df88d316ba0dbc5fc407b80f6025601785ab0b5a16c460a8bbb0b5e307409e407b989e324c683402f805e0b742d6807b012a0d24069815d03f607a43b9838719fa49a41ed84b1096e45448ab899281a72d8452b407b98822782017c5ad005e01ec27c84990b5a0e1c313407b805e0dc43ae85ad009a01ec06986f30b9d034e1b98387070a281c65c89ec80f701341b8875d0b5a1bcc069404d987e2ddc8188a0e805f00bc2b487570b5a16c4026849912122c7c2e78b290f0e0f145849021200a12dc589885d136101362d685b100f605642b6804d14ee49a4313404d8b6201ec0ac856d175216b427c802f0cfe07441e28ba103f607dc0f481f10eba116c67f86ef19620134137853d0bc109be2b6867f041a057412e83970b922d1c31388670d9e1dcc28b915120ce14bc66b415980f616b427c802f0cfe07441e28ba10ae215a40fd81f703d207c43ae85b117462efc0ac81cd212e30a41378cff0dde32c4671804d0d5a313c20e822d08322abc433839720e20c549268b9684df45645b941598ed616b42d88ba303f607a409a81c302b212c425b810f13a507465d0815d0ad207a40f885ad0b6207440e79097026a09bc5df876b0b8909be3ae86ef21b604f203dc02f0ad21d5c0f481f10b5a16c403d87430e82073c60a90db0afa1e1c5de813d99c6151c678407b805e16bc3ae85ad078a0fbc03d86fd20422dc45b98b77169a1acc29e8a950de20e5c1d48b3680f70f143b085ad00f6034c81084b10cd5034e5b9856b16dd01ee2b485ad0b62305435087370b4616bc2d682f4805f15a40f481f10b5a16c401785750b460734614909719c6173c17c8cf1188a1072017c2f7068a1dbc0fd85ad0b6200bc5d084f90c4e1264365815d041a0f6c8c386230a2e2d1c5df8ba90a5e0b542de402f8e3213cc2d7876f032a16b42d880d3176a2e8c511857f16e62c94365815d041a211c42583db230e49a42a18d0b20ce1e3c802813d096e00bc3d9826f00f5034e37281fb03ee07a40f880d305aa0e7465840d38ad21d5c0f4846501a6283c0bf8a0b218e0fbc86291d10e85034e2d7876f0b6208340698b23163e2c24365815d0a5e0bcc4ad40d3841a10143b785b10e8e1d24365815d0b9a2db44dc80d30caa152441245cd82ba1b2c106876f05e6256c2e6852f13991d262d789d124d22dc23a3c5af0e8e2dc40bf82f307b62d6c1f78c808e8f1dbc0ae90810962132c8ae926916c601b461844658b5e1dbc0fd81e90b622b9456a8ac313e62b841ed926908ca12c425b806d022226aa2decaed0ada2b9a1a2c25d05ef1b940fd81f703d207c41d18cb085eb0bd41a28c1d05ed0d162d785ad05ea30742de834506860be467446fd8ec23a5a350c1e903e2467461581cc8cff47e45e2462796e615b45bc45e1956a15b455745cf964a15ac59045c5841a15b41f48d0b16e515c62d585ad0aea2eec5e18571175d16f62d68c4b1886437c62345a3984615a43ab85ad0b6233c42be873d1a0e305427b8acd19c515f66118cf10b5a16c440e8cd321be338c60c8c67212e34ea2bac5750aee15ac5df4575976615b45d6415982ba056229ec22d189d14c62d585ad09bf137c5e18bbb0aea29ba26fc4df14e615b453644f9945215b451144df8ade15ec5df44998b5616b40cfc19f1655107665083a58656313a1a4c5ab0b5a31da1a2ccf70686312a17cc54709f22eb217bc5ad1842309486f8c1e85eb0bd46178c0f065a305a17ac41d194e0cac62c411b8b5a046c17a857925050bd6536856b14d10b762d585ad0b622e8c5d2856f14cd09be0288ca4848b00341fe411b8b5629bc2d5886d175d025608d8094847713bc34287050e8103de10480f6846f034432a82fb05b508765ec826e840f003c4f742058a2a30aa0b2c4df02ca14f20cfc887164d05be16d874d22bd054e32d80c3898219c2037c3431c5d00860ad87ba8037008400d865b0a6219c4260849880431f04477401b80de0084012801b002622e2037c0c3114a01bc2589043033e44c40b740c3914a01bc0cf88a5119e242403780c302a625320d2c1391b09054e25880250036008400988b724ee17044ac85690b0208ec0be8950818700842ef82fb03be17ac012801b002613cc0a9913f11c2030c45b419f929612dc4aa416f8bce3eca061c22b027201f67168e1d065a37fa037c0c300fa01bc0cf8955119e08440ef83c50bbe05bc17a80bd25c21e5442a880310121f2c4a089250e160d120b7c21103be0f142ef80bd034a4b82061c07d00de067c44d88ab114205bc454856f03be0f141029115114501f6037819f03be177c1158025004208a400980c300fa081c44d88ab0afa16a414988ad0e6e30ec44f814b1cce0d0c70c420785ee177a03ec07d00de067c0ef83c50bbe226c45388ab040e05ec1498bb70fb61f5c42b87f322be1d1c2de407d80de067c2ef807d12be23641498203017a2edc8a992e080fb00840378013018601f42ef82290692235203ec5df0526462405e88ce80df08140cf81df078a01bc4559123114501be0ef85df00de01f410e897512be0fbc494829314b62edc24187d71cc61fcc8e9896a843b077c1e2912280fb077c1e285df126a)) (q (ReplayFast.packedGroup 6 0xa9c16182bb0d22029c3f08e4d257e197420582971f42011c3f987bc8b1f131c10b81cf0b1e4664404cb65060227123f9c7e7077204dc1b283168fcf0e9c3c247e1a21e0b0a3efc34304811f6e762899e8dfb1934212872b0df91f5e303864e8f972a4c180899c8f8f183411147c19ac611b47fc417590be05d23c2d19904811de602480c68ecf0d6c2d042c38f0a0b0c3bc87671dbd1ea60248fa08f4f081c8e7479d85520b0c7394793850e44e23c7c5d10bba22123abc3ed16d5088e2fa822285e30bc43ab478da12a473a3bcc78505521d9c3bc91d11cdd1e163b38eb28ef32a6c3b3c691054e474415f82bb1ff50a9e15d82a68ecb132c4ca476186ae496a027c04f0c1e33523aecb6305e62b6a0c5c04100be062a3abc931152d0a7619d8eb88317152c05385db03160a723a6d16f0ce10a9e1538f1e8e9342e465c8747833a096a38fc2e5018d1c1e385864d10be04dc32c88608dfb06742f646cf8dea1bdc302885e8d53181432746a185863b7a213c2e70195062e0ef802904b6062c18784268d233b4c6ed468b824a00a2313c6270fc119fe066873c8cf30cdc19d8e8e8cef079c0fc810e8ccb1c342af4631825205b2313c3430e3d00ee300803b1835180e31d8e7485e30bf41788ad68b9f452c05b87e71d060ac478745cd86863ff22d0c345062d0f2e2d083cb1bca0ac479643cb85660b2c6d543c7847e0f2c1e3857b1621171638685648b7b3a1c713832b1e8916c64459127183916be54282f1158116b671c83430b570cac7de45a386920fea2d0cd971d960ae47354599831600a229cc5392321144e28992ca8aff0dd48f0457d9e2a45b46a345718ce641fc30392c48ab712e42094553998e0ef22a4d149195e15322a1c3a71196381228ec3570a4e04c418b42758a3a09d413b8d808a7b019c031811a8a6304c434887988a5f21ac01f881123f50056283877921520052296c0af023514767478fa304fa354228bc10705b9142608d88710289000600088de89f700042a944f980022372212c001084913ae0008f4889a300045dc44bb800246b224cc0012455124e000923c890b000471e44658002230222ec0012491111e0008508885f0004332442b8002481220ec00117c50b9600082e488330004959440580024a8a1d4c0011c650e9600092b886eb00045f64349800214b21a2c0010d150be6000911885cf00048ed42dd8002206a097c001025d09ee000883684d700048b8420180022bca0fec00105cd07de0008706833b0004866417d800221fa0bac0010fbd057e0008814828b000483c413d800241d209bc0010ecd046e00081fc81d70dc462f827f1a9d015e00092b31f81015605481431579014e00081ab20f100be00088df08a9002631d829f000f02cc89340019952001c60284f3000200bc67d85ab0b5a156c61440079a3e33fc62782f900a612c46628349194a1104135824104ba318c16e8041085611e4651400199ca05d40008cff02be046c5e6805309620be401e8cff19a22034415880f10c6202c838906f0bea33ac075826b194a067409b849718b2111c09e80070012015c02a86a9090a051441f84ba8003014c25882f9007a33fc668880d20d6204c3ce880b20e241bc675815f01d609ac13d906d04ca329409b8497088e001c004805700aa00042428145040205f416e806d0b422f3c3d34175988e33fc02984b105f200f4668880d20d633ac075906d190d057e0af80eb05f200f4217908f09fa00bc67d8d0719ea33c20afc80d20d603ac17c8cff19d617d431240eb85f2014c16e85af0b62116c22e8c1319bd014e2d885af05ba014c22d8c1305f210ac66f8d2919fd014e17c82dd068a33b423a8cdf19fe014c678815f09fa03ac0ce8349189d03ae0758d0682bf0b740178cfb185232a460281050227071406440eb85f213ec2fa815f1026203c3ce886306e9014e1a282dd19da33fc23a8cdf17a20be4036826b005e33ec2d585af0b5a134467a8cab188a341c6148ca1007a141c0af81f70cf2202c409880f1ef6044c3ce88630dce014c249877923ce056c1008bcb01d605d21a2cced068a347a1bac2f90a0e00f409a842b04d600bc67d85ab0b5a13448468f770a4e16620fbc2f9005e33ec67a8c451a0e07dc650434985f209ac1328240868b13ac16e4307974e275c25b8bc085f3334c84082dd008a11dc43742f789e6090216ecc3117ce313c67f826b19d609f43fc85f7180107de2ff81f684d709ac65082dd1852049417b802f19f6071c08e8d1e85bb0b746838343189d0b7668f82dd05ef0bdc0178cfb060e147466182f9189d0c1e135802f19f6313c1838ca9185232846868c04860f0cf466142f9867a30a217bcd0719860cfc62742f5803e0a8a135c26b06520c9c1928c59005e33ec2d585ad185232a428e855b17e509ae1d2826a85bb00bc67d87390b5616b40e4859a84d7330c1358c2884df00348d5426b805e33ec62b8c4f065a341a0fdc04319c107de1978a0883e30dd459c41e983d20e2c1c28a0c83d327ac1c38a9283a3010c0a54145807a0514854842e82b300c4318413d8cee19e46258c45186d046e13582651869034e139860322aa492a04ac03b203501ee5a18373164d00be2d5802f164e336c017807b0c0a025406981590b5604f408d8b4282b31d5c0f88dd3158e0f0a09ec1f70eba) (ReplayFast.packedGroup 6 0x2db22bac6470016021c044865d05a6177c00e8371050e05544c088b307f621dc09381c7241600cc30288a70ce212c423b85ef003a0f143a58301206a15d45ba474b8e5240844ea47299376260c4df89ad041a1ca22f7c9cf06022dba2dcc8a70996086a2dac5b516f50a9e10888c50e9616e2019cac72201002e145824704960a3c00591010c7622ac1ce400b881600741f9828b048e0b8432e828f07660a6414d83ad07f622b4124825d05a6177c1ce866d10ba47b437787d717f6217c2f782f9006635cc819800a806700741fd82f917f60fcc1d9839d10ba0eb41538837006626bc1808b06806700d43f2888080170b4c2ef840b01d235cc10a80c1038600a409789231642002c0d3871d006622060d388811f0630b2456c28b048e0a3c456839c8fcb16b43f281a6916f11f424084c121e122b6125865d05a6177c205866d221e18ec260859723da43c445587d708f922ae32e82d30bbe102c326817487ef2cd45b491f114190a9e1fb81bd052e0a9a454c607158d229e2638670914b132c24047138e2617b2451c40b09f6426a272c70d09c9228609f86a51cb10fde1d881b107ed227e28385052021227627d845491370fc41fd85a125411b6e36f86db0bd9225e3868887831a1592156ce1b055921fe4578fb890df0b4c2ef86ed085e22ea436c297018e05b417246418c8204da431c8bb0ddd2176376813690ab1b5409b484b90960af46e8484b9d4a3ab422f8ea6908f378c15e8edd1d7a117c764483f80823e8241bc45b026e1b545fd811685d72604175482b85a6177c143839d05d61b7c36d88258c7617b2410ceab057a375240dc33917c1206620582e10fe6333408d8815803e05b2409cebd1dba2d7c73042ab9bb20af4757414d829a366c1558e6e901f0a643f347e581da1f923f3c2d30bbe102c151881f0fcd202e39b86ee85f30be40dc81ad054d1fce1d880af19991f9e1d8811a8fc31cc409b45cb8e16318229cc5cb069101a603485388f97079c0fc811083d707ac0c784468f83207c63d47ab83be063c1e047a9806617d47c1479d8c9e1c142f6478590be1bc23b3d16f0cd91d5e8da8fc48d231d043a9861f019918c625d84930c9d172e3b390c88a5318ac33644ff8c361eaa25ec0bd14ad108e25d85ec876f3a7c6b642c3a1e211f2154c235012e046c0b383a880cb01943e5428184b221c40b3811a84430064441401d897a0edc348801d058641fc154917b1ae2439414084ff099e031c064888d02aa0034023828b0f7a088421190f918c2115227fc2a9076e1a4483f801d05860a2c2e590e504420552154c69105861f841548041020a39347d080a3213d0aa600e8eb30d220b0c32e8c8d0fc20edc83f801d0816077c31880c70192003402382a921f213fc30e913d21120394261863b0f7a165c0c38529037e046c29c8e5d0a4e1642294d13d21122fec32e840b224e1d5c1dc81370a6614a47678ebd1db6437c76c47578c3a47b49748af904b10aa634887e1058600741db8631055239bc34880c9058619740ef87bd030e09ac3ab83490c3620c23abc3b71f3d18c632e8c8d20fe102c0ef80d9222e38240838701014a1ef42cb90f90c6206147cf46318cba102c0ef85170c9a0d2430d8003068a1c9c58945cb9a5e172c696846f1d81172e234846b1a65145e28b875714a9145e1f183e114c90ede161851721ca0edc142828b0fb5145e1db86910586145c37d85cb0c62132c3d4463185861a441db85170092197464686308df7012432e8c8d0b6e18c2350c1bf0366046a28bc5170979172e00e879d0b9518c60638fb70195145e00e8eb3076e0aa428b847c8b230d243c585948a2f0b0c00e851705c239ba28bc5170d220b0c32e8c8d0b22031c02380c9098243c430e8bdf098e003414b840b03be427c31d87bd0b2e061c13588310d42449c295863109de0c044918b6e8d43061c0df811b0df614d43c588fa8c63449c29584ef1246273a2c8c4cb0a2d029608380a4830b036420580c1030e374c17381850a7a207c3184517876e120225ec01d0d423aca1dbc69105860edc082910e876f19746468e3a874f119c7c142f7945a0f841f18a328577206425e40a5808e145c052853c803b0afc15d801d1ff50a9e0b6811a844301944618a9280cb0bf417f89b6803b0a9c34880a70f7a18ec15d82c305a61f8472692bf0b6e0bdc872815501920a5c7d081ed03ca011c0e7858f003a3bfc7f48d5f1fd6390466b82210075007631d815503da07940e7858f22f6439415d83a708b6007426783b70b223184032458f8c0a4a421d3c15503da45ec87282bb257e163c267865d03da09ac31d81df0f0a1f041d383170c9e17b436f83488f8319740f6826b081617443f383b9026e0c5c370909b08f916de83f84cb0ef10bde15d82f71fcd165e30286fd0c9d0bde15382bb0d22029c3f08e4d0f820bda1dbcfef08da358217bc2bb054e1a4405387e11c9a4afc3de82c30cba18ec20581df076e193c37e83490e161d0430d85ed068a09ac6e981930192032c95a80470b2e0e9c17b43b78fe6181432682bb054e1a4405387e109621ef415e82c3256a132c4058179076e061c0c980cb008e0e9c5298b1b0b6e28f2405c6910fc2041c16186050baa0a9c17082bb014e393495f87bd081614f408d85171016121472d480b874e3cda3f9c6050baa))))) (q (q (q (ReplayFast.packedGroup 6 0x5c21d8c75022e2b4a134c66d0ce6002c0d191e1057e426463a826910f616bc08e8a2f055909fe2a58575021a2c6426584c5099a002c00e83c507f60fc43538ad305e227c4398864d0c960d2442f86db073609fc5019005152904ce6da81328aeb00742a583fb07e21a9c398864d080e47842ba88850d8e2b2a0fcc89d23d611520f3c1e703f2042a2bac00b0eca1314569907f113a045a2a5c01d0aea168c1f8866d0cae002c2d48d6f0a95168e2ba8b1905160a3c11a8097044e00741fd87310c9a192c1a6819d02ea0e722bac01d23c20fc42a5c00b003a0a2c147854b06be0e5c1fd80d70691152e12d88790c36168a28ec01f01cd13e611a80970e6243f41a7434d869a0072216c87b0a9601242e9843a869b1cc41a644218ea60ebc1b7434f833a0ea21a6c235012e0d7c1cb80d7026d0afe3d682bf0fd50cbe399813685fb2f6c0f282fc8603041c07f811a85ff2f6c7638d73042a0bf657885db07510b4e32e82d30bbe102c16fc64b0c9a1cc4162c6db026d01963a983af06d5002e032911700150af61f983110aa5088600b822085573abc748832f1c050a06060828082cb346c16282bf02c9002e00592350fb50196032910081ef0e648b74065803a0194398863b001603dc6668017069d03de005801d00ca1cc432682d30bbe18ec205865d026e1b6c28e83a304fe443c39b87f3075a0fbc28e82d30bbe102c32e81370db60ddc00583a301ee1f6c28e800b0816197409b80e901b24394265870104b2067427c800d23c209bc957884b055600d4553869f110103de00e83c501ee2a0c4f28a811652439411a83ba823b108408e425985a6177c205813705de1b6c30d825880cb00743f9863b00160fcc1fd83b30c9e318432e86050aea019417e82ff135a26fc11689ad13060e2c15e83a3137a1a7475742bd874a0e6413fc25f02fa09fa032c00b003a1fcc1fd83f3076631842ba863b1152019207bca830602265a032c00b085a1974630801d07f6102c1a68217114e1b24338806501221b1425884c3005e43e415e82df0dc20e9407b8301132e25fc31189a285bf002c32e88a70122193c032842d0c0a00741fd82d30bbe0e6436782de81ef266c4f48a9901ee2a5a16fc3990702278c3cf82df156e2a221a6c00b1342197433884b1069a0e9454a8301131611121a6c64700160b4c2ef83990d9e0d322bac65d0816036410a90e5023614f412c856d86ce04da28ec65d05a6177c205885f026d0d3600e83c5070214744cd89e9153a2a0c54587a5069a03cc1c1451d8602265c4bf89a3230e26621a7c2d30bbe102c32e864d069e4aa227cd0d102120d9c08d44eb833a0962216ca9f060226921a7c137033a1b6c12c41658aea36520a7c78102c9002e880800b111a091c125834f085a053c84f80dd05a6177c00e83f3221e2184726837710d10d3e0a7800b111a091c125801d07e6192c4558af8829f4404005888d048e092c0a7842d213e018c0f691170cba0b4c2ef840b069e0234781801110d20ddc0b885a107850d3e005814f213e037488b8087018e05320f8cb0d03e2284a0a7c14f00164224446913d048e092c84f80dd03da445c32e82d30bbe102c147839d02e20f0c42e85310b420d140088125018e4abc28e88470e5105c63a988390241053e005888d048e092c84f81ed222e197416985df0816053c09083c30b420a5c0a6414f851e002c446824704961814303847d069e04ae8f6839c824318dc019c70f0bd9002e16985df00664404326863b0cba102c00e8731026e1b6c887800b02424aa482a824b0492000c8ba812b199a003c0468109103104ae32e840b0066440432682d30bbe18ec09092a9049641540018345003a1cc48ba8249001604dc36d910f0e6e022440c85b905f202543f24121803a00cc16985df2202193431d865d08161cc409b86db10be0ddc005882b0fe61cec39b829907de04848878e4d18de0a24125883122ea1064922814f0a42212c0b84121806600741f782992202193431d82d30bbe19742058731026e217c887800b18de1cdc39d8089114e021c415821b11060a242758121025614ac49185ee8443003411044d795b249ca14dd1750dba17b20b9c56d02e5025671c85ad1e4a3b82019c01d07e60ecc1d8829905360fec04a80330016197416985df081616d48bd815503ca0384781808d220219c444e80110086011427c858f17ca33bc26785d5108e411426b85e9101116d600e83f305360254019800b0cba092c1238249085a16d433647e596120c044d845b59e0616d2394c923101116d616985df0d9e0ddc41045759b2e117c6cf40958cba19b406c801d00160fcc14d82d521ca092c21680948067002c044808700663e8482942a7849617b2019c0330512091c31d80958c9e181437b91b68067002c32e801d07e60a641d683fb0aea1fcc32388a70112116c12e8371050e05540f28671006612c423b86051c9a073404a84f30b6a366c6ee85ad048102562b4825d054e1b942da8da51b1237d46e78df90c1e366c19680948b6b0af440942a7803a0f1439483010fca0a9c59085b516fd0a9e180801d078a0a9c5868d8b14250a9e1538b788fcb289c594905d16f91ca600e83c5139e1ca481089b51312362c4ed45758c76002c0438083081600742ba8289048e0b841fd83f30372203c17c474b896e) (q (ReplayFast.packedGroup 6 0x4dc00f85658daa05b2271d053022218ec11486ce880319641d4c8bb1f710afe11a8097222e0afc154873107510afe88882a9846a025c3a39145069d044635382bf0222445c005828f0516089c11a809705520d441f586731ad215fc2b287370c9a134c33882d506ae0f0c1f880bf0182138c21f8d47090210022b2c235012e15fc630825b06ae3322200c2bf0ce635a411a80970222445c39d86710afe42f432d887917be0d5c2b283c302ff2e2456d8b8b16c605fc5ab42a98d4e0a2c11382bf0222445c00584cb098a03fc08385b920fe19a45ef840118c20aa41fd4401846a025c113873b0e62192c3268401033a17b420c866524010aa605f81b101820aa2353c2bf022202240828671020a381c339865b17be002c83f857d1f123a1c7888f731efa3e14305c0a10c6629f22dcc1110449100611387370e761cc4325864d026e067436d88310802106429044d38c9a2212216ccb706f60e4c5a043f78ae244f478a91fc8763002c63291d917ed0b5611a809704b647ac3a342bf822208be005822e82cb182c307860d08aa3bba088c3c500160a441d8864724761fcc15f80b723a2192416790e5048e1f3c3e987d10fda215c401816505aa43941b886fb046a03641e2800b085a04446a381ff081e12041fb442d8cba4ad406c84b109960c04380813702ae045c95b8a05167e45245a042d5857e0ec48e890e5051e05968e8824b01b2029c31d923b045209740058089010a040c082816520fe1f9c9278f151efa3e5c7438b510f8e3dca15fc3b1057e0b543538b190c7648ec114834d15e204dc6b9839d07f6193436d42d587620afc31d828721ca39d416a87f7073a29141b742d58c7648ec3348109085a0e7215fc28f057e443c15f90e501b20b5432e92b5010a02241d8863b0fe648ec114800b09624abc38081090b2e046c1bb85b71cf23d6479e8dfb065a134c4fc42bf80fe0ec4144863b1cea0d3491d82bf0fee1d1c522836a857f0d3491d866902121d1c09b8367057d0ec61d885b90d4f036416a839c8d3f2ca44fd91e3164d0ec62dc8673168a414c9148d75020e03fc1d8811b0cc7407c1ce462383ee0fca2f4c6e1073916e68298d75051d16a65b18413171514de05790ae89af0eb418a85e30efd134e5948b1b0fde2bd2259c21507f50bce0b3839e84d3046409b41a7a38a0d420b2c0fd027a1b0a0afc3c3029b1c3c3894133985a1c740d38a4f0e35043e20284190a4d00ce67c909c803b101c09b815f0065002e1348133021e0244134814d1aea00740a68269008204cc087916709a604146e589ff217a043c134814d026641fc00591d11b9612ca0a6c2690266043c8b3800b029a16a415085d31b962b4c9208164857f473c3f9923b01aa046a0a6c10f04d204cc0059167057d043e0998269003a043c0a684d7168a0bca26bc10f003a09a40a6813320fe02dc84a82f311d60272179c041228e42542dc8f0284cf217c37741f9876a04da0c1c28900be177a0a6d053021e04cc134800b0f1a0532087c10f01ae09a40c1818f820a19c20c1c10f01ae09a4042807f0266060c3368671098a4abc00e87310266002c08c889d031d060e0c19052831f211c3ae4183803a060c1fc84072422043c06b8269010a01fc099800b0ce2042408084c5255e179c0fc818f0236211c133881f05e618140a680b3069a453409b859b0a6e148426b4267821e035c1338268830704640998215230209a40878c611c6e01fc0058183193a096c79442f38c9e2b1c31c80b4830709a408780d70ce2040410a85e70306046c133c07f001600740a6834d239e04dc00f816d06c20d9c14441a9817e179c43a410f84d200740878d75020a19c432b8fb90e6e17a2087c269010a043c36382670b5219b411481a9105d099e0998269003a1cdc326864b0dde10ec133885f108e0bca087c00b04d201fc00e8cb902660fec10a9181021e16a433682290eb606a432c8fb90c7e1c0c417801f0d0a4502087c01d001609a403f83fb042a0fcc2038cb9029a0d348e7801f01aa043c173866910aa05b22efc2890dea1d7c3a442f38bbe0bcc49645ef80fe07e22f4c6a91ae90d36321834c8b73210c10045b7825216822dac715234516be25d87168b5b046416245a38c0a109436043b7837a21b2099c13300160eda099c88f003a168c09987370996309a099c4cb0265168e06b82690112002c3b286708aeb10148e3454b8cae21fa27cc017102910b63f98af1069a046c1b08136885306c417284d1001a031a200c43b051600343a343b589f6115c36c8830876743cc12d43a998c218dc327828b07520ed48c990a6869b0ecc14f42f190be0e72134c00b04d20eda13fcb791612283c3318b7684d309a413f905284d3002c134821504fe02fc060801d036219cc5a28301069a132c06d86a715a60bc43e0842c869b0a2c80f84010cd909fe005826904fe35cc06a82bfa39e053213fc269042a036c00e80b7017e03040d881c304fe0afc26585b7013a0c04178c00b0d4e2b4c3e08116857f007409987370ce23ee456542ad8d3a2a1a13fc01d04d206c4060800b23a202fc10a828b051e089c11a80970a7a00a413f80ff06020aa480f84f918c109fe11a8097044e002c00e8d690f1e0ea41a6842907e504ce099867084d3002c2a5827f0ce619b426581a90cae09a42d482a1001e) (ReplayFast.packedGroup 6 0x3da46a2827d02e905b63f1852682cb0f841f683d516a9055e3de863b23a2029c3278abf030a43920a1c24d0551029605392290f82109a04fc09f16d60f5c5a5409f87c60f245ac408580163dba016c09f04ba021401680a5051e0a2c15b8397046a025c0a18157001603a40ba8235012e077c2658669020e41fc08b81d91f3e18ec3de91d1014e06140b24143a4b61c0488740a5805a021404f800b02da0a2c15b82ff014a132c1a88d6903ce1bec8ce91d1078211fc3b0925b0286484430e81df21e231248458831238e14341028f950e4e4b941e341e7814a132c88640a585fe0adc042828b046a025c016809f01d20974005907f014a0d446b48d4703ce0f0452581d9042a18745ee41d9801607620f3d10f23a1029601682b720fe0bfc042828b013e03a412e800b098a44f408b80a503b335240f382af03b10296042802d056e41fc14584c5227a045c08380ff0cd2133417f8235012e02dc04f81df0c761ef48e880a7014a165c7cf8185049619340ef800b019a20c43a0834504d615a43938179160e2c6c41a8a3c83b3002c08b8d4903b23c3469e85f71f050bfe04f82d780163d920a1c1430f7d07e6035800b1a8a3da411a809703be41fc89e8f5b0cb613143df80db257a11b46b48639042a07e432780cb0c0a011c7b691990fbe388215bc085051600b404f800b056e029c0f5c2e30cd9079e6938e7f0f5239f20bace7b1ed235147ae85f702e300c41d3416d810a0a3a057cf9905923a1a016c085013e077c074825d001604340f38133056a132c26286690c760a2c89e802d015e0bfc0f58165022e181c3eb92af02ea003c12591ce82cb292c7cf870b0c9a06740ba40af898a132c89e8669013e077c12682a90fae045c7cf402d9cf636ec7b48f5d1a8a17dc01683a6810b027c0ef825d0016022403f8171010a04146ba910f112619c483f91d10eb6196431a857d1a9202bc1438165090a218c7cf40af9aea041433886350cb218ac43086a8810b05c4042807f0112027c09982b5069a18ec16b8397050e439457891cf22ca007c057816d0ce235a43ad83bf062e1a1c377416d8c5e077c00581090cd243d408d853902da318432786d50f3618142c88151218a06647148a6885af027c099817100fe077c14482d70ce2443c3fb862b10f2320c302868711090b5e0b88289013e0afc09982b50c760d34372807f0112077c12e800b098a43d42cb85df227a43ec45582d71f8e3e7c2168e8b1cfe117c73e442d80160b1c6e48dbd17c236fa16bce7b1ed23d6c7b6881b1eb905c6042807f0112027c0ef825d001605c416b80fd0ce635a483f842d050e43948e88d490f560e74204846521aa1efc0b2848506ce10d452544859ec239ec7ad8469007e088a21ac4691e160abc73e41a981fa040c4ff87bf249e06a486a442d85ae02240b8867320fe35a407e808500fe027c0ef800b051208d404b818b0f5610b423290d50f7e44f478a8a4b1ec239ec7ad8f091ebe182c7ae442da22e08d404b8d690e8d062e887818a86fb10b450d8a0506fa28321fbc00b18ca0abc61943b1801639e41578f0686cf002c74182af1e1d0b5e0b8808500fe022404f81df001604cc33b8ccf056a18ec0f58d6905ae0a1c87280b322ca2bc43df83bf08ca0c442698f650602145a1aac3db07ce0fa452f4301801615c46308e371e290b5e04f8171056a07ac044800b057e0a2412380b30f7e0fda0f5c39d03d50ad60058d3905ae0b1c15a8e6485af002c16b42cd801637141638e86857b3e5c2348f7283d7027c1664171813e077c2628105026619a40b8828721ca0d3418082bd026e08bc04490f5020204240ef800b03d6459408d870b02d631ec7b78f9f1ec90af60808109020a0d8415e434da4760ec2180c39d02e3027c082828902e2091c166c377057f002c7a58db9058e39e20b8c09f020a04cc1448235012e01fc0ef8171057e12ec2cb822f051208d404b810502660404084800b22ca121475182c5a3e62ca215fc235012e0404084810506ce0af608d81eb045d0aa6325864d019a0b120b8c235012e002c12d874718c21c2c8b28377086904ce00582cd1cf636ec1658f6a82231cc431b864e813f044404f82a9051e0a2c1cb8235012e04cc0abc35107d6443c6b4857f0e8d04ce08882a9051608d404b8227051e0e5c1b8809f02e2191c05b83c501d2097400584cb098a03fc083866920fe44f415f811705221fcc31d8649014a135c16783010b2e04dc7e487cf02ae224436281330fda0d5457a42a98222027c0b8800b00da022403f80850206041407e907f221e224c6b486710afa47443b182bd06e20f1400590fd0236055c50b87bb16c505c66ba867322224404147828b020e0e5c154409f8222414c04f9117076205c449f8ec7051e0a2c58c839705aa00641ba889a82e3414c08881710ce218d43ad880b1c1e193a15ec6350cb2445c60382890c56218443c88af057a2ffa0b8c07f0112027c1d8911720a6044400584c50cd2042487a81010bde177c1cb828707a60d341f985e707f60b9c2db81710aa50d3639b864b09c63dbc4a2409fa0a604441a687f70ce2027c3ad821510160fea1a6d0530c7648ec1148111069a0a3c14583970b2e138c1fd82ff9af20bfa271c64d04cd0d3682986690fe648ec088807f0212040408d84e3072e0a1c872834d239e))) (q (q (ReplayFast.packedGroup 6 0x29604084cb07d60b3404780310f960d442bf864d013a077c33888850cb612048ce847f1daa2c0a040c08f00620b3404e810502e2445c02780a5010102fe5b183db1625029683f8041001619c46b4865b1ca22f7c2be8a4b2262027e731817e81030b34047804f20fe05c40c5404f82e213241fb8081059a041407e8041011e00c4326809d03be00b400588851ad2394404f919d0d8e1abc02783a308ca0ec48f48a50813f00b404e8031011e192c32681710102132416681050ce2077c4429117090a196c23c8b030d8e4494027c38107420ec2018c2cd013a077c047802d013e013c83f80312476474405380d921ca030405f8107014a318408b851704e214f414040c1a1ca0b3404e808f001603a473d8d451ed2061413e81f880630b34047804f20fe027c04e802d001603a488b8b95001635247cf8030817f0b34047804f20fe027c0058d471f3d00c60ec8030809f0b34047804f0f6a4742027c09f09961f2c1f583511ad2116c166809d03be023c016800b01d2445c6a483c10062059410a80bf01820dd463080db005211fc52284590902181c571843e806339ec6a281850bee00c46eb804f1dd9027e0b8824307ee0b34047810320fe04146b48041013a002c6308e51013e0c0478a80610351090e166808f02e2040c83f818b813a002c6a49117020a35a4020802d1ec23d6c234818b00be12120c5c00b1e1237dc53c82931ca22a420b8c2cd020a027404791d103164392081c081059a041488b848509920b340828d69008202740818e5102c9040e26483f701020b340828a4501fa040c020809d03be023c01680bf02e221c4206811b04860bcc1c083b0859b0b34264c09d05ad0f561ea8a3a82e302fc0608170896713b449144638c0a1ae20f5c3c907c228e20b8c40902ce00a408d812d06dd03562068242813b03540478171081a31842f3809d005a002c2598463099619a407f907f09922e5437b90b9117e0e940f58aa08993118c04e808f0cd21324262c60518121312264c02d08c3118437744b381aa023c0b8840d0bce0274082824288c70274047817108c505f652288850c0a1bc2085c317199103560b884b302fa023c08580d501b20862262c11110b9125e2958527036a15642cd417d811e05c404e817d08c710342f38243948a20e4442417d811e05c404e834d02fa12ec121444d96de448c5d7417d811e00b42659167013a1d4c36b817d21ca08668e7822e82e3023c39b809d005a126a086c56f171503ae07591f6813b113404e8171099a125c0b884c9089a05c42668219256a023c85e873b18c210342f38409013a023c016800b021a351c06d88851b662f745ef8605050a2a8c5538aa924f219ea0b8c44d013a05c423184cb092f023c204802d021a29141a883eb0df615fc9718485805a42643384463811e05c43038111089a027483f8b19011e181c21d801320fe102409b86db0c7608ba0b8c09d114a05c404e802d01d649b20b8c09d005a002c0b88d47154105c601683c5001612c45ca8170889b00b41d0802d070210d60058f52885b213c4b0900308c6404a213c6dd0c3d0bfe2cd8b330b290aee32e8f80834f37340c7ce8f05623c5a084cdb91eaa3d3412f8b5f1dd504062f380cb8c9e178c442409d811e032c04e810108e627fc5ef845b020a00b400580e9221e19c47c082ba8203032c04e8081020a069c07e810302121d8c08d810102d6246423c41018196042432e802d1f02027422d802d0702002c0804109831e032a080c3a11dd63d5473c82231e99027608281a7020600b42b8809c8197023c06586690cba00b47c0875b00160bfc3fb802d25c5032e33881090202023c265834d005a459c06585d10ba6109c117808f0a6e473c74a811b0ada4392213c08f099600b48b3838121a243948e784268197023c265802d24e21334258834d0016044409b80cb0801109e1cf886883cf2acc4f68a8d23ce2ac2065c64b0db605f40f383a104bd027602080b722ce4074065820103860272200cac7045d0aee15d8f8887db002c6de8e7d05623c2a047c08f0ce50f5e0ef88bb0e7d0f1e30788330f650ace68882b308de11ac7e642b39aaa11a46ad4223807e183c111426585660b2c6d8422384ca088a138c517030e027a027c271009d0aee7798f7d05763e121d3c44d00510aee2a8849705750bfe1d083811ea5028631980a1092e205c2a842f78c860a7a173cb270efa2c22047c08f044905c654991231549023e04780a722021c0c336408f899600b4880866d0e06003c00b808f02e10b267a58e7905923d5a0b8c22902e204cc49f91010cda195c31f821508020fea15bcd9f057239c2131c00b17ee32441658c32849f1ddc89e8c9c847f2e2c5c78a610af608765c5911516c507ae131821d033a09520f3c9ed15622acc2a48a9483b33da46a2846d1eb505d65c6869d171d05c6112905323de00b400580e9014a07641d1817082cb059411f4171a41e02940538229168a03fc083802d001603a40b880eb03ce05d40f5824f05ee03040b382e6849f483c1a491010e0507ae0538229005a48a43bf8cad04a2093c0fb828105ed079e0538b45241e079c1d681eb06d1079e311877e83b30e6c0b880eb140505c673c8f571a863d3c7aa91f70bfa05c2052c0a7045203fc08384cb098a1c0405282a1001a176c22a41859cf6) (ReplayFast.packedGroup 6 0x5c1db45c596f2104c5e145b9946202f44cf45b79b0a03bc71245af851a079a202c4050e5613ec15845998e160fc22c8cb75250a2f022c7c73b2251162650e8e9913e515fe35786b70bd90e2e2938535071513a620c84e88947128c07344c98cba1322135ca1504d6430a2bcd16f114d15c653480bd139d15be0168da082cb023c0b243b187623d2a228d13d08a115062b8856e80d301a42574519805a133a02ccf5300b2389a228cd5308a231ec30c836c88df1cdc327446b942211ac6bf84691ad511ae237846b202513d601680c88717149c295853322590de600591f284ab002c94e41e9867e3f0a0f3c1e701d61b940f4845b0dea1b5c12a83791fc2356475585c922d61fe212ac6f50dae03ac21a838b09e9094e3048519086d07a60f3843501d607a4016825313ca265c005857884a745bc85c8253074a13d2129d0b922de0e941c54169a5a6094c6eb825502d215022bcc0731a9515c67d78eb3066a3b822b7ceab1f8a0cfc7f242c980160b221f2ca1700e227021dec3bd077e0a642cc435586aa2c2451f83e51655150e393854281fb03f40e5456d8e5616b20e0c1c1036a046a2acc18d0acd155e0de81b102350b162fc8dd6825b0dac1624045805a0112094c12902590ff629a8478808b0ff4022413d827a0542284c22706ba142213dc11904f5154623083a28a971b5c37744f593ce0dcc4f4438b871648921c2c38509e914e60a88119027914a658d8413160d13d64fd838f16110dae1b58e791c3e0d0c7ac433d867a13d2282cd3b075a04ca27ac32b1e7d0e161c58385141d0dd631e864081ab035404a436b8cf237fc19c8e2c83d30dd40f4836b160d07f621790a103f913ae1d284ea824f049c0e844ed824a465a0fcc4090dae12ea03ec1f900f9138e9668a34891b22f4247848d0e222172259d089218641ca22fc4f520710e567cd8f730a023e52169c34d0fc20ad2163d03b2022117c81242bf90760bba00acf711e863e3c00a8e2484db005473b425f8a56149c2c084f0840f002c7438dc5058e3d9206ac4f3096501e67b28f9b0682389a022c02d008a01e4907809108ee116c00d8207116a1bd48808793132a0352103c3a303cf09b421a40c18eda184a045c69f164605744fd4079845e18ec0228669005a006c03c86cf01820e6203cc02d008a19a4103822f239e088404580430022333491d863b0122130483b8477003601e42ba86050b1e109438586bf042a449c5c8407980da01140168091098e08bc1038ccd0cd2473c110808b0086138c91d84b100f2079c12f84eb0b96434203cc07904da0afa03cc63b075a0b4c3278079012a0e544fd44e3805a01143348207045e473c110808b00860044666923b0c76024423b847500360e7c64e84e306be0d5c2cb81370f1605b424c83a889371bb425d88ae8183102436b83a50182126a271c02d0122011423b845b09c3002c06a40038bae000a26bc5d7117d07ae1ed81ea899b192c45542fd8cb2152a170c2e105f9005601e80148997162427044c9a42e22ca24bc5d710450b3e00582ce82e31a3c0b8441588ee43d2044c0870106022400d80288577002c20a42b18c9a192c016801b0bd9023e11a808e844718e465e418b9bfe385c1588d84808b00b41038e3b008903567cb8e871ee6088c7794045805a011400d8673031600b4022801b01aa19ca022c3a3008904264dc874b16e901165228673005a081c08480450e9a022c02e805b00be0db40aa91cf0f410426016809108b619c432e82bb132a097c0848485952a27b41c38a8688db09b47a940a19efa3c447c48f8501423bca057c00b015e3d92232c0e702350ff602083fd0115104680890170a0a391a201c5270a56162427843f7805a024215ccf991e220ae46e242ad95660ab455a43eb867e0ca474e436b871e27e20b3c36b10a6059a1d4c92307430254590439186b24b8a12bc01704ad0e061c8837583d22a121a8c82f07490c763b485fa84ff402c13f43018ace18a42e242f3809a01e212cc5670a1a17120f8cfe51baa09647f08eab1fa217cc01b91a680f701ec0f8412d825a046a0bbd18b02ed0b3640f853e855f125c582852a853722d4336865707510a0e2d9828282db05b4295428399e615dc2bc8a7285031dac18e840284ef193441880cd22e909c61388c07050209dc1444281980e2d1414042718ce209c43394281a41e22d429481f7117509de11a80970c9a192c37e878484e3196431588610e6e077a12ccfe11fa201e46be846718de3562121c39d028708d404b82270285085614d813683f304d431341d98cd206a6326864b02fd0676145839883171b1c269417f823205fa0c2c85f1b2105fe42f82670e5604da0b8c3af0629059629e825682af0a0c13b8d30823f44146bf41079f8e3d2c33c8e2081fb062407e41038aae165207fc7550e8503f60f7811f030e16ba06dc6510ce103663b88410818312ec302872b0c9d029636d861e813b08d412a808f812e0672040c8af259500c61058614805b13240528081011e00c4326864b059a02740ef802d01821334334810701fe036488b877f02ae1c2c006825881b319a483f81df001647446a483f701b22a8414280db0c3606741a4870902fd036e154825481b3002c06c82af1e1611b469e40d99cfa11b469340c189920b3404780a520fe02040058d47017d)) (q (ReplayFast.packedGroup 6 0x182c043828700da0dc422d866918c2471c1b081630232022c1f983af09b20cf4005871281170464371813702e2022a0b1d1c704ba13cc1ce83f307f605b40b18147038e13243b5871682c7058c1ad80948117022c26cc00b04d90d868e3836100161ae21b7c00b1f910d868e38669050e09741ce840906de13641b085f9040d136612e8287238e0dbc204813709b20d642e483b909db17e415a44d989e605b426c8717259a1c0226cc113040d0dbe279816306b6150c0b6c00b0f1d058e204813702da058c1b74325864a38721decd1d0e8635421a5cb0b0f622cba19ecb3116160f8c24b42ef8c4641642e6429589da040a01ac60b003600d414a84810cd206a4206870f17fe47b20a8c29702a10a5614a864b0c9a061214ac47d18c21c3c8f6849b081619ea0cfce21067a39ea01ac60b003600d4325864d090219a4145847d14b211f445b925d0429040e28e85a081c30bbc07083bc806b182c206848108fa131c33491c7006a0a2c387925d073a1b84845816b0c860d5c09b8103033e17dc2fc90d9245e473c89383f30569067e0058f9500fa15da01ac60b090219a423e803505161c3c92e85e9026d00d6279840d238e182c24084c704ba116c145870f006a148429884d90016067c136cf9b1e8a0cb4743419f833e171201ac60b08fa1034145806b0e1e1d643a984f3238e120426084c704ba116c1ce8fa90696422c0b586430a2244b42688195006a002c03e826d05291e3e7b982411d0d17163c78f74889b171422683e316dd17e606480470bf119f61368e7d1c4619f47a0426d848209b4747478f84823a22305c0450c151e3633483d30561182e1d185510f1a1b1c39587370dda1814372845b003611f425d840b012e2ff49328bd7132a323c63f8c7918660c9482b44bb8976182a3c6c40d0aa2181436083a30aa2006c90f878b98c2126a004c0090b691e1645182ee8d77181420686ba877b0ef41754781923219c236fca41148612dc4c64295852a3de2217c6df085d0a567118f41052a39f2136c24104da37fa3b5c0090b6a0d6c3c546798cf212ba3b4c97d13b91d9636d839c81db35ec6f780ed1f1d1d8645d885f085d054602381508ebb023c12d474b84960a22399c415051d109608c84248e1f22dc145470d8cd21c3a2d1c1190b4510f67cb8ef30c1e10f237ec20f223e03d2083c107165107a67eb81e916511b0e0768d8681e31b0c07887328b4b17dc91382cc8aef2c9c5908577165514ee42f86f488f711ec6eb85ae8317002c0c542a988120aa20f7c64b0b49014e0f78052857f175c15f434d8dba14ea12ac76d04a9098e1a6826285c307b4170468b84561a2a114c229104917be016801a84ff013413f43018e1a0c022cbc2270b2d0966386825882fb05f433945a5844e1bf22bec45b0af9014e0f0805285a3002c168449181521242269c4d30ce500861bd80208ad715ac5b74561880e17ba161c2c3051912f614e90591d4504860908bc6879f0f6c1e783e916a905260a48147005103c607980f11a2d0f5631d91c922c90d9e1b38f60879b12f46e1433783d60f5457e43358ac22c82194c3291ced0cce1b1828885db169441d82ec86632cac58483cd15fd0a761a0833106660a747024333866a0ccc70941e983d23b5c19a83391d6107a676b81e91d510cc619b8331067239121a0cfe51f8a0d0471f412982520c4a2e6c5cd1fe63cc47064749882a0a2a29dc44b0a75151e2a389d2862b0c54204835b0975173672185cd1d651d0e1a18d268cbf037c32f87c88e6735340778dc68e5344f425586488e4f3fb47f34567802234fa13cc27925b10ebe1ad83af026d14762038312857b06342b3421b857a3e220a2c21b03a214740a2471d850e0112174c2e924b51c6e08c84ba8e2f148438884f08ccf15b41ce42e9a1120ba2229c66701c2039422942e985d244f42e8921a892704642494713872a41847e447119c2214aa387c5ad07391c1e08c87e084eb09d477387fb1a6d1b263648b1a8e03148444586228d9327e4594926115e91b0e7c58deb01da35da35cca7f1f351a9e8cc854316291a7e81f907a8d1f422451a90728cf70a2c1cb925a8cf3038c12d467786ae3262193c327067a39da324cbfb2116496a24bcb0b20422cba232c53d06ba1192174d089227a125c77d82e88c87091c145464183da07940e5463f85160e8a31ec5a505d918d67448f9d04fa35321b7c4ed06dd18ce133839c8c5f413c3c085228c57113c64e40df81be23221e8cb0914ae0f445a646298622438a309cd2b182918060dd81af023517de00792308ad72dd42b58b7284f309e430085f7203115ce2b9920c88bf40d422f85010c25117e22f90168ac32c942b58b26831306242b045458ea61d6c10a43eb87d61512313c5270f02150a1f5c3eb1dc60c947df46238c46189c1948e9a8c4f3ef41928ee08c473ff47d5832d1d6518563a9875b0ebe0852309c4f7201d182e27d85ec847f145c11f45fd846a025c0df81b30a7a13422fdc1c10b3d17e60db871e89a306fc0d984d08bcf179c33945ef8c961c1a2b3c70d0acd179e8bb84ce897b179c3d884bc8bcf275405e8a6e85070a0c7ed8bc28bbf129c01745cb8002046c01780df005114b65b18b8513822e345c3821f162502ae055852c8b93049420e42fb93822d8c17d8ada897b12f44dc43b7818e) (ReplayFast.packedGroup 6 0x14840a58247193a0194004827282970ddc12d829910d104de01683e500860114144805f011a116c12e8162825b00b41f28043008a0a2402f808d08b613cc1f2804504ba15040b6410f800a181437b864d021e04ae1aa87570a822ca2087c00507ca03f4021864d005a181c30285d907f2052c1378ce7024e1c442b382ff09821c5455e855881fb0014302808b801600ba032c28906ca0d8c09b806507e500be37b812c800b00b430386050baa00d401783f7050e05c407e87770ace00140458f870751022e002802f005a181c01a86050cd219341fb80fd050e05c43bb8567197210242ea852b021e100c0454005805e00b430380350ba219a41fb828702e203f43bb924f0ace46ec0e890b700b612fc257800b000903f6017802d0c0e00d433485d90ba603f48dd80170032016c0308245044249bc13791cf097e12bc825827b03720ad207ec171005e18143038669005a00d42ec85d101fa079484a826d0a5639242df84cf095e04ac92740fd82e2181430381c10a8603f40058fc9164103f60e0802f005a181c01a864d0cd21814293800b01fa098e1228f0281fb181c2ea85d11eca3e7c1aa8f6f01fa14cc92741c182e218143038669005a00d40178279001600b4295900100fa14ac29385d104c62c4c7b790b1249e14d426184a723da0704197427982e21814303826d86de0e820b8c02f0c0e00b401a85d502e2093e2b3831682e300bc3038669005a00d41fb82870baa10241ad8359212a159c09b8e4d063210841dc82b4805f002c017860508c200bc0168607006a19343028b9502e2047c7cd8aa90d3a2a9a0b8c11f150900be0168607006a0dc430284b105160b74017800b172a3ea41ce824f098609b2017c2dd005e00b430380350cd218141458bfb022e0a2c01685d50ba212c40b884c3073a0a2c12382fb04f105c611a837102e20d5c12382fb04db09b42944171812e1b8c364813705de002c0b8826c85bb00bc145825d005a181c01a864d0c0a17548f68f130a962fec08b8207046a025c1fd83f3030e0b7482c81b9199214f417082f885bb002c1c5402f805a175414582970f320324302802f0386025420d402f805a03241458235012e181c01a860505ba1e7c017923321650b760168607006a133c12280c9052e0a2c33485d906c2011c8f280df05ba12ba1b0c02d0baa0a2c14b87990c0e18142a1836085bb08d404b8047036e0b7428482e886c309741b0441b8c0a00b430380c904ba070c1b043e5851e079a01ec03d0bfe106a0e7c4850911008e2c98023039e0fbc445427987ca2e546a589c1142e44f4038827887cb3dcc7cb8d4b10b220348358b950bea3df423e83e5215513161d28564897f1e7c28c44bb881604dc1a480cd04964aa2256c4c320f912ae03684412169123e10586cb072619d2244c4bf0892461425641dd841201cc3b8839303ba03ea219c0d1112a10cc3c84485897e112434f4313808a079a03fc07f00890bd669d850505ea0c4a1c2c3850909119e1bd838715ed10c604881e6807300b400d829a800b011412e8f73000a4254054845b08ea37147cb8f7d00721f1a002c04504ba3dcc9178abd1efa12547cb8f6f0bea1834312886710d641bc40880050861034e28180d288af12ac83984c108a5113620c821509e1109e334827684bf2c3c6e2410f821e097a017c66920fe0a5c06484c30b0a1e7c10b90b3223612640d98c61124600bc08b8b8484fb363c689827d1b91108e29e84fe87eb27e458d8b1d14a6122458b420d841a27f41058b0c879704dc1af874687173f247438e271f360d0c3c74213a5aa10ea106c20d042627da003c0070b690d860058b951f921e3a197c38b0a4e14ac1b0832e856f2c0415b43618a66186434486e286971d5439f431d8c6a3e4c2e2430d89f6115a15bcf631ece3d6c86f8f5e844f089c0358028816302c4247427f88a61a3a10ec3db07ce2952086c21d14c204345c44265a4160fd20abc265061a119c1e5411f9a6a055c08f42659a320adc1328d1884f33dcc7798dc516be3e5a139c057134e13c20fac8b70c7d022e2b4835504fe2c9c5378bc116ea0c7451240358116182c01a8087050e097422d801b03ea2914005834b0b4a09e4302827306c218148e585bc86c32214355840c84f33f2413c42739d0e3dcc21e916b04e509e622d82788697182c01a845b04ba0a1c00584f304f10cf66368e8a859b007c26e82cc84f33a1c7b9852f087907d6045860b006a0a1c00d84750cd2109c0fa8ed0829f32740a741f5a3da357436a86050e4607d42114241823212ea0dfce871e6e3dca0a2c6c709a503861ea82b48117022c305803501061e0423c40d5819206fc38f408b8c1600d4143808b01aa11d4363878c81ab022c01a84750c160a1c00d8669073a0296326864b014a0aa2045c08b098e10342588371098203845ff8f13028a09e412080d484f30dc4005844c828b2ffc2bb814506de09065ff85f721962af43e2845e828b002c1a540e1898219a4305808b072e131c01a808701060a1c12e845b003613cc070878b098a101c5fe8145079e002c63f41458016090461940e18036487413c8f13052a03841fd8cc90c760cf404a8144867b0be443b8af0828b0654279800b0cf9038600d80e102c6189c0a2887102920efc27c898109d9058e279816c8117131c20680350962)))) (q (q (q (ReplayFast.packedGroup 6 0x1cd4011802d025501ae1b880430b2616342b48023002a00b403586690cb6002c39083cc80d7010c2c9858d0e5e1cec39a80230c9a00b409586708087010c01180150c9a192c12e802d003601ac04186710246133c0c980fd021e473c863812705f2074c82685dd10820524145920700c20f4c1ce41278c9a192c016801b0e621cdc2d68632821f010c0878409080e1d641ce83f10f0d043e12e8015004601ac0418671005a048c326864b0036049c16f856d021d049e12e8015004601ac0418671005a048c3268129080a049c087412984ba0054011806b010600b432680430c96006c1788128824f1cdc2c782fb024e0a2a091c00b024504a6326864b06920fc430f82f88247097400a802300d6020c016911b0516159c0e88123023214ac2028f6e82472c3c5898a17034a298207ed0950515020e01686690cb6002c2be80830b821c82041cf711b863e345af8ef080d7010c1b880230c9a192c0168235050e01ac32886690cb219740058d4705f20f144e08adb17ea2d8a035c235012e008c00a864d0c9619c42cb808300d60ac2041c08f0c36092c38580fc80870054326864b005a006c021866901061d4c38584bb01fb45941694083808619a4011864d0c9600b400d8289046a023c04b82b10afe01ae20c82fa8087192c32680571596086c0214057805a006c42f86f280870054011804304e247f2021c0431a8244741594043805a002c3388f511b72196c587911b0e41008e0168023006a192c00d805700861cac2bf808f0259010e0168023006a010c39d85930e5e015c325801b0c9a14ec035852703a207ec0918ea3077e03f4594406b8086008c01680350a22022a02bc153005a00d400d848108fa16bc16186690c3a497413b4043805a008c01a864d0c96006c295852100ae0a3c1448669010608d409b8143052a025c75182d508320a9a011c06b0046146c325802d003619340c281290e6640bc016801b030a147c02141298e662b2a035c64b005a006c326818500d619a4121874880d7008c28d864b005a006c32682050a3e0054338865d10a2098473a822e80af49dc325864d005a006c0c28acb0087054c8f983071f11008e02b80430c9a192c016801b00462214887806b1892496a011c0230c9a192c016801b00ae151400a84710cd2053c3f084bb01c1015e02180230c9a0054325802d0036015c03586690b2e04a42f6808f04961cc438582f7056904a620c85250e76081a035c02d00360614565847f110a0a1c357802e80af01ac238878080870a2c325802d003619340c2845b04ba11dc56588850d5e3a1c7cd8e27087a45ac01d40238ec6025c11a8022802b046400a40238e9219c200ac02d0192164c122864d0c96006c02186690cb2197432d800b0afe0be40d18bdf038606c40de83ef085207cc00a802302520d64199402388b600b400d882f0cb6214426d8b03005e11fc14380a0802b446c0ca907f0e4215f40118014808700b406485930c9a192c00d8185008641fc02b852b0cce056202bc04320fe192c016801b0c9a06140648593048a070c023814905f2479404685dd1cc60f941b1839d0ada1c5a021c64b005a006c32681850192164c122829700ae00d40ac81c3008e05242fc82f91f4217741b790c71082010c290834d0ada13e2021c02d006a0dfc751804282b300b40648593048a0a5c326864b003614ac71885230afe0dbc2264057805a032402483a70e3e015c2c9864d0c9600b400d82770a8a0d343f0851524cd015e0168049074e1c7c3bc80a3014e032486380551cc6192c00d864d030a446c2c980b70e3213cc323825d0742015c27c82f924ce050c2b685dd0d222104239862316522c2457f820d0ee20f241688d631ffa05647fa43a7805a1de405180a7213e032402a8e630c96006c32681850b26091414b81e3036e06f417c85dd167613c4292856d0e561d1c79443a1805a032400d82df076d0dbe016801b0e12398c04788990b5d0da636c84e485f300b400d857f05f10d8e08c81b705ca05ac1ce4361a1e20da21a5d19d00690cc61e78330866f3ee437786d30da219c4907800504510a76254847884ff1784558426b8c0e00242404265853a2ca20f5c1eb07a1064e205864b0c9a00b400d866909761514229908922f609fc22b84b30496064c13583ef05621cec3448264865f10b471b846a85ff091426880c885f714843c4852485f30bbc3a0864e85df18dc3ce42e18e423e22137c16b05d1014e137805b001a014c0db820085bb06f42ef85568533085418642798012193a139c47d093e1202136c119085508861a5866c83830b341d3403d9fca3f2c7ee803d1c7d05c64e784b9175d05b6039899e82c7176c2e9918f0cfd052e3bf8537039904b6144804481d7097402280ea821f133c32d866d02561c243978e310a42043c09383e48257133c32d801b0e7e1d0432580c90b0e046410a827f0e7e192c2d6829501c1043e267801b0a4206843a086ef019a1a3438b862b073901a60f9806881fb0cdc3ab4065810a0df2004c00501fa181c302800901261bdc03281c7001647cc1ca8bb080cb1bdc2a0804386f22ca2004c0050c0a1bdc32680090f3e44240954009800a0f9407e80430c0a1bdc3268669005a181c2ec85d50ba2043c0a38045051208d402f8097029202342608475025a15740dc81c707e6) (ReplayFast.packedGroup 6 0x16b403384cf08ae0cb2166c00b0cb619a432e81a30e420d9a0ebc22103ae19b201cc0390dde1b1c36982b0815b02b40dcc3c9051502b692b901f023602b425141ad835a08840d681c7035f1dd433641ad876200b488d82cd079a00d40d781b9035a1cc408d835d0cc600d408d835d072e0a2c187834e835f0ec40d7828b07620f34016803523760054937435d80ba46ea0d7c3b1059a06bc016801b073a0d74126840704c20aa20d7c3b1059a0e5c37781a10daa164c0dd81af24de0eda1e6c3cd07610b361d882cd079b005461542cd805a00d40f983b122360b341e68129099e064c07191bb0516050c1e582d50e5e41221e6c64b03e6079488786710156196c39085ce87631544189434180160ec217bc057074500f61bb8341007902c6334813701610bce00581a680d3104417b80691ca905c60b88b84832f00b40878639066e00d437b82f30c9d063e434859102120c1c1c99085130d02c631c802d0cb6197424580b10aaa063c087864f006a0f340cb847a879b00b401a865d0cb60eae23c80d50259063e31c865b0916421c83b865b005a173c3908c9b07f502c61d583cd005a006c32c87550c72196c24580b10ac629248439077021e002c01a88690b9e0cf42e083070dce063c90443cd8cb618e4058802d003619643aa848b0ac629247dc43ab8c72196c8439077005a173c1fd919f0e4104de31c802d0036193439d87370ce2002c32d8659105e122c45e80b10c26442c09b9289001e005c3c0843f0afa10fc911839517090cde302846e854f015c358802d0036235a133c64b0d9d015e02b80770e99015e02b826702ff1bb438d8605005a006c355882f02fd099e1338056833b1c6c354407780ae067433480770e56099e30286ed0e36193a0cec19d008a015c2d781ef0cd2181401682450c9e18dc229419d80ae067420a8158833b00b414b82450cd2015c0ac8041054e18f40c180351e050566334828b051e0f3431b807680af00b400d8c270cd203241228297033a11348f686ef00121bdc789854b066e099c1868f030206192c08b83ab0516154c2628057059a12fc0ac43ab87a63aec0058a85155201f41f481c30755114e14783d30b5d11360ce802d006a1bda0cec02d184e0914334801b082a181c37d85bb0dee0bbc2a583cb03390b760d882dc888f002c6454095812a125a1dcc2970192440c1dc42f185e21842173c00b05cd10f6772873c885b083c895415986620fcc0ac87270d4d10ae0058b8316c62e3c4e080d10eda0f8c6b344298bba042a213c00b1729072e0e58e431fea456c27e8fe68847410423e4421943e10761c38b20877728ac5a483bb1791106e4ec8bc8865b1d7414542bf8e8a166439e42ab8b5a040a08cc24b057d01be155806f0b563962037c32d00dd010e08c804285bb046416e42ff82320bfa20cc11908510a6608c829888170464213430d82320c321e5c11907950ebe08c83ae85bf046416f4409823217ea203c1190c01101608c84e8880704642e54165823205921fcc1190aad0dd608c837487ef046424643d3823213aa13bc11904ed0f4608c849a842b046410a43cf823215d21a7c119069d07be08c81ee879b04642cb43c9823214f21dfc1190c61000608c80008773046424c43b7823211721dac119088d0ea608c841c85cb046417243a7823210621a2c119068904be08c812e8403046410041f7823207da08dc11902350c3e0169101061e443a1d0c119005a006c39e81f70afd034e7218f67033e3d6c0698e7a80d3140c03442bf97260afa0cbc607006a0a3a09ec20b032d039e08c926f01ce04f21bfc02d0e410dbe4fd8373140d0da623392da86c718ec13c430f8326133a0b3c011061e059a1a6c3710de90cce08c871e81ab496c84590f080d3140472c40678232010406a80c900ce01a488d8518864f10fc00a864e843b013c239803482ef087458383e1147902ae08c80aa827306541c3813902ee009a113c033044d0c56953898f0ed101d612e807480ef046442e4075a54a01d403b898685f7138c86142f9893e421a076c0ed01de03cc6e642f78822227c281903c85e3494c3ec42ed85223032171c5930b163cba082c10508ee014e02991ba85c300b43d342d3809632ea029c11900a50b463af8422859b04642fc42c380220b3209bc5eb026d0ace260907c854f041441f40698eb601a214ac65d114d090e0168fa0841b102423241fb8ebe0ed20d2c67b051d06162eb82ec82b3178c18a414f878a0c9a09bc5dd06d104ae302856c8253196c28c40ab81560a82093c04b0a2a441a091c00b043500be06b802e821f181c5e940978d6a1bda041c0830ede1dc45b3408397321dcc5b4406ba2362c3a033c04123c9018e0648dba80af3184206864f045218e417490890cf1010e781831b00b601743504023846a025c6f4806300ce1a8200ac02300861934920828b00ae01ac3348143051e10ec007800d002a020c12584cd0739020e8e782d5056901ae01686710cb6002c2e082e080af008c021864d24820a2c147843b001e003495587350e761cbc2c6808f056201ac338910f00ae0b8c314887880d708d404b802d0cd2133c0c983ca80af00b400d8671221e19dc42840438c96193403580570086164c2c68023002a00b404186711596196c10d8721161e370a041c0430e7619342c9858d0e5e)) (q (ReplayFast.packedGroup 6 0x17404a402380ae1d9c063802308b6010c143847709c1010e011805701ee19b4016801b1f720bf40694023823a00b428c8023008642cc18d402380ae031c880811d0a3232e4016814f0516008c43c411d80ae45da011c023216637a2063c14f018e03dc016801b0cae19647dc8129115e0114069c47d0c12108a063c02d052e0324122879f098e446c2b79103042e42cc80e80d31f72330406340d3805a03243cf84c7048a407485982170ade446c1dc80c781ee00b406481b302a2456c08b8b851f3e072a017c02d005e0322051c4f508e2029c05184c108ea03dc016803503ea00f401683a324ae0e74045825d051605ac2fe9111001619b40d1855319920cc406940a788ea0f92051c4c108ea00b4023811d0b5e031c87880a3014e427c1478168823b00b42388035023a070c0a58163814e066a0a5c047005a031a07bc0f700ae00b400d82fd0cd903de07b8133805a0a5a07bc14b00ae00b40b184750982313409986ef054e4b7422c866d2202069407b908b02d63b0c66082ff224d058e0a58c75029f015c336414b805a0912099c37505f104ae3a986d5061903fe56f80ff138d03ce2db80f30d85046608183af0751035e01689b0812b016c1fc408b9f5218fa027c04f0d6e08ac34387371111013e39b808b007a0254027812b0a0a0fc204ac0950eb61a1c09980d70116120423e83e5094a04641458391073504661ab853121e2396c29f40958266025408c83e506b60e7208cc045012a052c1ad811882971cdc045804f025604cc115873902c60bd2099c7370d0e08ac358888881af1cdc099408b84561a1c04586b10e5a0d4439b9237075a00b40958d3a81171a1c04580d70d7e0e748db40d781161ce439b81330c5d022e06b809506b60d9404540d78e6e00b4099812b02961a1c39680d70d6e053c18c8019061a002c7b7852c829f0eb469d40d78e6e00b4099812b0e721a1c35f80d71bfa0eb415c414b805a422c445873702561412099c6870c1208ac444412b807a032208cc3650511044e1ed834681ff033c21640fd805a006c417403d805a006c01e802f008a079c14d83a2805f00bc39b872b0e6a00f4016801b01fa074c82680ff07320e8c1d281f90d6621bc45d926f031e4264422920681ff00f418940fd807a01140f3803d05ed019e144828f00be1d7201ec02f00ce181439b872b0e6a00b400d803d03a6413415a863b01fe1a1c8278125045204ac36d82d30c2e10bc381836d006a03f207fc0670c7600bc39b872b005a006c6e983d5054603fc13488490bed03fe31d86050eb61a0408c8228807b00f4033802d008e031c00a85f6807b03fc863800b005e019c39b802d00ae005414b919d0226019c3258015005e1cd439b92670c0a00b400d911b02561b6c35f8c510cd2196c65f86850d0600f42be83350639044e1ce8377068103fe01780670c0a1cac016801b23a21ef431d87611ba61a1c114824b085e3ca2058cf471d1a0cac71540ab888e1e0a04fc4470ea10256396826880cf19b432d8066811704b42d7406780ce0a3c0458041005a3e84112408b80ce0a240458bef15de34ea033c09517de019c04f409580ce022e01787390265019e01780670e7219740d1819a80cf03fc5f781c3037a019c330814b0449019e07f81bd036200bc00587550eb600b432c83a10ce60a9c250839d1cc6019c100928708ee11d464e8b4f2401019e145901f05ca083201ec19f029e0c946ff402f805e022c0e281c7007a02c408981930bc602542f1808b024a00bc0dd803d00ce0ec48638311015634841474193838a071c2c988410266063e86385f7239d044e0708132816302c4017808b037607140e38593007a019c1d88113031e374c147826d03e60ed415a418fa1164162089c0b1005e022c2c9803d0bc61c1436c86930226431c2fb82a08227422c8dc40b1805e022c0e281c70b1600f496082e30bc6374c04ac29f0569022e033808a805f00f403383b1005a006c04a81af04e20a24147805f01620b5401782de816308ec0e94095807a019c1d8911b012a19b400a827105120a3c0a1805f04b61d7416a85dd0e1212f41bb833505cd02560588067076209c401e802d22361dd413082c10cd2196c0e1818f0b9d00f632e803d035e00f4033809501620ec433884b104e20ddc016801b22361934325801505d608d412580cd0bda1d041d383c51a063f747ef8fe50ad613dc81083ba81631c2c4a94095807a019c1d891a5048e2d4c0d083ef05d500f6887802d07620254058865d0b26162c033825d00361c640ca81930e5e124c13881530c9a192c10a86db080a06b43a5873305620d141bb803d1d46044c0f841ada1e21e120c9c095044102c688d85190326088204ac73b2201019e04a83ef00ce00e401680b10c9a192c0d687070cba459411741ad80361d92058c09507de019c336809f8cba0b0469d40958442019c0d681d30e5e00e4016801b0c9a192c04a867109a6443c1ce82b501c20c44160409580361c32033c1ad06e20ec4016801b2236075c326864b002a0a5c1a5919d00ce08ec1e283ef0e62025400586690cba02c410d809e812b19c415584b100d2025211dc1d7076200548ce802d052e068413090e7092208ec1a4892300160ada033c1d707620054016834b048a192c326801b2236162c39d872f1fc60b3433883bf042a) (ReplayFast.packedGroup 6 0xbba080c00b1e762d8c5c68b8b23d2104a074c00b007a1cdc0cc805c8197040430380cb2482420c62d40cb820203a400d8607024e032401e80ca824f181c093847f244608bc563910f002a0b82093c10108e6316a092cdc11a2637246df8dcd04fa17cc85590690f8504464cf8ab1156a09fc55782110dfe0a02080c02d0c0e26c4080811104ba00b4303910f002a00f40a78c2b139e410402e814103150446088860702010446016899f0c0e002c01e805d019226c411683e71cf60444092873b1d023a2469181271d0a157c2a3414f8c0e473c016863b001e0c9c4cf414d801649420a5c0cf01a22b248bd8b2c807f4b6c1b4836e806f00fc6ef80371d7d00fe01f874e828f0afc1fd414586aa0fec16b413d841e103c4028797112a121c56241378cba196432d82571179049631c81370c9d04866a9822711f903c62eb800f191a191206bc76d191208c206ac00b1f1103163ab86f704c902863958268809700b401a8607021e006c1028c61205e1994025800b01420874162828504fe3e52050c04b008a11fa025c02d006a181c0878ac708b60284016801b006a181c0878c61040a1994817812109be103440e8ac7018a012c10e91d501e2035409283fb07d6035a06ac65f030a0352090c02d003600d4303840d040a30ac40e8ac70096043c0a3865f0242087409e80d5184e495a09ed1d50069048622d80a188fe1c7400580a0818b00b401a804b0c0e006c062824301923184090833105ad04ee21a873b03be099c0264115809a10d2083c0a308f9036e1378bfa81a74a9403a816d13d902ae00a8ac680f700b405580350c0e40bc2e384c7221e085c03d80c90e76163421f800f239e0ad2055c0db005a034c00591f3098e443c8d086f700f609ac0968b7713ae2e9c11a80aa81b740bc2e3821701a6002c8f986f70e761634049810681a7181403d84c70e6a170200ec615003900168808057045e19743389101005a006c063863b0d9e0014327406387f6145c005802d161e018a063c1a9053502ee11a828a81730cfc1944095812a031c4ef4097a13a116430c836080f700b400d84c701964a32001c04d005a006c05c80030bc60dc43674003817200b400d83710006176c3674003817200b400d837102fa00f437b80090d820dc437a86d70ea60e140338371017200b400d817d0dea1b5c3cf86f700f612c4001805709ae07b40f28641039a0f142b4800b222a4b6a001c0b9070a00b400d837101760a3c37a80970da61b440c18877000502ee1b886f706e200f41c280b90176168c88740bb83060a3a05cc3710ecd02d60bd829302dd02ae5758bc504664244310408982ba082403980da8103137c630889680bb002c040805d14d602240558a31005a264c4f08071041244cc3d188010136295a055ca570112020402e8a6b0d9602ac5378acf001619d420984b10d2a1df42b4802d132628fc1c4821f14e629a400a843c8157295c4f080810ee2022402e8a6b0016082c608841714c220043d1883d226612ac9064089810227841c68a3e80bb00b44c9805d14c2020452b89e10016077425a92c714cd0176040800b005a264c0448a6f14ae27842a484b714ce3f3c523802d132602245378a570102002c4f08549096e299c224854d10021e8c258805d0705022601680810016295c4be877113c20e4c20b88010f4604ec0448c9d027a291a044c02d1326073c53380d114ae02044f0839300161dc409d86fd016e171c0f281e112fa105c3fe87d5100a209c40383ff119a234422080d3028a0a5451b86550c2208dc24e80b9017608d41488293090602d404481151a02291c366815b047a027c055877b0a9e06020a2c04501a7171c0f18b3b03c240bc263800b14ae00b44be80810ee227841c984170ffa1f5440087ed039e299c4c988cf01a504ee2e381e31676078481784c70016295c016897d01021dc44f08393082e1ff43ea88010fda073c5338993119e01b4069c295090228dc32a8611046e08d41488293149a034c77286070299034e04083c307820c141a98a47211634041fd83110a1a160c2774081810200b44c9800b14ae034c533813b06e2156c0a98a60827704ec069917714cd04ee0408a570ee600b44c9813b14c2480c42d8807001612e489181eb14e2233c2b082bb14e504ee0698a670cb6295c0408a71119e002c15984c10c8e099c539840d18c20f8c0b986f5151e29b43a98569235220b437b40d394ae29c4069813b1972291c1b98a3e827700b44c98081096e295c08ec00b0825034e016899301a2020425b8a570ee628c42f289e0810329c4537802d1326034c53091a114ce12d44f0807301a202045398a5713c2002c3b680fb06e2047206dc4b508650206467808103b20a6a040c0d314c2233c06d865b0cae19647dc8081065d036e0d4866e81a7233c2638145005a264c263910f146e033c52b902f13c208240058a7304aa034c3fe859d0faa04ec06d82da82770a441498a4d07f6303208ec37b2562291a07bd0a30611034e0698a6b001600b42e384c7205e264c0ff85690b02295c53683ff0eda0f8c31086ff18161ff43ff864710ca08c434a867117d619442d38a7081a700b4817899314ae15a42c086210eda0f8c53687ff0dfe2194392869523da29c48608a3e818f04ec0a089f8812b04ec09f8a3c80bb01b423f40439bd2))) (q (q (ReplayFast.packedGroup 6 0xb40058ebb07320d7c1ab871b04f207bc017803d0e0e09d413e80b9003903a62dc8dc480770114016800b0075035e3348f888117018418640899f120ef407980ef01da0d0c6c7404180f201f41b5802d00ae0a5c064803d037a103418b835906660104045407386e226b420989b480a72c840168089096201cc5c280d700a60044339405396de014c00c40d7805a0224258800b00322dbc1ed912f0b8201742b885690271022604480d716de01cc5c2800b1f1200f42638bb3088a2eba06bc02d139e02240398b85001601742b8820316de3ccc20788050f2e03e40688b9f09823e22044c42116dd01ce01689cf08b601cc0b884b523422e7a039cb6f0032107401689cf16de006400581dd176201cc22d894d01ae46845cf80d101120c2c5d58bb30fea47b40bf829a81af002c5d78027082502c61c0843480df01bc1cd82df07f502b6083848080df1934325885f0e0d01561058573013500d6016803480a70e1c21a401d803a0172026c06f009a0ce402a404b80fa02c402b86ba808f07dc38583490cb20f5a011c1b7038a170c0db81ab00a60f240e181df01d2011c0a492270a721a2c06b803d050e00b402581c5026a0dc4011839d24ae1af4056908b041a188c0c484c1094e15dc48283f481d3035c02981b7050e012c172901f00460e72029c0e9005a012c08280530386058c0748e4d009503a614580d78096008c1d1404b81ae03dc06b81c303be06ac0db804b01fa012c07481b7203e0b92025c02d038606dc0e280d722fa077c0d5804a81d3035c074839c81fb06e40a440f781d20e8a025c27b212a00f4025867281d3015c5f5866b0d5a1ad407e40e186623d9206bc02d02a1032e02b80230ce50266168809880eb01d414740b98172411a03fc6d30de9010e03f8042818f007c0b34025804a0b0a05ec2610d2102ee005810c815706f420c40a58dee07a204ec00b0b5102660fe816480ef1d4c0fd4075800a060a031c00b0679014e01a805280ab0c8c19d8e00809b39647de832100dd00fe9048db8804f16cc258889306fd007605e89b08023004401a4019803201341c28cb9007d00665078019144a1dcc01689870016256c402885708264a3c25888931439006600c91a1143900665078019144e1dc40168987041e002c24a80d1004e003400e8371013620143fe88270faa018c25a850b085a01b405b910100aa1624148844102ad018e013800d251a285a013c02d130e03445078019144e1dc40058027142e131c031805d017a0f84890806d0901018e263802d130e083c005879f22fe446c8cf8a1f144628a42b483e30d36035a013c02d130e12d40688a0f0032289c3b8800b084e01b402680fa803300b44c380630986287406884b100ea0064507809d013227ec0068077004e44040368a2913e60f7c32a80bb17e902764c380d300ee27ea04cc02d130e018c2618a1d096201d450b8019141e27ec03b806d084d009e0168987041e002c88d805d07ba009c4028797017a03e203bc0d1041e002c44a830b0f2a28a4401911b081e0f7402e406380ea018c339407580f64a3200cc3710af2006436b803e803301dc50b83710fea288450786f1003201d432e91010142067203aca1d088600b44c384b5001627cc2c48075105201b43ee831f0b5d00661b88a170032048a03bc4c300c612b203ac02d130e12c4261848701ee2872031ca1700b3032c0914055930e27cc11b8a1c803b045400cd16f001a19b2009c28319e5003600880190c0e01ec21b879f0876004c00680cb082a002c334807b0986031c630806308aa3cea00cc0cb082a002c00c828f08d90066303801100f610dc0659083082a0e8c00a807b0516002c33484c3079e44f479d8b8d171e2c4c34e80ab034d00460658415003a11c433485ef003200440f3805500b20e7c05282a905be0d5c12880e080b3015406584150022079c00c86690c0e002c56383cf00b2069c75d82ac80ab032c01684150022079c00c85ef0962181c323802f019201540249041048a318402c88711d76096415681108023032c20a828f019600b433484150c0e002c1458059005e00540f7803d028630ac21f805d0022040c03e90e913610166065802d082a1f5c31b871b06be016412286fb0eb9016630384008033007406585ef098219a422d84150c0e002c3728077000a031c2068ac70fae18b431b871b03f21b1436a83e506e21bb40d3805905160f2c00c810b05690166016800b013a3aec47688f1156a2a1c5558a7b151a267c556833d0d321a8c32a816110e6183c178401d803a032c3038437082a0164094801502b20f3a02cc01d0196094c3038789210604a407483cf003a032c30390830f12094c20a802d01d212c4005800500b23cec4e08b6317162b6c11f8aa1019e000c03a830280b3032c30390830f1210ec006801d0a2600b4002825301d2109434a80130962191c1ec86490256090475d86f9133e2ac455a811104220a042bd818900b90076303878901961054258800b003a3cec0058a1700b20dc42d4401d8c0e032c20a90830f1210ec007801302020f64016800b003a2fec145803b81a6352a00ec6690a321254005844f1b8a389c7c2811f1d0e3e6c04c803b0f7241c44fa841f1e2218b400e82a48203032c33486070876004c0068519082a12c4844800522f618ec08082990c3a) (ReplayFast.packedGroup 6 0x19ca004c5f701cd000e00480030962007c00684788013000c2588893002a000c25885c1148a1c6c007802d02761f5c005912f0192007c004401586fe000a004cf6f04bd000e00480d50982000c010802d0036003c133864b0c9a007c21a80150db6019200ac00f00120354260802d0036000c1338431086a04ec010864d0cb6007c13487070142033405e824d00c9004e0058b8b16c63e7c89140038012196c00f8003095e038c83980d5098200b400780290dea01fc36b825b051210c2001c0d5001e18e4016801b0d9e002432d83cf0056130400a90f5002e130c00f8003212a159c0e88c030446004c163402b80120354260800b0c72003c016801b0d9e196c1e791f317190056007828f00120354260802d0122003c006863900120354260801f005a006c36781170161002606a8015005e1054019801f005a003c18980eb025a01d401b805f0012002c046802b23fa015a004c009001e0c4c0968075007e103433483bf0ea6023c02f801f005a006c043807b009a10d4001859b031a0af4287801b06ee32741fd830106aa0312026c0410b3d00fe334800f086a050c1bb4015805e011401b800b002900de00782890cd218e49568c1504f21c240a18066802b00bc0078289007e013403d808700be097400484150066007c016801b00a200dc040801503de0e540294051801e0102026c02d001e0104064403f805e00b413180330016003c01f8288806f00dc026403380b200bc20a8032805f01cc017403f801e1464016803f08560104587404d9f3a3dfc3e38f74807f131c016801b001e01ac13381ef007e2e32025c0cf01a22b72019c01f010900a60078114803f00a401980c30066007c014800f21e219c423a85ae8067007c007865b123243c403085ae803f00a403d801f005a006c00787f508961124019827708162b2c06b803d02123d941ed83e10dbd00ce0148449001e1fd403d801f005a1aec01980a500a20c1a019c029001e029a014c02d001e10c4007802908a2196c0258d530dc200cc0a1805a80972fec0314033801e00a444984508053007c016801b00c618745fd913d24b60ba432d80e50c7609dc13c92c3001e103417d824f051d007e036806f005a006c0078073009601ec239801f04ce1cdc39d8015159600b40a98f89072a015200fc06300963184037819700e6021c2398061005a006c0078a45003e116422b92c30766037c06383f2803f003c039807500de29146b4804b032e021c016801b003e00940e080290cba3b3431e402988923184206847300f6018400783ab07660ff404b90ad0c0600a467382ae805302ac117401f80961124007807300ea01bc5228d6918c210340cb808708e601ec030802d0036118c00f83ab076600cc09084ef032201048a6401f9ad200b400d807707fa007c01488b109ce04c42ca804d00d22c8200fc01f01ba13bc204888680ef1f1422f8052809701cc030806f001e381c03b806317f6012c3fa908b0e52043c21a812306f901de016801b00ee1c1a039c00f051d01be007806f00da01cc1468bfb08e222da039c475249e47ac045406f80da19a4037870700b501be007828f0dba00b400d840b04f218ec00786e108ea0ba4144406d808a00ba031c00f0511012e89e865b0a661c1c007804a80b71c6c13c40579e9e3d543e38f4c80ab0de420d4051801e0de2010c00f21ea008489b404b87f601060018434807726dc4ce838f130900d60138b8a805f003c0f34021802a079a00ec5bd037d005e00784348023015489980510eda0ffc375920d091e1b2c2f990ab0c1a1a5c433906b20de1edc0ed884d0ca6027a007c05b003a00f401680110c76474457891cf158e003c3028607006a002c00b803b1f120dfc10d821723be2c4c4e090950a72022200bc01d007a0d8c008c00d0016007401e840d18c200b4323802f0022005c334822f0046012c14b811900f1005e00b8011003a00f42068c61005e002c01a8f8900420fb403182f308d205d2010c01d00460102008c035003a00f4206802d002200841178297048a1e64781828a8043007401e8c61001600d40088021045e00b402b82630516045c6a380db05b9015e01e927d01c1008601a8b12802f00440058035003a00f42068c6100b600b402b8397005e005c12d828b2376159c18b807d162601f4145806d072e00f40168371043612c41f682b505e6062c28383c500e601bc5008b1100422bea039c0730f3e26ca037cb090eda03ec09e90212342052a02dc01d007a01bc446863b00b501be0088287000a495a02dc279221d00ee31d80b315e24b0a00bc03b002e00441458249043100ee0088017050e016c0aa8218805f00b400d91c707a22ffa00ec00b005a006c0a2864d0c96004400a803b226e01bc334802f01260072037c093005a0324338865b001615f45878b85012a361201dc00d006900be0ea80a0803b03247e485711b8900460058011005e00ec75d801d148a2a8438d821b0c0e44dc93b864e807700bc00891a1227a00ec016801b0122026405c806f07f502e6005865701ae04dc19b8f3b01922c3c0924099802200ec10b80b90eaa19a404c81b5233d02e605c867080770044016801d225e0324103401d805a19a405c80c9003a00ea05cc011098600bc25f911b0b46154201dc00b01d100be03d8011805a004401d401d808a)) (q (ReplayFast.packedGroup 5 0x2a82000c4f50392008c02481b1037a116c21c9083242a14942e880011e76002602180088003000410985330a6a009400a4017805a0cca00ac5ef0805004e0168778802317bc44c4009805a3c0a002cb6300122e2c0088371000e003426180150032005400684c3005a001418a801106e2001c00580170dae006c20788050f2e034c00580128037000c1e280471495005e00383a30021005600684c3005a001418a80111322270c1b8800b135e0f7420787fd0faa0052002c0070012005c552802d138e2864038801106e2002c1d1803d17360c2c067800515bd005e003801106e20034261911b002e0066005802d01a62e0c0608b8e802f00b488d89cb0eda00441b8800b130a082c20b87fd0faa003426189c3002b001c4ce800b0006440475d831f1351004e44a8b828023004400386e501610046003802d002200ec21a4011800e002c016809100222acc0098a1a8023004437a4013871e43fa008c0070dae02c2004c007001600241c0841280131b5c1a6811c800f000c8808013003200445b18009000d0046003801f002247f404e4007802a003425883c500222d8c8fe8003005a002c1fd83f1161e005c041801b0f6215a40a3804f000e02ea00bcb63005a2c3c00891fd000612b401089c0802b02fc001819b005a00445b191fd004e1ffc3e68ff9002e02dc1488015059e17c44e08291005a00445b191fd004e1ff43ea88050f2e3fe405b825d0016083c56d80cf01ea00a416c4015802247f400a402780160364207820f1391005e0158177004e005a015c00b007a3e7c73d8f9f004f009c165800300163daa014cde1078d009e0058dba8043002c107804b085a03e43b8879514c6200c8fa401fa2362e3a00dc00b01fd0046001802d0022179a009c4b1001900462f780030022236c01c8011800612b4008802d001627045c78b6300322e0c067862107c6002432a87fd161e01743ea87f1016a08e416d8b5717120fec17640118006440456d4009800600b42f3800300224404004820b04aa1ff43ea88050bde002c256879f170a2cf456d8b8306f6056c5db8d09029a0a440bc8b570f3e082c12a88010fd20f8c38c800b162600c409f86a5170e044c36a91ed060a440c5ce92dd02bd004600491fd04160954400887d171a2cf436686e9170a1e7c01a809c8013082c00482550ffa1f5438c8003002612b48808b83029a2b6a004ccb923fa1c64001802d0016250c4a389c116ae2e340088187170e05ac5898013095a085c3cf910102362e1435e87af00122282009cb8b004e004a008c20b0136200443e883d0f46201c89980710021005e0058e7a802b000c164400d8006) (ReplayFast.packedGroup 3 0x1c02080050002000c057400789ea001600190528003002c002845b0196000427a803d004602b4022825d000e1af41c5400780020014056804504ba0034051845b019613d401e81c9004600240088522800b003425880cb0002003c0028b9500864a1a002c005000e0e7a008c39d193a16c400e400989ea008c0e4852b0a4606f40098273001204bc008829c802702a41fb8d05210d004626584d5025d002602180108003000400484770019002600484f5037a012400b901f00260a2c27a81bd002e090c09981b1079200f40e48023001e005407891110852096a00ac65d15d1002606583a2800300040048007023e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27725 : (runProg 6 (evenMask 217) (s27725,get4 s27725 0) p27725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h86 h88 h90 h96 h102 h108 h116 h120 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z7734,(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R (R Z4978 u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6070,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R Z7040 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z174,Z3863,Z174,Z174⟩,⟨Z988,(R Z5222 u90 90),Z988,Z988⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6360 u88 88),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u113 Z2940 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z386,(R Z4374 u90 90),Z386,Z386⟩,⟨(R u22 Z1196 22),(R Z5525 u90 90),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2153,(R (R Z6682 u44 44) u108 108),Z2153,Z2153⟩,⟨(R u63 Z3128 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z643,(R (R Z4737 u76 76) u90 90),Z643,Z643⟩,⟨Z1403,(R Z5749 u96 96),Z1403,Z1403⟩,⟨Z2375,(R Z6882 u116 116),Z2375,Z2375⟩,⟨Z3326,(R (R Z7536 u88 88) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,Z7781,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u56 56),(R Z7084 u88 88),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u1 Z213 1),Z4002,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),(R (R Z5268 u38 38) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2006,(R (R Z6432 u44 44) u108 108),Z2006,Z2006⟩,⟨Z2981,(R Z7226 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z434 65),Z4466,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1291,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1291,Z1291⟩,⟨(R Z2183 u108 108),Z6747,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3198,Z7442,Z3198,Z3198⟩⟩,⟨⟨Z693,Z4780,Z693,Z693⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5790 u38 38) u102 102),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2401,(R Z6915 u82 82),Z2401,Z2401⟩,⟨Z3433,(R (R Z7564 u88 88) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z939,(R Z5107 u90 90),Z939,Z939⟩,⟨Z1765,(R Z6194 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z7118,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z284,(R Z4116 u76 76),Z284,Z284⟩,⟨(R u22 Z1090 22),(R Z5421 u90 90),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u120 Z2062 120),(R (R Z6514 u44 44) u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3016 u90 90),(R (R Z7254 u82 82) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z478,(R Z4550 u96 96),Z478,Z478⟩,⟨Z1307,Z5615,Z1307,Z1307⟩,⟨(R Z2240 u108 108),Z6791,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3226 u128 128),(R Z7491 u88 88),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z713,(R (R Z4859 u38 38) u102 102),Z713,Z713⟩,⟨Z1497,(R (R Z5812 u38 38) u102 102),Z1497,Z1497⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6951 u88 88),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3496,(R Z7631 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3771,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z972,(R (R Z5148 u38 38) u102 102),Z972,Z972⟩,⟨Z1822,(R (R Z6274 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u127 Z2847 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4188,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1167,(R (R Z5473 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2116,(R Z6590 u116 116),Z2116,Z2116⟩,⟨(R u127 Z3063 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4656,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1377,Z5704,Z1377,Z1377⟩,⟨Z2343,Z6830,Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R Z7515 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1514 22),Z5994,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2533 113),Z6999,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3555,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R (R Z7749 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z4989 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6094,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R Z7044 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z186,Z3873,Z186,Z186⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5228 u90 90),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z1896 u38 38),(R (R (R Z6382 u44 44) u88 88) u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z397,(R (R (R Z4386 u38 38) u90 90) u102 102),Z397,Z397⟩,⟨Z1259,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z1259,Z1259⟩,⟨(R Z2159 u44 44),Z6700,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3153 127),(R Z7400 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4747 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1407,(R (R Z5756 u38 38) u102 102),Z1407,Z1407⟩,⟨Z2381,(R (R Z6896 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3341,(R (R (R Z7547 u44 44) u88 88) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R (R Z7790 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6152 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u56 56),(R Z7091 u88 88),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1078 22),Z5276,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2016,Z6458,Z2016,Z2016⟩,⟨Z2990,(R Z7231 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),Z4498,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1295,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1295,Z1295⟩,⟨Z2187,(R Z6751 u82 82),Z2187,Z2187⟩,⟨Z3203,Z7454,Z3203,Z3203⟩⟩,⟨⟨Z697,Z4803,Z697,Z697⟩,⟨Z1470,(R (R Z5795 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6935,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3452,Z7577,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3745,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z949,(R Z5127 u96 96),Z949,Z949⟩,⟨Z1796,(R Z6210 u82 82),Z1796,Z1796⟩,⟨(R u22 Z2762 22),Z7136,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4136 u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1094 22),(R Z5427 u90 90),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2074,Z6538,Z2074,Z2074⟩,⟨(R u63 Z3023 63),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z503,(R (R Z4556 u38 38) u102 102),Z503,Z503⟩,⟨Z1314,Z5634,Z1314,Z1314⟩,⟨Z2303,(R Z6799 u88 88),Z2303,Z2303⟩,⟨(R u63 Z3234 63),(R Z7500 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,Z4866,Z717,Z717⟩,⟨(R u22 Z1502 22),Z5848,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2509 49),(R (R Z6956 u88 88) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3506,Z7645,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z976,(R (R Z5158 u38 38) u102 102),Z976,Z976⟩,⟨Z1830,Z6310,Z1830,Z1830⟩,⟨(R u120 Z2888 120),(R Z7191 u82 82),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z353,(R Z4210 u96 96),Z353,Z353⟩,⟨(R Z1176 u88 88),(R (R Z5477 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2130,Z6628,Z2130,Z2130⟩,⟨(R Z3094 u44 44),Z7296,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4692,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1389,(R Z5715 u96 96),Z1389,Z1389⟩,⟨Z2348,Z6841,Z2348,Z2348⟩,⟨(R u63 Z3265 63),(R (R Z7519 u88 88) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4926 u76 76) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u22 Z1518 22),(R Z6018 u116 116),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2537 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3566,(R Z7694 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R (R Z7759 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R (R Z5005 u76 76) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1628,Z6110,Z1628,Z1628⟩,⟨(R u49 Z2609 49),(R Z7051 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3881,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1023,Z5248,Z1023,Z1023⟩,⟨(R Z1922 u102 102),(R Z6394 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2958 113),(R Z7215 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4404 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1274,(R (R Z5541 u90 90) u96 96),Z1274,Z1274⟩,⟨Z2169,Z6716,Z2169,Z2169⟩,⟨(R u127 Z3164 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4758,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1412,Z5763,Z1412,Z1412⟩,⟨Z2390,(R Z6904 u82 82),Z2390,Z2390⟩,⟨Z3392,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3701,(R (R Z7826 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u22 Z882 22),(R (R Z5064 u38 38) u102 102),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z1735 u38 38),(R Z6174 u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2707 49),Z7096,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4068 u76 76) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1082 22),(R (R Z5281 u38 38) u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2030,(R (R Z6474 u44 44) u108 108),Z2030,Z2030⟩,⟨Z3002,(R Z7241 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1299,(R Z5571 u90 90),Z1299,Z1299⟩,⟨(R Z2214 u44 44),(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3212,(R Z7471 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z705,(R (R (R Z4817 u38 38) u90 90) u102 102),Z705,Z705⟩,⟨Z1481,(R (R Z5800 u38 38) u102 102),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6943 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3460,(R (R Z7592 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z961,Z5136,Z961,Z961⟩,⟨Z1812,(R Z6218 u82 82),Z1812,Z1812⟩,⟨Z2806,Z7157,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4155 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1102 22),Z5447,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2083,(R (R Z6550 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4602 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1356,(R Z5659 u96 96),Z1356,Z1356⟩,⟨Z2318,(R Z6805 u88 88),Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R Z7505 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z721,(R (R Z4870 u38 38) u102 102),Z721,Z721⟩,⟨Z1506,(R (R Z5934 u44 44) u108 108),Z1506,Z1506⟩,⟨(R u113 Z2525 113),Z6972,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3531,(R (R Z7655 u44 44) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,Z3842,Z158,Z158⟩,⟨Z980,(R (R Z5163 u38 38) u102 102),Z980,Z980⟩,⟨Z1845,(R (R Z6330 u44 44) u108 108),Z1845,Z1845⟩,⟨(R (R u120 (R (R Z2910 u88 88) u116 116) 120) u128 128),(R (R Z7199 u82 82) u116 116),(R (R u120 (R (R Z2910 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2910 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z369,(R (R Z4219 u38 38) u102 102),Z369,Z369⟩,⟨(R u22 Z1183 22),Z5504,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2135,(R (R Z6656 u44 44) u108 108),Z2135,Z2135⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7313 u88 88),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z588 u44 44),Z4714,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1394,Z1394⟩,⟨Z2354,(R (R Z6851 u44 44) u108 108),Z2354,Z2354⟩,⟨(R u63 Z3271 63),(R Z7524 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4955 u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z6034 u82 82),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2542 49),(R (R Z7022 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3589,(R (R Z7707 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7767 u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),(R Z5017 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1659,Z6122,Z1659,Z1659⟩,⟨(R u113 Z2634 113),(R (R Z7077 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3976 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,(R Z5262 u96 96),Z1063,Z1063⟩,⟨Z2001,Z6410,Z2001,Z2001⟩,⟨Z2972,(R Z7220 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z414 1),(R Z4419 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1286 u90 90),(R Z5546 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2179,Z6729,Z2179,Z2179⟩,⟨Z3177,Z7412,Z3177,Z3177⟩⟩,⟨⟨Z689,Z4771,Z689,Z689⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5784,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2397,(R Z6910 u82 82),Z2397,Z2397⟩,⟨Z3417,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R (R Z7836 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z925,(R Z5103 u90 90),Z925,Z925⟩,⟨(R Z1760 u102 102),(R Z6186 u82 82),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2732 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u22 Z250 22),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u22 Z1086 22),Z5297,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2048,Z6494,Z2048,Z2048⟩,⟨Z3012,(R Z7247 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z471,(R Z4534 u96 96),Z471,Z471⟩,⟨Z1303,(R Z5604 u96 96),Z1303,Z1303⟩,⟨Z2235,Z6767,Z2235,Z2235⟩,⟨Z3222,(R (R Z7482 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨Z709,(R (R (R Z4850 u38 38) u96 96) u102 102),Z709,Z709⟩,⟨Z1491,(R (R Z5806 u38 38) u102 102),Z1491,Z1491⟩,⟨(R Z2477 u44 44),(R Z6947 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3488,Z7617,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z967,(R Z5141 u96 96),Z967,Z967⟩,⟨Z1817,(R Z6232 u82 82),Z1817,Z1817⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R Z7166 u44 44) u108 108),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4174,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1150,(R Z5460 u96 96),Z1150,Z1150⟩,⟨Z2110,Z6566,Z2110,Z2110⟩,⟨(R u127 Z3056 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4618 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1370,Z5671,Z1370,Z1370⟩,⟨Z2328,(R (R Z6824 u44 44) u108 108),Z2328,Z2328⟩,⟨(R u127 Z3256 127),(R Z7511 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4887,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1510,Z5970,Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z6981,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3539,(R Z7670 u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z163,Z3854,Z163,Z163⟩,⟨Z984,Z5212,Z984,Z984⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6350 u88 88),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2921 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z377,(R (R Z4334 u38 38) u102 102),Z377,Z377⟩,⟨Z1188,(R Z5519 u90 90),Z1188,Z1188⟩,⟨Z2143,(R (R Z6674 u44 44) u108 108),Z2143,Z2143⟩,⟨Z3124,Z7332,Z3124,Z3124⟩⟩,⟨⟨Z618,Z4730,Z618,Z618⟩,⟨Z1399,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1399,Z1399⟩,⟨Z2361,(R Z6866 u116 116),Z2361,Z2361⟩,⟨Z3320,(R Z7530 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4969 u76 76) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6050,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3596,(R (R (R Z7724 u44 44) u108 108) u116 116),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R (R Z7736 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R (R Z4980 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6082 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R Z7041 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z177,Z3864,Z177,Z177⟩,⟨Z989,(R (R Z5224 u90 90) u96 96),Z989,Z989⟩,⟨Z1871,(R Z6362 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R (R Z7208 u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z390,(R (R Z4378 u90 90) u96 96),Z390,Z390⟩,⟨Z1199,(R Z5528 u90 90),Z1199,Z1199⟩,⟨Z2154,(R (R Z6684 u44 44) u108 108),Z2154,Z2154⟩,⟨(R u63 Z3140 63),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4740 u76 76) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1404,(R (R Z5753 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2377,(R Z6884 u82 82),Z2377,Z2377⟩,⟨Z3327,(R Z7538 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R (R Z7782 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6146,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2669 u56 56),(R Z7085 u88 88),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4006 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),Z5269,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2007,Z6442,Z2007,Z2007⟩,⟨Z2983,(R Z7227 u82 82),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z437 65),Z4468,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1292,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1292,Z1292⟩,⟨(R Z2184 u108 108),(R Z6748 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3199,Z7443,Z3199,Z3199⟩⟩,⟨⟨Z694,Z4782,Z694,Z694⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5791 u38 38) u102 102),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6916 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3434,(R (R Z7565 u88 88) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,(R Z5111 u90 90),Z940,Z940⟩,⟨Z1770,(R Z6196 u82 82),Z1770,Z1770⟩,⟨(R u113 Z2744 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4118 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1091 22),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u120 Z2064 120),(R (R Z6516 u44 44) u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3017 u90 90),(R Z7255 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z483,(R (R Z4553 u38 38) u102 102),Z483,Z483⟩,⟨Z1308,(R (R Z5621 u38 38) u102 102),Z1308,Z1308⟩,⟨Z2241,(R Z6794 u88 88),Z2241,Z2241⟩,⟨(R Z3227 u128 128),(R Z7494 u88 88),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z714,Z4860,Z714,Z714⟩,⟨Z1499,(R (R Z5813 u38 38) u102 102),Z1499,Z1499⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6952 u88 88),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3498,Z7636,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z973,Z5155,Z973,Z973⟩,⟨Z1824,(R (R Z6276 u44 44) u108 108),Z1824,Z1824⟩,⟨(R u127 Z2849 127),(R (R Z7185 u82 82) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4194,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1168,(R (R Z5474 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2119,(R (R Z6612 u44 44) u108 108),Z2119,Z2119⟩,⟨Z3068,(R Z7289 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),Z4660,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1381,(R (R (R Z5708 u38 38) u96 96) u102 102),Z1381,Z1381⟩,⟨Z2344,(R (R Z6834 u44 44) u108 108),Z2344,Z2344⟩,⟨(R u127 Z3261 127),(R Z7516 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4922 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u22 Z1515 22),Z6008,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2534 113),(R (R Z7004 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3559,(R (R Z7680 u44 44) u108 108),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7751 u116 116),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6098,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z7046 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R Z188 u76 76),Z3874,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5236 u96 96),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z1918 u102 102),(R (R (R Z6383 u44 44) u88 88) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2953 113),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4388 u38 38) u90 90) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1260,(R (R Z5535 u90 90) u96 96),Z1260,Z1260⟩,⟨(R Z2162 u44 44),Z6710,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3154 127),(R Z7401 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4749 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1408,(R (R Z5757 u38 38) u102 102),Z1408,Z1408⟩,⟨Z2384,Z6900,Z2384,Z2384⟩,⟨Z3352,(R Z7548 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R Z7795 u116 116),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5038 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R Z2673 u56 56),(R Z7093 u88 88),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4034,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1079 22),(R (R Z5277 u38 38) u102 102),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2027,Z6464,Z2027,Z2027⟩,⟨Z2992,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4510,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1296,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1296,Z1296⟩,⟨(R Z2188 u108 108),(R Z6752 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3208,(R (R Z7456 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z702,(R (R Z4804 u38 38) u102 102),Z702,Z702⟩,⟨Z1471,(R (R Z5796 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6937,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3455,(R (R Z7583 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z950,Z5128,Z950,Z950⟩,⟨Z1799,(R Z6212 u82 82),Z1799,Z1799⟩,⟨(R u120 Z2781 120),(R (R Z7140 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4146 u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1095 22),(R Z5430 u90 90),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u120 Z2075 120),Z6540,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 Z3024 63),(R Z7263 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4590 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1341,(R Z5653 u96 96),Z1341,Z1341⟩,⟨Z2304,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2304,Z2304⟩,⟨(R u63 Z3237 63),(R Z7501 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z718,Z4867,Z718,Z718⟩,⟨Z1503,Z5853,Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R Z6957 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3527,(R (R Z7647 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z977,(R (R Z5159 u38 38) u102 102),Z977,Z977⟩,⟨Z1831,Z6320,Z1831,Z1831⟩,⟨(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z7193 u82 82),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩⟩,⟨⟨Z360,(R Z4212 u96 96),Z360,Z360⟩,⟨(R Z1177 u88 88),(R (R Z5479 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2131,(R (R Z6634 u44 44) u108 108),Z2131,Z2131⟩,⟨(R Z3096 u44 44),(R Z7308 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4694,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1390,(R Z5716 u96 96),Z1390,Z1390⟩,⟨Z2349,(R (R Z6843 u44 44) u108 108),Z2349,Z2349⟩,⟨(R u63 Z3267 63),(R Z7520 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4927 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1519,Z6022,Z1519,Z1519⟩,⟨(R u113 Z2538 113),Z7018,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,Z7696,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R (R (R Z7760 u44 44) u108 108) u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R (R Z5008 u76 76) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1629,(R Z6114 u88 88),Z1629,Z1629⟩,⟨(R u49 Z2610 49),(R Z7052 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3885,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u22 Z1025 22),(R Z5258 u96 96),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1923,(R Z6398 u88 88),Z1923,Z1923⟩,⟨Z2961,(R Z7216 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z405 u88 88),(R Z4406 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1282 u90 90),(R (R (R Z5542 u38 38) u90 90) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2170,(R Z6717 u88 88),Z2170,Z2170⟩,⟨(R u127 Z3165 127),(R (R Z7408 u88 88) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4759 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1413,Z5772,Z1413,Z1413⟩,⟨Z2393,(R Z6906 u82 82),Z2393,Z2393⟩,⟨Z3393,(R Z7553 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,(R Z7831 u116 116),(R u1 Z39 1)⟩,⟨Z888,Z5072,Z888,Z888⟩,⟨Z1736,(R (R Z6178 u82 82) u88 88),Z1736,Z1736⟩,⟨(R u49 Z2719 49),Z7097,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4072 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1083 22),(R (R Z5283 u38 38) u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2035,(R (R Z6475 u44 44) u108 108),Z2035,Z2035⟩,⟨Z3003,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z455,(R (R (R Z4520 u38 38) u96 96) u102 102),Z455,Z455⟩,⟨Z1300,Z5591,Z1300,Z1300⟩,⟨Z2229,(R (R Z6761 u82 82) u116 116),Z2229,Z2229⟩,⟨Z3213,Z7472,Z3213,Z3213⟩⟩,⟨⟨Z706,(R Z4819 u90 90),Z706,Z706⟩,⟨Z1482,(R (R Z5801 u38 38) u102 102),Z1482,Z1482⟩,⟨Z2454,Z6944,Z2454,Z2454⟩,⟨Z3463,Z7596,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z964,Z5137,Z964,Z964⟩,⟨Z1813,(R Z6220 u82 82),Z1813,Z1813⟩,⟨(R u63 Z2820 63),(R (R Z7158 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4156 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1129,(R Z5454 u96 96),Z1129,Z1129⟩,⟨Z2104,(R (R Z6552 u44 44) u108 108),Z2104,Z2104⟩,⟨(R u127 Z3049 127),(R (R Z7275 u82 82) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4604 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1364,(R Z5661 u96 96),Z1364,Z1364⟩,⟨Z2319,Z6817,Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z722,(R (R Z4871 u38 38) u102 102),Z722,Z722⟩,⟨Z1507,(R (R Z5935 u44 44) u108 108),Z1507,Z1507⟩,⟨(R u113 Z2526 113),Z6973,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3533,Z7659,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨Z981,(R (R Z5164 u38 38) u102 102),Z981,Z981⟩,⟨Z1848,(R (R Z6332 u44 44) u108 108),Z1848,Z1848⟩,⟨(R (R u120 (R (R Z2911 u88 88) u116 116) 120) u128 128),(R Z7200 u82 82),(R (R u120 (R (R Z2911 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2911 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z372,Z4222,Z372,Z372⟩,⟨(R u22 Z1184 22),(R (R Z5510 u90 90) u96 96),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2136,Z6660,Z2136,Z2136⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R (R Z7315 u44 44) u88 88) u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z589 u44 44),Z4716,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1395,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1395,Z1395⟩,⟨Z2355,(R Z6853 u116 116),Z2355,Z2355⟩,⟨(R u63 Z3274 63),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z6036 u82 82),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2543 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3591,Z7717,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,Z7768,(R u65 Z26 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5019 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6126,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z7080,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3978,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1064,(R Z5264 u96 96),Z1064,Z1064⟩,⟨Z2002,Z6420,Z2002,Z2002⟩,⟨Z2977,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z415 1),(R Z4420 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,(R Z5547 u90 90),Z1287,Z1287⟩,⟨Z2180,(R Z6731 u82 82),Z2180,Z2180⟩,⟨Z3194,Z7423,Z3194,Z3194⟩⟩,⟨⟨Z690,(R Z4773 u96 96),Z690,Z690⟩,⟨(R (R Z1442 u90 90) u96 96),Z5785,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2398 u102 102),(R (R (R Z6912 u44 44) u82 82) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3418,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R (R (R Z7843 u44 44) u108 108) u116 116),(R u1 Z43 1)⟩,⟨Z926,(R (R Z5104 u90 90) u96 96),Z926,Z926⟩,⟨(R Z1761 u102 102),(R Z6188 u82 82),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2733 113),(R Z7104 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u22 Z259 22),(R Z4098 u76 76),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u22 Z1087 22),Z5312,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R (R Z2051 u38 38) u56 56),Z6498,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R Z3013 u90 90),(R Z7250 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z472,(R Z4538 u96 96),Z472,Z472⟩,⟨Z1304,(R Z5606 u96 96),Z1304,Z1304⟩,⟨(R Z2236 u108 108),(R Z6776 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3223,(R Z7486 u116 116),Z3223,Z3223⟩⟩,⟨⟨Z710,(R Z4855 u96 96),Z710,Z710⟩,⟨Z1494,(R (R Z5807 u38 38) u102 102),Z1494,Z1494⟩,⟨Z2478,(R Z6948 u88 88),Z2478,Z2478⟩,⟨Z3489,(R (R (R Z7624 u44 44) u108 108) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z969,(R Z5144 u96 96),Z969,Z969⟩,⟨Z1818,(R Z6240 u88 88),Z1818,Z1818⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z7171 u116 116),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4176,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1153,(R (R Z5464 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2112,Z6572,Z2112,Z2112⟩,⟨(R u127 Z3057 127),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4619 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1371,(R (R Z5674 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2338,(R Z6826 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R Z7512 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4899,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u22 Z1511 22),(R Z5974 u88 88),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2530 113),(R (R Z6987 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3542,Z7672,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z164,Z3858,Z164,Z164⟩,⟨Z985,(R (R Z5213 u38 38) u102 102),Z985,Z985⟩,⟨(R Z1867 u116 116),(R Z6352 u88 88),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u49 Z2927 49),(R (R Z7204 u82 82) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z378,(R (R Z4336 u38 38) u102 102),Z378,Z378⟩,⟨Z1190,(R Z5520 u90 90),Z1190,Z1190⟩,⟨Z2144,(R (R Z6676 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u63 Z3125 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4732,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1400,(R Z5734 u96 96),Z1400,Z1400⟩,⟨Z2364,Z6868,Z2364,Z2364⟩,⟨Z3321,(R Z7532 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6058,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R Z7034 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,(R (R Z7725 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3618,(R Z7738 u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z761 15),(R Z4981 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6084 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R Z7042 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z179,Z3866,Z179,Z179⟩,⟨Z990,(R Z5225 u90 90),Z990,Z990⟩,⟨(R Z1893 u38 38),(R Z6366 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z392,(R (R Z4380 u90 90) u96 96),Z392,Z392⟩,⟨Z1235,(R Z5531 u90 90),Z1235,Z1235⟩,⟨Z2155,(R (R Z6686 u44 44) u108 108),Z2155,Z2155⟩,⟨(R u127 Z3151 127),(R (R Z7391 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4741 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1405,(R (R Z5754 u38 38) u102 102),Z1405,Z1405⟩,⟨Z2378,(R Z6887 u88 88),Z2378,Z2378⟩,⟨Z3328,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R (R Z7787 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u56 56),(R Z7088 u88 88),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4014 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1075,Z5273,Z1075,Z1075⟩,⟨Z2009,Z6446,Z2009,Z2009⟩,⟨Z2984,(R Z7228 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),(R Z4470 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1293,Z1293⟩,⟨(R Z2185 u108 108),(R Z6749 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3200,Z7446,Z3200,Z3200⟩⟩,⟨⟨Z695,Z4783,Z695,Z695⟩,⟨Z1447,(R (R Z5792 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6927 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3437,Z7567,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R Z5114 u90 90),Z941,Z941⟩,⟨Z1772,(R Z6202 u82 82),Z1772,Z1772⟩,⟨(R u113 Z2745 113),Z7127,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4120 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1092 22),(R Z5423 u90 90),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u120 Z2066 120),(R Z6522 u116 116),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3018,(R Z7256 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z484,(R (R Z4554 u38 38) u102 102),Z484,Z484⟩,⟨Z1310,(R (R Z5623 u38 38) u102 102),Z1310,Z1310⟩,⟨Z2295,(R Z6795 u88 88),Z2295,Z2295⟩,⟨(R Z3229 u128 128),(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨Z715,Z4861,Z715,Z715⟩,⟨Z1500,(R (R Z5816 u38 38) u102 102),Z1500,Z1500⟩,⟨(R Z2504 u128 128),(R (R (R Z6954 u44 44) u88 88) u108 108),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3500,(R (R Z7638 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z974,Z5156,Z974,Z974⟩,⟨Z1825,(R Z6294 u88 88),Z1825,Z1825⟩,⟨(R u127 Z2850 127),(R (R Z7188 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4198 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1171,(R (R Z5475 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2121,Z6622,Z2121,Z2121⟩,⟨Z3071,(R (R Z7290 u82 82) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),Z4672,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1382,(R Z5710 u96 96),Z1382,Z1382⟩,⟨Z2345,(R Z6836 u116 116),Z2345,Z2345⟩,⟨(R u127 Z3262 127),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4923 u76 76) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1516,(R (R Z6010 u44 44) u108 108),Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z7007,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3561,(R (R Z7681 u44 44) u108 108),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7753,(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R (R Z5002 u76 76) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1617,(R Z6102 u82 82),Z1617,Z1617⟩,⟨(R u49 Z2597 49),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3875,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5238 u38 38) u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z1919 u102 102),(R (R (R Z6384 u44 44) u88 88) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2955 113),(R (R Z7213 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4396 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1261,(R (R Z5538 u90 90) u96 96),Z1261,Z1261⟩,⟨Z2167,Z6713,Z2167,Z2167⟩,⟨(R u127 Z3162 127),(R Z7402 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4754 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1410,(R (R Z5759 u38 38) u102 102),Z1410,Z1410⟩,⟨Z2386,(R Z6902 u82 82),Z2386,Z2386⟩,⟨Z3357,(R (R Z7549 u88 88) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R (R Z7811 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u22 Z875 22),(R Z5062 u96 96),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R Z1733 u38 38),Z6166,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2700,(R Z7094 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z233 65),Z4046,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1080 22),(R (R Z5279 u38 38) u102 102),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2028,Z6472,Z2028,Z2028⟩,⟨Z2994,(R (R Z7235 u82 82) u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z449 65),(R Z4514 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1297,(R Z5562 u90 90),Z1297,Z1297⟩,⟨(R Z2211 u44 44),(R Z6754 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3210,Z7459,Z3210,Z3210⟩⟩,⟨⟨Z703,(R (R Z4815 u90 90) u96 96),Z703,Z703⟩,⟨Z1478,(R (R Z5797 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6939,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3456,Z7584,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨Z952,(R (R Z5129 u38 38) u102 102),Z952,Z952⟩,⟨Z1800,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1800,Z1800⟩,⟨(R u120 Z2790 120),Z7144,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4153 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1096 22),Z5436,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u120 Z2076 120),Z6546,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 Z3025 63),(R Z7264 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4594 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1343,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1343,Z1343⟩,⟨Z2314,(R Z6802 u88 88),Z2314,Z2314⟩,⟨(R u63 Z3238 63),(R Z7502 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,(R (R Z4868 u38 38) u102 102),Z719,Z719⟩,⟨Z1504,(R Z5886 u82 82),Z1504,Z1504⟩,⟨(R u49 Z2522 49),(R Z6958 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3528,(R Z7649 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z978,(R (R Z5160 u38 38) u102 102),Z978,Z978⟩,⟨Z1834,Z6322,Z1834,Z1834⟩,⟨(R (R u120 (R (R Z2907 u88 88) u116 116) 120) u128 128),(R Z7195 u82 82),(R (R u120 (R (R Z2907 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z365,(R (R Z4217 u38 38) u102 102),Z365,Z365⟩,⟨(R Z1179 u88 88),(R (R Z5480 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2133,(R (R Z6636 u44 44) u108 108),Z2133,Z2133⟩,⟨Z3101,(R Z7309 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z562 u76 76),Z4704,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1392,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1392,Z1392⟩,⟨Z2351,(R Z6845 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R Z7521 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u22 Z1520 22),Z6028,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2540 113),Z7020,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3575,(R (R Z7700 u44 44) u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R (R Z7761 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R (R Z5010 u76 76) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1630,Z6118,Z1630,Z1630⟩,⟨(R u113 Z2632 113),Z7057,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨(R u22 Z1031 22),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1977,Z6406,Z1977,Z1977⟩,⟨Z2965,(R Z7217 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z406,(R Z4408 u90 90),Z406,Z406⟩,⟨(R Z1283 u90 90),(R Z5544 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2171,(R (R Z6726 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u127 Z3166 127),(R Z7409 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,Z4769,Z671,Z671⟩,⟨Z1414,Z5773,Z1414,Z1414⟩,⟨(R Z2395 u102 102),(R Z6907 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3395,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3704,(R (R Z7833 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z917,(R Z5088 u90 90),Z917,Z917⟩,⟨(R Z1737 u38 38),(R (R Z6180 u82 82) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2727 113),Z7098,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,(R (R Z4080 u76 76) u96 96),Z244,Z244⟩,⟨(R u22 Z1084 22),(R (R Z5284 u38 38) u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2037,(R (R Z6476 u44 44) u108 108),Z2037,Z2037⟩,⟨Z3005,(R Z7244 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z459,(R Z4522 u96 96),Z459,Z459⟩,⟨Z1301,(R Z5598 u96 96),Z1301,Z1301⟩,⟨Z2230,(R Z6762 u82 82),Z2230,Z2230⟩,⟨Z3220,(R (R (R Z7480 u44 44) u108 108) u116 116),Z3220,Z3220⟩⟩,⟨⟨Z707,(R Z4822 u90 90),Z707,Z707⟩,⟨Z1483,(R (R Z5802 u38 38) u102 102),Z1483,Z1483⟩,⟨(R Z2475 u44 44),Z6945,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3465,(R (R Z7600 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z965,(R Z5138 u96 96),Z965,Z965⟩,⟨Z1814,(R (R Z6222 u82 82) u116 116),Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R (R Z7163 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4158,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1130,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1130,Z1130⟩,⟨Z2107,(R Z6558 u116 116),Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R Z7276 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4606 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1366,(R Z5662 u96 96),Z1366,Z1366⟩,⟨Z2326,Z6819,Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z723,(R (R Z4872 u38 38) u102 102),Z723,Z723⟩,⟨(R u22 Z1508 22),Z5954,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2527 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3536,(R (R Z7662 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z160,Z3848,Z160,Z160⟩,⟨Z982,(R Z5208 u90 90),Z982,Z982⟩,⟨Z1851,Z6334,Z1851,Z1851⟩,⟨Z2912,(R Z7201 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z374,Z4238,Z374,Z374⟩,⟨(R u22 Z1185 22),(R Z5511 u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2141,Z6670,Z2141,Z2141⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R Z7317 u88 88) u116 116),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z590 u44 44),Z4718,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1397,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1397,Z1397⟩,⟨Z2358,(R (R Z6864 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3317,(R Z7527 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4966 u76 76) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6042,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3593,(R (R Z7718 u44 44) u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R (R Z7777 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z811,(R (R (R Z5021 u38 38) u76 76) u102 102),Z811,Z811⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6130,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7082 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3982,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1070 u86 86),(R Z5266 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2003,Z6428,Z2003,Z2003⟩,⟨Z2978,(R Z7223 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z424 1),(R Z4426 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1289,(R Z5550 u90 90),Z1289,Z1289⟩,⟨Z2181,(R Z6734 u88 88),Z2181,Z2181⟩,⟨Z3195,(R (R Z7429 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z691,Z4774,Z691,Z691⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5788,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2399 u102 102),(R Z6913 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3420,(R (R Z7561 u88 88) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R (R Z7845 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z934,(R Z5105 u90 90),Z934,Z934⟩,⟨Z1762,(R Z6190 u82 82),Z1762,Z1762⟩,⟨(R u113 Z2738 113),Z7106,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4100 u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1088 22),(R Z5419 u90 90),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6504,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z3014 u90 90),(R (R (R Z7252 u44 44) u82 82) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z473,(R Z4546 u96 96),Z473,Z473⟩,⟨Z1305,(R (R Z5608 u38 38) u102 102),Z1305,Z1305⟩,⟨(R Z2237 u108 108),(R Z6779 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3224 u128 128),(R Z7489 u88 88),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z711,(R Z4857 u96 96),Z711,Z711⟩,⟨Z1495,(R (R Z5809 u38 38) u102 102),Z1495,Z1495⟩,⟨(R Z2479 u44 44),(R Z6949 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3493,(R (R Z7626 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,(R Z5146 u96 96),Z970,Z970⟩,⟨Z1819,Z6264,Z1819,Z1819⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R Z7174 u82 82) u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4184,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1154,Z5465,Z1154,Z1154⟩,⟨Z2113,(R (R Z6582 u44 44) u108 108),Z2113,Z2113⟩,⟨(R u127 Z3061 127),(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4620 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1375,(R (R Z5676 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2339,Z6828,Z2339,Z2339⟩,⟨(R u127 Z3258 127),(R Z7513 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4910 u76 76) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1512,(R Z5976 u88 88),Z1512,Z1512⟩,⟨(R u113 Z2531 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3543,(R (R Z7673 u44 44) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z165,Z3860,Z165,Z165⟩,⟨Z986,Z5214,Z986,Z986⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6354 u88 88),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u49 Z2930 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z380,Z4352,Z380,Z380⟩,⟨(R u22 Z1193 22),(R (R Z5521 u90 90) u96 96),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2145,(R (R (R Z6678 u44 44) u108 108) u116 116),Z2145,Z2145⟩,⟨(R u63 Z3126 63),(R Z7340 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4733 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1401,(R Z5736 u96 96),Z1401,Z1401⟩,⟨Z2367,(R (R Z6874 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3324,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4975 u76 76) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1553,Z6062,Z1553,Z1553⟩,⟨(R u49 Z2548 49),(R Z7038 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3614,(R (R Z7726 u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R (R Z7743 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6090 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z7043 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z183,Z3868,Z183,Z183⟩,⟨Z1004,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1004,Z1004⟩,⟨(R Z1894 u38 38),(R Z6372 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z394,(R Z4384 u90 90),Z394,Z394⟩,⟨Z1236,(R (R Z5532 u90 90) u96 96),Z1236,Z1236⟩,⟨Z2156,(R (R Z6688 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R Z7399 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1406,(R (R Z5755 u38 38) u102 102),Z1406,Z1406⟩,⟨Z2380,Z6894,Z2380,Z2380⟩,⟨Z3333,(R Z7545 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R (R (R Z7788 u44 44) u108 108) u116 116),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6150 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2671,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z226 65),Z4018,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1077 22),Z5275,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2010,Z6448,Z2010,Z2010⟩,⟨Z2989,(R Z7229 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4478 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1294,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1294,Z1294⟩,⟨(R Z2186 u108 108),(R (R Z6750 u82 82) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3201,(R (R Z7448 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z696,(R Z4802 u96 96),Z696,Z696⟩,⟨Z1452,(R (R Z5794 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6932 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3445,(R (R Z7573 u44 44) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z948,(R (R Z5118 u38 38) u102 102),Z948,Z948⟩,⟨Z1788,(R Z6204 u82 82),Z1788,Z1788⟩,⟨Z2753,(R (R Z7132 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4122,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1093 22),(R Z5424 u90 90),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u120 Z2073 120),Z6534,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u63 Z3019 63),(R Z7258 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z492,(R (R Z4555 u38 38) u102 102),Z492,Z492⟩,⟨Z1311,(R (R Z5624 u38 38) u102 102),Z1311,Z1311⟩,⟨Z2300,(R Z6796 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z7499 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,Z4864,Z716,Z716⟩,⟨Z1501,Z5821,Z1501,Z1501⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6955 u88 88),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3505,Z7642,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z975,(R (R Z5157 u38 38) u102 102),Z975,Z975⟩,⟨Z1828,Z6298,Z1828,Z1828⟩,⟨(R u127 Z2852 127),(R Z7189 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,Z4206,Z349,Z349⟩,⟨Z1174,(R (R Z5476 u38 38) u102 102),Z1174,Z1174⟩,⟨Z2122,Z6626,Z2122,Z2122⟩,⟨Z3086,(R (R Z7291 u82 82) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),Z4678,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1387,(R Z5713 u96 96),Z1387,Z1387⟩,⟨Z2347,Z6839,Z2347,Z2347⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z7518 u88 88),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4924 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u22 Z1517 22),(R (R Z6012 u44 44) u108 108),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2536 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3564,(R (R Z7692 u44 44) u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R (R Z7754 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1627,(R Z6104 u82 82),Z1627,Z1627⟩,⟨(R u49 Z2598 49),(R (R Z7050 u82 82) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3880,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5245,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z1920 u102 102),(R (R Z6390 u88 88) u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2956 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4400 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1273,(R (R Z5540 u90 90) u96 96),Z1273,Z1273⟩,⟨Z2168,(R Z6714 u82 82),Z2168,Z2168⟩,⟨(R u127 Z3163 127),(R Z7404 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4757 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1411,(R (R Z5760 u38 38) u102 102),Z1411,Z1411⟩,⟨Z2387,(R (R Z6903 u82 82) u88 88),Z2387,Z2387⟩,⟨Z3359,(R Z7551 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,(R (R (R Z7824 u44 44) u108 108) u116 116),(R u1 Z37 1)⟩,⟨(R u22 Z881 22),Z5063,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R Z1734 u38 38),Z6168,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2706 49),Z7095,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4052 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1081 22),(R (R Z5280 u38 38) u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2029,(R (R Z6473 u44 44) u108 108),Z2029,Z2029⟩,⟨Z2997,(R Z7237 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1298,(R Z5568 u90 90),Z1298,Z1298⟩,⟨(R Z2212 u44 44),(R Z6757 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3211,(R (R Z7469 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z704,(R Z4816 u90 90),Z704,Z704⟩,⟨Z1480,(R (R Z5798 u38 38) u102 102),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6941 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3458,Z7587,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,Z5134,Z960,Z960⟩,⟨Z1808,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1808,Z1808⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7147 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4154 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1100 22),(R (R Z5445 u38 38) u102 102),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z2078 u102 102),Z6548,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u63 Z3037 63),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4596 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1355,(R Z5656 u96 96),Z1355,Z1355⟩,⟨Z2315,(R (R Z6803 u88 88) u116 116),Z2315,Z2315⟩,⟨(R u63 Z3241 63),(R Z7503 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z720,(R (R Z4869 u38 38) u102 102),Z720,Z720⟩,⟨(R u22 Z1505 22),(R Z5898 u88 88),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2524 49),(R (R Z6966 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3530,Z7651,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z146,Z3830,Z146,Z146⟩,⟨Z979,(R (R Z5161 u38 38) u102 102),Z979,Z979⟩,⟨Z1837,Z6326,Z1837,Z1837⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R (R Z7197 u44 44) u82 82) u108 108),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨Z366,(R (R Z4218 u38 38) u102 102),Z366,Z366⟩,⟨(R Z1180 u88 88),Z5489,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2134,(R (R Z6654 u44 44) u108 108),Z2134,Z2134⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7311 u88 88),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z579,Z4706,Z579,Z579⟩,⟨Z1393,(R (R (R Z5718 u38 38) u96 96) u102 102),Z1393,Z1393⟩,⟨Z2352,Z6849,Z2352,Z2352⟩,⟨(R u63 Z3270 63),(R Z7522 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4935 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1536,Z6030,Z1536,Z1536⟩,⟨Z2541,Z7021,Z2541,Z2541⟩,⟨Z3579,(R Z7702 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R (R Z7762 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R (R (R Z5012 u38 38) u76 76) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1631,Z6120,Z1631,Z1631⟩,⟨(R u113 Z2633 113),(R Z7068 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3959,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1032 22),(R Z5260 u96 96),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1978,Z6408,Z1978,Z1978⟩,⟨Z2966,(R Z7218 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z411 1),(R Z4418 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1285 u90 90),(R Z5545 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2172,Z6727,Z2172,Z2172⟩,⟨Z3175,(R Z7410 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z688,(R Z4770 u90 90),Z688,Z688⟩,⟨Z1429,Z5779,Z1429,Z1429⟩,⟨(R Z2396 u102 102),(R Z6908 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3397,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3706,(R (R (R Z7834 u44 44) u108 108) u116 116),(R u1 Z41 1)⟩,⟨Z922,(R (R Z5093 u38 38) u102 102),Z922,Z922⟩,⟨(R Z1759 u102 102),(R Z6184 u82 82),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2731 113),Z7100,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,(R (R (R Z4086 u38 38) u76 76) u102 102),Z247,Z247⟩,⟨(R u22 Z1085 22),Z5296,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2039,(R Z6482 u116 116),Z2039,Z2039⟩,⟨Z3008,(R Z7246 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z463,(R Z4530 u96 96),Z463,Z463⟩,⟨Z1302,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1302,Z1302⟩,⟨Z2231,(R Z6763 u82 82),Z2231,Z2231⟩,⟨Z3221,(R (R Z7481 u44 44) u108 108),Z3221,Z3221⟩⟩,⟨⟨Z708,(R Z4849 u96 96),Z708,Z708⟩,⟨Z1490,(R (R Z5803 u38 38) u102 102),Z1490,Z1490⟩,⟨(R Z2476 u44 44),(R Z6946 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3467,Z7604,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z966,(R (R (R Z5139 u38 38) u96 96) u102 102),Z966,Z966⟩,⟨Z1815,(R Z6230 u82 82),Z1815,Z1815⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4164,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1141,(R Z5456 u96 96),Z1141,Z1141⟩,⟨Z2108,Z6562,Z2108,Z2108⟩,⟨(R u127 Z3051 127),(R Z7277 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R (R Z4616 u38 38) u102 102),Z512,Z512⟩,⟨Z1369,(R (R Z5663 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2327,Z6822,Z2327,Z2327⟩,⟨(R u127 Z3255 127),(R Z7510 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4874 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1509 22),(R Z5962 u82 82),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2528 113),(R Z6979 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3538,(R (R Z7668 u44 44) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z161,Z3849,Z161,Z161⟩,⟨Z983,(R Z5211 u96 96),Z983,Z983⟩,⟨Z1857,Z6346,Z1857,Z1857⟩,⟨(R u49 Z2920 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z375,Z4250,Z375,Z375⟩,⟨Z1187,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1187,Z1187⟩,⟨Z2142,Z6672,Z2142,Z2142⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z7327 u44 44) u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z591 u44 44),Z4720,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1398,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1398,Z1398⟩,⟨Z2360,Z6865,Z2360,Z2360⟩,⟨Z3318,(R (R Z7528 u88 88) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4968 u76 76) u90 90) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6046 u88 88),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2545 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3595,(R (R Z7723 u44 44) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,(R Z7779 u116 116),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6132,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2645 u116 116),(R Z7083 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u1 Z212 1),(R Z3994 u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),(R Z5267 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2004,(R (R Z6430 u44 44) u108 108),Z2004,Z2004⟩,⟨Z2980,(R (R Z7224 u82 82) u116 116),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z426 1),Z4454,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1290,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1290,Z1290⟩,⟨Z2182,Z6735,Z2182,Z2182⟩,⟨Z3196,(R (R Z7439 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z692,(R (R Z4775 u38 38) u102 102),Z692,Z692⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5789 u38 38) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2400 u102 102),(R (R Z6914 u82 82) u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3432,(R Z7563 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,(R (R (R Z5106 u38 38) u90 90) u102 102),Z935,Z935⟩,⟨(R Z1763 u102 102),(R Z6192 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z275,(R Z4108 u76 76),Z275,Z275⟩,⟨(R u22 Z1089 22),(R (R Z5420 u90 90) u96 96),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2061,Z6512,Z2061,Z2061⟩,⟨(R Z3015 u90 90),(R Z7253 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z475,(R Z4548 u96 96),Z475,Z475⟩,⟨Z1306,Z5613,Z1306,Z1306⟩,⟨(R Z2238 u108 108),Z6783,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3225 u128 128),(R Z7490 u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z712,(R Z4858 u96 96),Z712,Z712⟩,⟨Z1496,(R (R Z5810 u38 38) u102 102),Z1496,Z1496⟩,⟨Z2495,(R Z6950 u88 88),Z2495,Z2495⟩,⟨Z3495,Z7629,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,(R Z5147 u96 96),Z971,Z971⟩,⟨Z1821,Z6272,Z1821,Z1821⟩,⟨(R u127 Z2846 127),(R Z7176 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4186,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1155,Z5469,Z1155,Z1155⟩,⟨Z2115,(R (R Z6584 u44 44) u108 108),Z2115,Z2115⟩,⟨(R u127 Z3062 127),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4634,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1376,Z5688,Z1376,Z1376⟩,⟨Z2342,Z6829,Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R Z7514 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4911 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1513,Z5990,Z1513,Z1513⟩,⟨(R u113 Z2532 113),Z6997,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3553,(R (R Z7678 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z173,Z3861,Z173,Z173⟩,⟨Z987,Z5218,Z987,Z987⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6358 u88 88),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u49 Z2932 49),(R (R Z7206 u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z383,(R Z4372 u90 90),Z383,Z383⟩,⟨(R u22 Z1194 22),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2146,(R (R (R Z6680 u44 44) u108 108) u116 116),Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z7343,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4734 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1402,(R Z5737 u96 96),Z1402,Z1402⟩,⟨(R Z2373 u38 38),(R (R (R Z6875 u44 44) u108 108) u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3325,(R Z7535 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z758,(R (R Z4977 u76 76) u90 90),Z758,Z758⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6066,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3615,Z7729,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27725 ok27725)
