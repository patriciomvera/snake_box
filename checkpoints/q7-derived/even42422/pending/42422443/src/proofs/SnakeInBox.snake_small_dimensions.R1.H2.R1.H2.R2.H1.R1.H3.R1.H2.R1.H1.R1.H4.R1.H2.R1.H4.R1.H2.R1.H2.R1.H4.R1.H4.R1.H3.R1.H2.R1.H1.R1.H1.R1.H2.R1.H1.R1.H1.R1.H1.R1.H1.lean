import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 111056849027108) (lf 57349)) (node (lf 127005875298439) (lf 136355548954736) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241787973) (lf 129757338239012) (lf 6241787973) (lf 6241787973)) (node (lf 16846250155) (lf 945830694041813000) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3441023) (lf 1062952873400696880) (lf 13624254603)) (node (lf 62125695688721) (lf 131955757547606) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410819158163) (lf 860290894866645042) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 801717702841729036) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 113260167282716) (lf 7748515317645549535288) (lf 12013723795)) (node (lf 8120639543) (lf 936823495659749384) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 1044957722250641476) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 8707610881700160389140) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88521223348365) (lf 8265105207707556298792) (lf 9003074071839315427408) (lf 88521223348365)) (node (lf 138551351550108) (lf 122605479002132) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852597349) (lf 1062977068226936936) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 9003056024455457079316) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 936839987327270950) (lf 4630585349)) (node (lf 57727112241161) (lf 8265105211006091182126) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 945847187588923430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 8707691939896383438856) (lf 1957999) (lf 1957999))) (node (node (lf 85771571798148) (lf 105562780467216) (lf 1098989367538040880) (lf 85771571798148)) (node (lf 133603213598867) (lf 9150548944137946316878) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995624981) (lf 1099000916571226162) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863572) (lf 6936804511016068513804) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 954848892909928580) (lf 119857237147676) (lf 1062950674377703480) (lf 954848892909928580)) (node (lf 136902151184553) (lf 1004384090159480844) (lf 136902151184553) (lf 136902151184553)) (node (lf 51133398294557) (lf 1062958370959122502) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 7231925398996240449556) (lf 1056879) (lf 1056879))) (node (node (lf 778263) (lf 123157516910646) (lf 778263) (lf 778263)) (node (lf 869299194305118368) (lf 936853735786283028) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 8707493781512778776584) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 97859890708516) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 8707908129171172032550) (lf 4764803079)) (node (lf 101166412513416) (lf 9150666024534118629430) (lf 101166412513416) (lf 101166412513416)) (node (lf 1712209) (lf 945849386612178986) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 1098953083654471688) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175854089) (lf 9150368766067990708240) (lf 7674674294856513683506) (lf 26939175854089)) (node (lf 4094107685) (lf 9150666042126304673878) (lf 4094107685) (lf 4094107685)) (node (lf 134704470319253) (lf 1062950674377728056) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 882782498953134092) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 466953) (lf 100066832859176) (lf 1044938474623041596) (lf 466953)) (node (lf 103916399583387) (lf 882782499154460684) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 1062960569982378058) (lf 794719) (lf 794719)) (node (lf 1827007) (lf 8707691946493453205524) (lf 1827007) (lf 1827007))) (node (node (lf 8191210140627507527822) (lf 131954281152576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1468229558850871302) (lf 1099000914557960212) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1908841) (lf 747672307484622856) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 936846584397053988) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061023700435124228) (lf 3277173) (lf 1098976173398310960) (lf 9740061023700435124228)) (node (lf 26941189349415) (lf 8855446067257749012544) (lf 26941189349415) (lf 26941189349415)) (node (lf 123159329751184) (lf 111063492804656) (lf 123159329751184) (lf 123159329751184)) (node (lf 132507124990184) (lf 9002677717688710758412) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 114909770817677) (lf 136349106503696) (lf 8707800049377184710706) (lf 114909770817677)) (node (lf 93696104730989123407757334) (lf 74773166424072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 1098983325056270396) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 1062926485121892364) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 100066832859176) (lf 1062957271447470148) (lf 14698373275)) (node (lf 4094124061) (lf 1044957718492545036) (lf 4094124061) (lf 4094124061)) (node (lf 843877) (lf 1044950575089516626) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 7453376399873705295892) (lf 3285391) (lf 3285391))) (node (node (lf 15100813457) (lf 136353267253326) (lf 15100813457) (lf 15100813457)) (node (lf 129207314768011) (lf 108858027065380) (lf 129207314768011) (lf 129207314768011)) (node (lf 1080992019110461608) (lf 7231871349203642138632) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506497) (lf 936852081955274788) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1161938600137375748) (lf 3457359) (lf 1062963868517138468) (lf 1161938600137375748)) (node (lf 1035927981128999046) (lf 8855256906177794457646) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6241787917) (lf 122606686961702) (lf 6241787917) (lf 6241787917)) (node (lf 68727060930667) (lf 1098953083654111240) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624369291) (lf 7084252365015470014480) (lf 945863679390810160) (lf 13624369291)) (node (lf 62126769446929) (lf 131956025983066) (lf 62126769446929) (lf 62126769446929)) (node (lf 1089990970954121427) (lf 891817741525762098) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8389599349) (lf 891789696731316236) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161436819) (lf 136349911810076) (lf 9002893914660080746552) (lf 14161436819)) (node (lf 8120639543) (lf 74773166784520) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855819) (lf 1098986074036666436) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 828743699055116308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6936696433977169445004) (lf 100067235512366) (lf 1099008059235991644) (lf 6936696433977169445004)) (node (lf 516143) (lf 860288693830090772) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1099005860212703327) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 828753594659684388) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1098969576328527910) (lf 2483200005)) (node (lf 31338833158153) (lf 9150593962542034059310) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967751) (lf 122606687322150) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 9002857859474782650376) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 117657408552976) (lf 1062963868517138480) (lf 9731956875)) (node (lf 133053390676114) (lf 8265105231896812109908) (lf 133053390676114) (lf 133053390676114)) (node (lf 6241820741) (lf 1004410481391730744) (lf 6241820741) (lf 6241820741)) (node (lf 8121147447) (lf 828739303424589836) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 7896134290838605381660) (lf 7453367414664683094076) (lf 12282159251)) (node (lf 136351858475176) (lf 860278797688422412) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510321749) (lf 1099000917913403462) (lf 6510321749) (lf 6510321749)) (node (lf 974943) (lf 801722103706828820) (lf 974943) (lf 974943))) (node (node (lf 1319063) (lf 1523770) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 945837291984273428) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 6272559592575707807752) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 108856349163556) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 8560118005998136262698) (lf 9597689991)) (node (lf 1044936279962468488) (lf 113262583201856) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192783) (lf 1098983323848310826) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084153393) (lf 666609713080860684) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 44533509398541) (lf 9150404794865009737744) (lf 7231970451485188653106) (lf 44533509398541)) (node (lf 7852204069) (lf 105013293342740) (lf 7852204069) (lf 7852204069)) (node (lf 134154714497172) (lf 882810542942093372) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121131065) (lf 8560181039900245147660) (lf 8121131065) (lf 8121131065))) (node (node (lf 6107144219) (lf 113260972589096) (lf 9003074060844199149628) (lf 6107144219)) (node (lf 138001260109995) (lf 909832137485139980) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 1099000918181838922) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 7453331363877431509012) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346525) (lf 1736788) (lf 4362346525) (lf 4362346525)) (node (lf 126458200178887) (lf 122606955348004) (lf 126458200178887) (lf 126458200178887)) (node (lf 13282196222757368004648) (lf 828737101985251336) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473719) (lf 1098976173398310948) (lf 3473719) (lf 3473719)))) (node (node (node (lf 79174032212100) (lf 3375481) (lf 909828284765110320) (lf 79174032212100)) (node (lf 131403384971431) (lf 119860592590926) (lf 131403384971431) (lf 131403384971431)) (node (lf 131956429430928) (lf 114355585286192) (lf 131956429430928) (lf 131956429430928)) (node (lf 1990771) (lf 801717702841630732) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 8855401004873196158992) (lf 1098976173398655026) (lf 936828446616682632)) (node (lf 101717107859607) (lf 1004400582565707784) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885333) (lf 1004411581708681284) (lf 8120885333) (lf 8120885333)) (node (lf 16980599027) (lf 81367081975828) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 8855301938875533361192) (lf 8707800060372300988486) (lf 51129237020685)) (node (lf 8389140541) (lf 1098983321835044876) (lf 8389140541) (lf 8389140541)) (node (lf 942183) (lf 1062972121699680338) (lf 942183) (lf 942183)) (node (lf 3457287) (lf 909808494763917332) (lf 3457287) (lf 3457287))) (node (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (node (lf 128657491845258) (lf 122609103093796) (lf 128657491845258) (lf 128657491845258)) (node (lf 1925227) (lf 8707610875103090622472) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 1098981670956531748) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 134148203970596) (lf 1138823)) (node (lf 31338833174565) (lf 7822284274044454305838) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315431437) (lf 1004403883113906214) (lf 7315431437) (lf 7315431437)) (node (lf 139104396091627) (lf 8560090965708674318344) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 7084306408210998558736) (lf 1098986069003108400) (lf 9887580933094851559428)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113170) (lf 945860937054306354) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139104933028083) (lf 76971988353036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704491029) (lf 9297996768450533867548) (lf 8560199078488010473528) (lf 5704491029)) (node (lf 466985) (lf 1044957718224109576) (lf 466985) (lf 466985)) (node (lf 1126021967331868826) (lf 936857580520210502) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105067245757) (lf 909808493555744788) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 846763051944411276) (lf 116559910174766) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564847) (lf 882786897200971796) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 5460866824533992112136) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 936839987327189028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 828753597075750950) (lf 10000343173)) (node (lf 57728186064937) (lf 8855301946572114755638) (lf 57728186064937) (lf 57728186064937)) (node (lf 113813078204559) (lf 1098983323579875366) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 8707745983091911983112) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 136349106503696) (lf 1098993765584617520) (lf 11745222795)) (node (lf 3825623061) (lf 9298167936022699835476) (lf 3825623061) (lf 3825623061)) (node (lf 5704818709) (lf 909832140437930040) (lf 5704818709) (lf 5704818709)) (node (lf 16712130791) (lf 7231970430594467725324) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 9150539909450900865052) (lf 8707755018878469062716) (lf 14429905047)) (node (lf 33539064487979) (lf 122604942131212) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321693) (lf 1004418179181199434) (lf 6510321693) (lf 6510321693)) (node (lf 2056431) (lf 6936804515414115024916) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 136351925076026) (lf 1269911) (lf 1269911)) (node (lf 14228693124) (lf 122605479362580) (lf 14228693124) (lf 14228693124)) (node (lf 15638257863) (lf 6936642379230459625480) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 127550328537124) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 8707800044979138199594) (lf 11208351879)) (node (lf 102816082649227) (lf 123158187999296) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965201) (lf 105015708942384) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991998988336) (lf 6789068428839538032652) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 8265006115321614434320) (lf 9002857882564526833714) (lf 82209907429036952849072140)) (node (lf 7852236821) (lf 666607518017028104) (lf 7852236821) (lf 7852236821)) (node (lf 1761367) (lf 936852082962071612) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 8707773006888699510796) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361555) (lf 131952670539816) (lf 8707773037675025088580) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 1004417075508805644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 122609505894480) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 8560136008302017871892) (lf 8658034753) (lf 8658034753))) (node (node (lf 794657) (lf 1966192) (lf 794657) (lf 794657)) (node (lf 1035945575865442438) (lf 105015306240036) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132506789404841) (lf 936823494652755976) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 909828284765110308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92368641532036) (lf 3187075) (lf 1062950674377408560) (lf 92368641532036)) (node (lf 1071961176664260774) (lf 117661971955796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12470404365078758055954) (lf 6376095792) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 111830139851395719213236274) (lf 909804095509135372) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1204243) (lf 92369446043676) (lf 7305757431078695960632) (lf 1204243)) (node (lf 135801968418967) (lf 882810539452432392) (lf 135801968418967) (lf 135801968418967)) (node (lf 991319) (lf 936856481008582724) (lf 991319) (lf 991319)) (node (lf 16846315739) (lf 882786895388770324) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 116559507521576) (lf 8707800062571324244042) (lf 85837127537679366701088780)) (node (lf 139101174472891) (lf 81370236092436) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925349) (lf 127550328922204) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8707800032884510294036) (lf 3326217) (lf 3326217))) (node (node (lf 10847144912192706764806) (lf 138552827412566) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7315529803) (lf 122609640030244) (lf 7315529803) (lf 7315529803)) (node (lf 7181262891) (lf 9002776794681489833992) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 1044942872669356068) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1089541) (lf 3342675) (lf 801731996492890150) (lf 1089541)) (node (lf 26940786663433) (lf 113261375242286) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523139655) (lf 882796792805621798) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957302051044) (lf 7453313342881852227592) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 702640716170477700) (lf 9150341744470226436112) (lf 936859778536783920) (lf 702640716170477700)) (node (lf 7718002739) (lf 8265096221399022469198) (lf 7718002739) (lf 7718002739)) (node (lf 7852433491) (lf 1044932977064927282) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028053) (lf 6789203536828359393292) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670533) (lf 9298023790048298139676) (lf 8707800052675719594040) (lf 117108525670533)) (node (lf 8120639529) (lf 1098983321566609416) (lf 8120639529) (lf 8120639529)) (node (lf 6510321755) (lf 108858027245638) (lf 6510321755) (lf 6510321755)) (node (lf 1139548161054703804) (lf 1062930883168043028) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 778273) (lf 136351119769646) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241696) (lf 1004411578487455764) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 6789032397843495747592) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 1098969576328445988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 8707745999584586399782) (lf 13221666949)) (node (lf 101716168335497) (lf 123157516910646) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 860288695306485802) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 8707800026287440527368) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 95667175669776) (lf 1062977062656868400) (lf 13892968591)) (node (lf 7852236851) (lf 9298140915524447191126) (lf 7852236851) (lf 7852236851)) (node (lf 64327672045589) (lf 101161445851192) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 9002857861673805905932) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825377289) (lf 8265123215508996046876) (lf 9002920938456868274236) (lf 3825377289)) (node (lf 94905178124558541550665754) (lf 860288693293219852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 1044946177043005514) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 7674674278363839266836) (lf 2023647) (lf 2023647))) (node (node (lf 1237135) (lf 116561118134336) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 1062954525352886292) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 666607517815701512) (lf 16577781959) (lf 16577781959)) (node (lf 3211569) (lf 846774590507466788) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 909824986230177840) (lf 13356032135)) (node (lf 128654538793098) (lf 8855392024062220468288) (lf 128654538793098) (lf 128654538793098)) (node (lf 123709085573265) (lf 122608700391472) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107217) (lf 7453151215494289850380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697059469) (lf 117657408552976) (lf 9002902918560800620594) (lf 114908697059469)) (node (lf 1499191) (lf 122604673597448) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 103360469106748) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121531563521933496) (lf 8707800028486463782924) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550627475) (lf 8264925063722461151272) (lf 945863680062013508) (lf 12550627475)) (node (lf 1548349) (lf 76972190040076) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 1098992666073096272) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162371) (lf 7748515297854340235284) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 117661569302606) (lf 10805813393) (lf 10805813393)) (node (lf 7181393995) (lf 107764957872164) (lf 7181393995) (lf 7181393995)) (node (lf 136904835899561) (lf 1098953083654012936) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375425) (lf 1062950674377408548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033517067) (lf 3416479) (lf 909830483788398640) (lf 5033517067)) (node (lf 26941189333009) (lf 136353669906516) (lf 26941189333009) (lf 26941189333009)) (node (lf 120410953392339) (lf 129749620613168) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 747674507178983436) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 95667980976156) (lf 9002857885863061717048) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 891787499385962504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991329) (lf 107758515617860) (lf 991329) (lf 991329)) (node (lf 16846119099) (lf 1044916484390027284) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 136350717116456) (lf 1044949469739319376) (lf 85837127663781805736230924)) (node (lf 138551351550138) (lf 1004393986301149204) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990891) (lf 129757338239068) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 9002956945263654748180) (lf 3440913) (lf 3440913))) (node (node (lf 100616656707719) (lf 138553095848026) (lf 100616656707719) (lf 100616656707719)) (node (lf 5033730061) (lf 127556167467044) (lf 5033730061) (lf 5033730061)) (node (lf 15906726059) (lf 882780298319101960) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 1044943972181000228) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 1044946171204288548) (lf 155653)) (node (lf 819750800968704134) (lf 138554572243056) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7315529797) (lf 134153237332004) (lf 7315529797) (lf 7315529797)) (node (lf 15772246187) (lf 74772965097480) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3506559) (lf 1098981670956531760) (lf 11476787339)) (node (lf 35737416572945) (lf 136353804124246) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605361377491) (lf 882810542271004722) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 828739301008605196) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 116558702215196) (lf 882806688208945208) (lf 14161207443)) (node (lf 4362543159) (lf 945830694914506760) (lf 4362543159) (lf 4362543159)) (node (lf 51133398212635) (lf 1062957277017636932) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366077) (lf 9002758786880050085908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914654638229) (lf 8855419032465845207080) (lf 1098993765584699474) (lf 103914654638229)) (node (lf 532543) (lf 860285395295158292) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1062977062656868447) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 9003074038853966594068) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 91265639514150) (lf 1409392645)) (node (lf 31339370061861) (lf 8855401021365870575662) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912858300615) (lf 1004418176765280294) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 9002839845076273135624) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 1179664) (lf 945870276460675120) (lf 3154255887)) (node (lf 102266796662930) (lf 9150593980134220103758) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327135158341) (lf 860290895269298232) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027414004498644) (lf 7231952416195958210572) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558702747780) (lf 123155772080156) (lf 1098979471933538360) (lf 116558702747780)) (node (lf 105565532897448) (lf 105012755988492) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389369947) (lf 1062972120894373958) (lf 8389369947) (lf 8389369947)) (node (lf 1056863) (lf 7305712375291212873748) (lf 1056863) (lf 1056863))) (node (node (lf 778255) (lf 131953610063926) (lf 778255) (lf 778255)) (node (lf 106115624304824) (lf 936830092729516052) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 9002641686692668473352) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 101158828245028) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 9003074048749571244070) (lf 4764852231)) (node (lf 127555698237606) (lf 9298023806540972556346) (lf 127555698237606) (lf 127555698237606)) (node (lf 6510223439) (lf 1044940128319766570) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695729) (lf 8707908112678497615880) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175837705) (lf 7084369458605781860368) (lf 8560118010396182773810) (lf 26939175837705)) (node (lf 4094107669) (lf 9150593986731289870426) (lf 4094107669) (lf 4094107669)) (node (lf 134704470204565) (lf 1062972119954849848) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 8560172032700990390284) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450144256008) (lf 102265856147496) (lf 1062952873400959036) (lf 10330428900450144256008)) (node (lf 138001394393259) (lf 1004410478438940684) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 1062972121162809418) (lf 778331) (lf 778331)) (node (lf 1126035162746568894) (lf 9002839851673342902292) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (node (lf 1468229559387742214) (lf 105014500835364) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 66528037642281) (lf 765686706262540296) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 97862709297188) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92918464454791) (lf 3309941) (lf 846777889042399280) (lf 92918464454791)) (node (lf 91277957943850287122137102) (lf 9150593972437638709312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131955422773392) (lf 111057050353712) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507124990160) (lf 747674506507878412) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 114909770817673) (lf 138548129792016) (lf 9002947954557074407474) (lf 114909770817673)) (node (lf 101717107957927) (lf 122604673695752) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 1099000917242314812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 1098955282677727244) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 9150404808059149271080) (lf 1098986069003305028) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 1062954524816015372) (lf 8389107771) (lf 8389107771)) (node (lf 876645) (lf 1044950569250971730) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 8560181044298291658772) (lf 3293443) (lf 3293443))) (node (node (lf 15101075617) (lf 119860995244116) (lf 15101075617) (lf 15101075617)) (node (lf 128657491869899) (lf 122608834625572) (lf 128657491869899) (lf 128657491869899)) (node (lf 1117020816129425576) (lf 7674593206973476683784) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522881) (lf 103360267517988) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1098992666072973348) (lf 1106053)) (node (lf 1035927981531652230) (lf 9150404811357684154414) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315529741) (lf 860285396503117862) (lf 7315529741) (lf 7315529741)) (node (lf 7584194667) (lf 6789203534629336137736) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624500363) (lf 85771570872336) (lf 107758314094640) (lf 13624500363)) (node (lf 11215908654132681310224) (lf 136354072559706) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 981902380739747986) (lf 1004411580500721714) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8121131093) (lf 909804095509233676) (lf 8121131093) (lf 8121131093))) (node (node (lf 7748434236364146507923) (lf 138548935098396) (lf 7674737348549831868472) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 122604674056200) (lf 4362543145) (lf 4362543145)) (node (lf 138003407790235) (lf 1098986069003329604) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 846758097833033748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 720662262378037388) (lf 102266258800686) (lf 9003074085033454960744) (lf 720662262378037388)) (node (lf 1581247) (lf 828743701672427540) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 1099008064269221996) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 846767993437601828) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 9002812839971183280166) (lf 4630683653)) (node (lf 57728185999397) (lf 7822257256844736544822) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858267791) (lf 1044926379995160614) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 7674728314962298044424) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 119856431841296) (lf 1098992666072973360) (lf 9731956871)) (node (lf 1089973376620322962) (lf 8265123246295321624660) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7852499029) (lf 891817741928415288) (lf 7852499029) (lf 7852499029)) (node (lf 7986896951) (lf 8560117989505461846028) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642899) (lf 8043735265026314502172) (lf 882808887232200764) (lf 14429642899)) (node (lf 1116998273120780456) (lf 747674510333100044) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057749) (lf 936859779543466058) (lf 68725987057749) (lf 68725987057749)) (node (lf 909407) (lf 8560090972305744085012) (lf 909407) (lf 909407))) (node (node (lf 1319055) (lf 116560715481146) (lf 1319055) (lf 1319055)) (node (lf 1459221260487139332) (lf 1004418175557320724) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 6912794663) (lf 666607514862911496) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 111055640854564) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 8707691958588081111082) (lf 10134560903)) (node (lf 127555698237576) (lf 116561118134336) (lf 127555698237576) (lf 127555698237576)) (node (lf 62127843434513) (lf 1098971775352168490) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 6272559594774731063308) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398537) (lf 102264245534736) (lf 7453331380370105925682) (lf 44533509398537)) (node (lf 7852204053) (lf 122606687084582) (lf 7852204053) (lf 7852204053)) (node (lf 1098995421161226388) (lf 882808887433527356) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121032761) (lf 7674755338759085572108) (lf 8121032761) (lf 8121032761))) (node (node (lf 3959644179) (lf 116559507521576) (lf 7674755369545411149892) (lf 3959644179)) (node (lf 138001260109979) (lf 909804096918732812) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 945870277333106768) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 7674692292762348781588) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830173) (lf 1753174) (lf 6509830173) (lf 6509830173)) (node (lf 117661570228358) (lf 12818186276) (lf 117661570228358) (lf 117661570228358)) (node (lf 13282196226605860044840) (lf 846751500763168776) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3506487) (lf 846777889042399268) (lf 3506487) (lf 3506487)))) (node (node (node (lf 756683911430455428) (lf 3424633) (lf 936849882931986480) (lf 756683911430455428)) (node (lf 131403384971407) (lf 123159127523406) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 115455096930352) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 828739301008506892) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155233932) (lf 9150548910053085855760) (lf 9003056040948131495986) (lf 936836693155233932)) (node (lf 135802102669479) (lf 860288693024784392) (lf 135802102669479) (lf 135802102669479)) (node (lf 712789) (lf 909834889686761540) (lf 712789) (lf 712789)) (node (lf 16980599019) (lf 801722100888141844) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 9150449844055423057960) (lf 8707908146763358076998) (lf 51131384569877)) (node (lf 68723839311901) (lf 1098955282677751820) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 1098993770618060882) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 8560199058696801173524) (lf 3178761) (lf 3178761))) (node (node (lf 30239724216359) (lf 138552693194836) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212746) (lf 114355585286180) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315742795) (lf 9002758780282980319240) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 909834881834975268) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 1062977062656868388) (lf 1204359)) (node (lf 22542605918217) (lf 7896071250339426730030) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315628045) (lf 860290894061338662) (lf 7315628045) (lf 7315628045)) (node (lf 139104396091621) (lf 8707664918298619166728) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720907) (lf 92368640737296) (lf 936857579513495600) (lf 86321394720907)) (node (lf 3959873587) (lf 138553498501216) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 105015306584114) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 1044912086343614476) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 696341) (lf 105563585773596) (lf 8707773031077955321912) (lf 696341)) (node (lf 991289) (lf 1062954524547579912) (lf 991289) (lf 991289)) (node (lf 1126021967331803290) (lf 1004417079401119814) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105067180221) (lf 936830091722620948) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 846764701413179532) (lf 119858445107246) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581121) (lf 1004410478975811604) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 630578717038575624) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 91265639432228) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 8560118003799113007142) (lf 13221568645)) (node (lf 57727649128457) (lf 9150449851752004452406) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532717199) (lf 1098969576328912934) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 9002893888271801679880) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 138548129792016) (lf 127550328897584) (lf 13892706443)) (node (lf 7852204083) (lf 8265123247394833252438) (lf 7852204083) (lf 7852204083)) (node (lf 7852433429) (lf 1004417078461595704) (lf 7852433429) (lf 7852433429)) (node (lf 16712130775) (lf 7453331359479384997900) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870385950048390) (lf 9298113862040845713436) (lf 909830484996472892) (lf 963870385950048390)) (node (lf 67624059232299) (lf 860285394758287372) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057693) (lf 111063492952138) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 7231952420594004721684) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 138550948364346) (lf 1269903) (lf 1269903)) (node (lf 15302434948) (lf 1044940126843371540) (lf 15302434948) (lf 15302434948)) (node (lf 15638257831) (lf 7231790284410349322248) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 129749620228132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 828760191729549360) (lf 13355835527)) (node (lf 129205167055019) (lf 131954281152576) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192721) (lf 105015977410608) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991730552880) (lf 6936642381429482881036) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 8855301925681393827856) (lf 882803389674061874) (lf 82209907429036952849072136)) (node (lf 7852040213) (lf 1004384089891045384) (lf 7852040213) (lf 7852040213)) (node (lf 5839151175) (lf 945860937725395004) (lf 5839151175) (lf 5839151175)) (node (lf 136905775456441) (lf 9002920912068589207564) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 136350717116456) (lf 936856480807256132) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 945832893937762316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321745) (lf 1044949469739343952) (lf 6510321745) (lf 6510321745)) (node (lf 8657969249) (lf 8707709960891962720276) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346513) (lf 2031736) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 97862910623780) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 74772964999176) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440955) (lf 936849882931986468) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3219847) (lf 1098979471933243440) (lf 1138699)) (node (lf 1071961176664260750) (lf 119860995244116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470512451469814947858) (lf 14966030384) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577896691) (lf 936825693676011532) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 7084306414808068325404) (lf 7674692312553558081592) (lf 3422724115)) (node (lf 135801968320663) (lf 882780300131205128) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967253) (lf 1004417079266902084) (lf 8120967253) (lf 8120967253)) (node (lf 16846315707) (lf 891794094777729044) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 117659019165736) (lf 1044946171204436042) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 122605478903828) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 127558314950748) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 9002947938064399990804) (lf 3178765) (lf 3178765))) (node (node (lf 100617059377319) (lf 123159932829786) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436432397) (lf 12818546724) (lf 5436432397) (lf 5436432397)) (node (lf 16040960235) (lf 801715503818473480) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 1062957271447273508) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 872488965) (lf 3178841) (lf 828753594659766310) (lf 872488965)) (node (lf 57727649128487) (lf 123156980039726) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556295) (lf 1004410480183771174) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554573168874) (lf 7674674271766769500168) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 79174300680324) (lf 95667175669776) (lf 111056849027120) (lf 79174300680324)) (node (lf 63225878470707) (lf 8043744299713359953998) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704933397) (lf 1062954527366152242) (lf 5704933397) (lf 5704933397)) (node (lf 136905641205973) (lf 6936777489418304241676) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85771907383428) (lf 113260167282716) (lf 9002947957855609290808) (lf 85771907383428)) (node (lf 106115288719529) (lf 1098953083654496264) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057755) (lf 122608834805830) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105000128700) (lf 1098959680723877908) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 221207) (lf 138550143057966) (lf 221207) (lf 221207)) (node (lf 96718788228421268288176160) (lf 909832138022010900) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906676933) (lf 7231754255613330292744) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 93461709930532) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882786900221427845) (lf 3195235) (lf 8560199068592405823526) (lf 882786900221427845)) (node (lf 128105521160359) (lf 131953610063926) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297806) (lf 882810541734133802) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 9002947931467330224136) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 7895990169053459496976) (lf 1099005860212703280) (lf 7600842263877932630150)) (node (lf 3422855189) (lf 8855446079352376918102) (lf 3422855189) (lf 3422855189)) (node (lf 64327135043605) (lf 1044940129259290680) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 7453367388276404027404) (lf 16577781975) (lf 16577781975))) (node (node (lf 172041) (lf 9298140883638609985564) (lf 8560226102284798001212) (lf 172041)) (node (lf 103916399648939) (lf 860290892316508172) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369885) (lf 1044946171204460618) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 7748461254658811691028) (lf 2023615) (lf 2023615))) (node (node (lf 1564823) (lf 117660629778496) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 1062930883168428052) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 8559955857719852957704) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 882803388063301668) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3539315) (lf 936846584397054000) (lf 7305658333200028598407)) (node (lf 128655344099466) (lf 8265105220901695832128) (lf 128655344099466) (lf 128655344099466)) (node (lf 132505178595473) (lf 108864469516336) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 7748299120674179547148) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059465) (lf 119856431841296) (lf 909824987438334002) (lf 114908697059465)) (node (lf 31339772796967) (lf 1004393985495842824) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 1044940129527726140) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708437688) (lf 9002947933666353479692) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14698111123) (lf 8855220874082240544808) (lf 8707809066472044118084) (lf 14698111123)) (node (lf 4362575931) (lf 122604942491660) (lf 4362575931) (lf 4362575931)) (node (lf 15101313232) (lf 115461539463250) (lf 15101313232) (lf 15101313232)) (node (lf 3187075) (lf 882786896999645204) (lf 3187075) (lf 3187075))) (node (node (lf 12953329821) (lf 119860592590926) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694858) (lf 107758515421220) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136905372803241) (lf 747672308155727880) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408193) (lf 1098979471933243428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597722763) (lf 3506557) (lf 936852081955274800) (lf 9597722763)) (node (lf 62125695688745) (lf 138552693194836) (lf 62125695688745) (lf 62125695688745)) (node (lf 133605092925651) (lf 134153237332016) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 8560036924712169029644) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 102265050841116) (lf 7305793459875714990136) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1004411577682149384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956272724) (lf 122608700588100) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9298289549712696230074) (lf 1062930883167944724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 7896161319033439420456) (lf 1062963868517236816) (lf 86322065875085)) (node (lf 1135012671898730652) (lf 1004396185324437524) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 133056612319460) (lf 134153237332060) (lf 133056612319460) (lf 133056612319460)) (node (lf 3457297) (lf 1044916484390486036) (lf 3457297) (lf 3457297))) (node (node (lf 127005875314855) (lf 131956428636256) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315628107) (lf 127550328922148) (lf 7315628107) (lf 7315628107)) (node (lf 16040943819) (lf 891787497708060680) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 1062958370958917668) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 1062960569982205988) (lf 155655)) (node (lf 1035927981531660455) (lf 138555109113976) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5436383245) (lf 134148203995172) (lf 5436383245) (lf 5436383245)) (node (lf 9224444023324234301610) (lf 1044909887320358920) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3539327) (lf 909834881834975280) (lf 13624270987)) (node (lf 62126769446953) (lf 138552827412566) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605092909203) (lf 882803389875388466) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 846753699786522636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 123155772080156) (lf 8560172056890246201400) (lf 12013756563)) (node (lf 66524816023607) (lf 1004418174752014344) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072629275) (lf 1062957271447494724) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329235005) (lf 9002776801278559600660) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638221) (lf 8855446054063609479208) (lf 1062977062656868444) (lf 103914654638221)) (node (lf 516155) (lf 801722103908155412) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 1062977070374420584) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 765703198936973348) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 1044926379994775590) (lf 2483134469)) (node (lf 26940786647049) (lf 9150548926545760272430) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405666967755) (lf 105014501277734) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 7674692286165279014920) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 113259361976336) (lf 114355383959600) (lf 5301739535)) (node (lf 133053390700723) (lf 9150666037728258162766) (lf 133053390700723) (lf 133053390700723)) (node (lf 46734814781461) (lf 882810542673657912) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 7453313345080875483148) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 450583) (lf 136349911810076) (lf 8707908139066776682552) (lf 450583)) (node (lf 1116998273120780456) (lf 76972189581324) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241869853) (lf 1098987173548294214) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 7453286327881157722132) (lf 1007735) (lf 1007735))) (node (node (lf 86441664369572614215221262) (lf 136351656640566) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115624304800) (lf 1004417076045676564) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274567) (lf 666607514057605128) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 103358119936036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 936842186350526506) (lf 4765048839)) (node (lf 127554691580040) (lf 136351925076026) (lf 127554691580040) (lf 127554691580040)) (node (lf 7583965263) (lf 1062954526829281322) (lf 7583965263) (lf 7583965263)) (node (lf 70926084186161) (lf 9003056017858387312648) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 44531361882121) (lf 100065222246416) (lf 8707691962986127622194) (lf 44531361882121)) (node (lf 7852236857) (lf 9298167939321234718810) (lf 7852236857) (lf 7852236857)) (node (lf 134154714497220) (lf 1098983324787834936) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121131113) (lf 8707745985290935238668) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269787) (lf 105564391079976) (lf 1098981670956793916) (lf 1269787)) (node (lf 138001394393243) (lf 891789698409218060) (lf 138001394393243) (lf 138001394393243)) (node (lf 778327) (lf 1098989372571549770) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 7231970434992514236436) (lf 8658067577) (lf 8658067577))) (node (node (lf 270365) (lf 138551351017536) (lf 270365) (lf 270365)) (node (lf 12027736550504854511622) (lf 122606686879780) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13282196226605860044900) (lf 74770012209160) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408183) (lf 1044932977064558628) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92918464454789) (lf 3342709) (lf 882806686598234160) (lf 92918464454789)) (node (lf 91277957943849737030778894) (lf 116562057658446) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080987069898670224) (lf 122609103093808) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124957392) (lf 765688905285795852) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 720655664502898824) (lf 7896134284241535614992) (lf 945853784457363506) (lf 720655664502898824)) (node (lf 101717107957911) (lf 860285394489851912) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 891820491177246788) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 8707908114877520871436) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 105564391079976) (lf 8707908145663846449220) (lf 1286173)) (node (lf 68723570860061) (lf 1062926485121916940) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 1044957723190165586) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 8707754996888236507156) (lf 3326211) (lf 3326211))) (node (node (lf 1008911880453062800) (lf 123159530176596) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119860593516682) (lf 111063492804644) (lf 119860593516682) (lf 119860593516682)) (node (lf 1117024664621465768) (lf 747672311108517896) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3547567) (lf 1044938474622779428) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 127550328897572) (lf 1138821)) (node (lf 1384489) (lf 105564793733166) (lf 1384489) (lf 1384489)) (node (lf 7315628101) (lf 1004400584578973734) (lf 7315628101) (lf 7315628101)) (node (lf 8389533805) (lf 7674647250169005228040) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 92368640737296) (lf 1044942872669356080) (lf 1155085)) (node (lf 11216124835161333678120) (lf 138553095848026) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1089988771796639890) (lf 909832140035276850) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8389566549) (lf 936825693676109836) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 7822203199355556839452) (lf 9002902921859335503928) (lf 1220629)) (node (lf 532537) (lf 1044940126038065160) (lf 532537) (lf 532537)) (node (lf 1126021967331868874) (lf 909835982755938374) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852675792886373586534460) (lf 882786895388868628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 846764701413228692) (lf 105564793733166) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564859) (lf 860290892853379092) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 1099008059235991647) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 882796790993436708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 6936804525309719674918) (lf 4630814725)) (node (lf 57727112224777) (lf 105565330604086) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 1062940778773078054) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 7748515291257270468616) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 123154966773776) (lf 115454895603760) (lf 11745239183)) (node (lf 4094107699) (lf 9298140914424935563348) (lf 4094107699) (lf 4094107699)) (node (lf 6241820693) (lf 891813887665029176) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 8707691942095406694412) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 8265096193911231774748) (lf 8707746011679214305340) (lf 12282159239)) (node (lf 136352328261800) (lf 1004393985764278284) (lf 136352328261800) (lf 136352328261800)) (node (lf 53332555767837) (lf 1004417079669555274) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138689183988937637950) (lf 8707664924895688933396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564833) (lf 123157785346106) (lf 1564833) (lf 1564833)) (node (lf 125908377182341) (lf 105013293318164) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 6567707497755597504520) (lf 16040927463) (lf 16040927463)) (node (lf 3424553) (lf 114354578391076) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 8560199070791429079082) (lf 11208302727)) (node (lf 1342130966160039946) (lf 117660629778496) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 7584096337) (lf 1099000916034355242) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991999184976) (lf 666609713886167052) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82209907356971112272592904) (lf 105562780467216) (lf 7674692309255023198258) (lf 82209907356971112272592904)) (node (lf 4093943829) (lf 630578720997998600) (lf 4093943829) (lf 4093943829)) (node (lf 1098995421161226388) (lf 1004410481660166204) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643749955258445950943288) (lf 909804096717406220) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959644171) (lf 119858042454056) (lf 909834883042984004) (lf 3959644171)) (node (lf 138001260044443) (lf 1004413776973873164) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 1004418179583852624) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 7748479269057321205780) (lf 8658034801) (lf 8658034801))) (node (node (lf 270353) (lf 1785946) (lf 270353) (lf 270353)) (node (lf 126457663250566) (lf 6375735332) (lf 126457663250566) (lf 126457663250566)) (node (lf 13282196226605860028456) (lf 882780298319003656) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522871) (lf 882806686598234148) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92368171745412) (lf 3449251) (lf 101161244229680) (lf 92368171745412)) (node (lf 131403384938639) (lf 131955220676686) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618214931) (lf 122609640030256) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 846753699786424332) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233928) (lf 8855446040869469945872) (lf 9003074055346641010738) (lf 936836693155233928)) (node (lf 100617327796375) (lf 828737104602660872) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967255) (lf 909834883244310596) (lf 8120967255) (lf 8120967255)) (node (lf 16980599003) (lf 828743699055018004) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 9298023796645367906344) (lf 936859779342139466) (lf 51131384569869)) (node (lf 8389107741) (lf 1099000914021089292) (lf 8389107741) (lf 8389107741)) (node (lf 1594336947366314084) (lf 1099000918718709842) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3211529) (lf 8707773011286746021908) (lf 3211529) (lf 3211529))) (node (node (lf 56628540153895) (lf 123159664394326) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436432453) (lf 115461539381284) (lf 5436432453) (lf 5436432453)) (node (lf 7315742763) (lf 765686706665242632) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 936856480001851428) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 1099005860212703268) (lf 1204363)) (node (lf 57727112241189) (lf 8265006131814288850990) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802479628) (lf 1004406082137194534) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1135039063399416036) (lf 9002812823478508863496) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720901) (lf 8264898028930557345808) (lf 108857825738800) (lf 86321394720901)) (node (lf 7717969971) (lf 136355548954736) (lf 7717969971) (lf 7717969971)) (node (lf 6241820755) (lf 122607492628530) (lf 6241820755) (lf 6241820755)) (node (lf 139104664576213) (lf 1062926485121531916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704491029) (lf 7822284264148849655836) (lf 936849883737489464) (lf 5704491029)) (node (lf 4362543145) (lf 1062924286098661384) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956382669815962) (lf 945864779774967878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 945837291111579668) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 123156980039726) (lf 270363) (lf 270363)) (node (lf 35738222010417) (lf 891817739512496148) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443580645) (lf 630578717843881992) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 1044926379994693668) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 8707709970787567370278) (lf 10000375941)) (node (lf 57728185999369) (lf 9298023804341949300790) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 1099000915765919782) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 8707754990291166740488) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 6715398548333900709904) (lf 129749620588592) (lf 11745222791)) (node (lf 4094058533) (lf 8855419057754612645974) (lf 4094058533) (lf 4094058533)) (node (lf 64327672045637) (lf 1004418177973239864) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 8560136003903971360780) (lf 16712130743) (lf 16712130743))) (node (node (lf 188425) (lf 8043744272225569259548) (lf 8560199080687033729084) (lf 188425)) (node (lf 32439015923739) (lf 801717705861644300) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369941) (lf 111057050501194) (lf 8389369941) (lf 8389369941)) (node (lf 2056383) (lf 7305739396888977145876) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 1572928) (lf 1564827) (lf 1564827)) (node (lf 125358554259588) (lf 1044916484390510612) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040911047) (lf 7674512142180183867400) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 134148203610148) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 846774590507466800) (lf 11208417415)) (node (lf 102266259726474) (lf 136352327729216) (lf 102266259726474) (lf 102266259726474)) (node (lf 12396716473473078771728) (lf 107764957872176) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279994892218925104) (lf 7231790286609372577804) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849055752) (lf 113259361976336) (lf 9002893911361545863218) (lf 82209907429036952849055752)) (node (lf 11363716799950966112292) (lf 105012487553032) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 7986667591) (lf 945859282216828988) (lf 7986667591) (lf 7986667591)) (node (lf 136905641238713) (lf 936825694481678348) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550643867) (lf 138549740404776) (lf 8560226106682844512324) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 1004418175020449804) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8657838173) (lf 1062963868517261392) (lf 8657838173) (lf 8657838173)) (node (lf 8657969217) (lf 9002857866071852417044) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830161) (lf 2064508) (lf 6509830161) (lf 6509830161)) (node (lf 6107553867) (lf 105015708942372) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803301) (lf 1044909887320260616) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522875) (lf 101161244229668) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885787659) (lf 3375485) (lf 882808885621522480) (lf 2885787659)) (node (lf 1071961176664227982) (lf 123159530176596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512453668838203410) (lf 127556167467056) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16846332147) (lf 1044912086343516172) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 92369446043676) (lf 7748479288848530505784) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1004410478170505224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794709) (lf 945863680263340100) (lf 794709) (lf 794709)) (node (lf 16846250203) (lf 909808493555646484) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 123156577386536) (lf 1062960569982353482) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 860278798225293332) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 129755190755420) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 945837291782946836) (lf 3375377) (lf 3375377))) (node (node (lf 96218610196615) (lf 131956025983066) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241738821) (lf 6376095780) (lf 6241738821) (lf 6241738821)) (node (lf 16846266603) (lf 828737101985349640) (lf 16846266603) (lf 16846266603)) (node (lf 3227975) (lf 1098986069003108388) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1409359877) (lf 3211609) (lf 846767993437683750) (lf 1409359877)) (node (lf 31338833174537) (lf 8855364992568851546158) (lf 31338833174537) (lf 31338833174537)) (node (lf 43435743043599) (lf 1004411579695415334) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554371817700) (lf 828737104401334280) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85771571798154) (lf 100065222246416) (lf 1044946171204288560) (lf 85771571798154)) (node (lf 102816619585683) (lf 8265105228598277226574) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 1062972119552196658) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 8560090967907697573900) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116558702747794) (lf 116558702215196) (lf 945857082992246840) (lf 116558702747794)) (node (lf 136902151184567) (lf 860268902083624972) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555816989) (lf 1044943972181205062) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105000063164) (lf 6789203541226405904404) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 221199) (lf 105565330604086) (lf 221199) (lf 221199)) (node (lf 96718788228421268019740704) (lf 909808494965243924) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547845) (lf 7674476113383164837896) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 828755793682972708) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3309923) (lf 8560226090190170095654) (lf 1105927)) (node (lf 128104447402121) (lf 136351656640566) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 882798991828877354) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 9002956938666584981512) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 8264925050528321617936) (lf 1099008059235991600) (lf 1187857)) (node (lf 7852154917) (lf 9150593984532266614870) (lf 7852154917) (lf 7852154917)) (node (lf 134704470319301) (lf 1044936275599810616) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 7674728317161321299980) (lf 16577781943) (lf 16577781943))) (node (node (lf 466965) (lf 9298167905236374257692) (lf 8707800054874742849596) (lf 466965)) (node (lf 103916399648923) (lf 1004406080392364044) (lf 103916399648923) (lf 103916399648923)) (node (lf 105181121531399715726983196) (lf 1044957722653294666) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1958111) (lf 828743701471100948) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 119859653066816) (lf 1564815) (lf 1564815)) (node (lf 1468229559387799623) (lf 1062972117538930708) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15503777959) (lf 8707529810309797806088) (lf 15503777959) (lf 15503777959)) (node (lf 3309873) (lf 891810587452260388) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3178869) (lf 97862709297200) (lf 1122313)) (node (lf 1053944579064422538) (lf 8855401031261475225664) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 132506252353681) (lf 108858027065392) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 8559955859918876213260) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88520417976457) (lf 123154966773776) (lf 9002920932959310135346) (lf 88520417976457)) (node (lf 93694038668630720082395158) (lf 860280996443275272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 1044938474623066172) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708339384) (lf 9002956940865608237068) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12550627467) (lf 9150368779262130241576) (lf 9002956971651933814852) (lf 12550627467)) (node (lf 35738222026781) (lf 1044940126306500620) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101313184) (lf 115455097012306) (lf 15101313184) (lf 15101313184)) (node (lf 3195139) (lf 8707745989688981749780) (lf 3195139) (lf 3195139))) (node (node (lf 15100813469) (lf 123159127523406) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 122608700391460) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465828) (lf 6567788562548890320904) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440961) (lf 882808885621522468) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10403029131) (lf 3539325) (lf 103360267518000) (lf 10403029131)) (node (lf 35737416622097) (lf 119861129461846) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211795902611) (lf 134148203995184) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 9002758782482003574796) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 105563585773596) (lf 7453367412465659838520) (lf 12013707411)) (node (lf 1515577) (lf 909801897895477256) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1044942878508122180) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1098959680723779604) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 8265096200508301541416) (lf 1098992666073071696) (lf 103914386186389)) (node (lf 1135012671898730652) (lf 105013292957716) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 134148203995228) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 1062930883168403476) (lf 3490065) (lf 3490065))) (node (node (lf 100617059360903) (lf 136354475212896) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241738765) (lf 129755190755364) (lf 6241738765) (lf 6241738765)) (node (lf 16040943787) (lf 909801896485978120) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 1098987168514752548) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155659) (lf 3408207) (lf 1044949469739221028) (lf 155659)) (node (lf 1035923583082487942) (lf 7084369475098456277038) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7315628113) (lf 134155384815652) (lf 7315628113) (lf 7315628113)) (node (lf 1941613) (lf 1062924286098276360) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 85771570872336) (lf 936856480001851440) (lf 11476885643)) (node (lf 62125695639569) (lf 123159932829786) (lf 62125695639569) (lf 62125695639569)) (node (lf 133605361344659) (lf 1004410480989077554) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 882782497342357516) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 131951865233436) (lf 8707746009480191049784) (lf 14161240211)) (node (lf 3825655849) (lf 105012488011784) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357895706) (lf 1062972120760156228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 801722100888240148) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386137229) (lf 9150666016837537234984) (lf 1099005860212703324) (lf 103914386137229)) (node (lf 516151) (lf 1004400583371014164) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1099005865245966440) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 91262686642212) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 1062940778772693030) (lf 4630618117)) (node (lf 57727649128485) (lf 8855446057362144362542) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858300559) (lf 91265841201190) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 8707709954294892953608) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 116557896908816) (lf 1044949469739221040) (lf 5301985295)) (node (lf 133053122240658) (lf 8043744303011894837332) (lf 133053122240658) (lf 133053122240658)) (node (lf 64327135158293) (lf 882806688410271800) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982748884) (lf 7674674273965792755724) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5838921751) (lf 138548935098396) (lf 9003074058645175894072) (lf 5838921751)) (node (lf 136352328261814) (lf 122604942032908) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718605853) (lf 1098987168514957382) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 7674647256766074994708) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 105565599039546) (lf 1319067) (lf 1319067)) (node (lf 106115624272032) (lf 945860935041040404) (lf 106115624272032) (lf 106115624272032)) (node (lf 7047274535) (lf 6124985639985762959368) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 107756703318052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79187223900077411688054791) (lf 3260777) (lf 9002812842170206535722) (lf 79187223900077411688054791)) (node (lf 1044936279962468488) (lf 9298167921729048674362) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465169) (lf 1062942977796333610) (lf 5436465169) (lf 5436465169)) (node (lf 62129722499121) (lf 9003074032256896827400) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26940249612301) (lf 8855256889685120040976) (lf 9002839868166017318962) (lf 26940249612301)) (node (lf 3825508373) (lf 9150666047623862812768) (lf 3825508373) (lf 3825508373)) (node (lf 117112082825364) (lf 1099000916973879352) (lf 117112082825364) (lf 117112082825364)) (node (lf 66528306077753) (lf 9002893890470824935436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 1376296) (lf 8707908141265799938108) (lf 3959660571)) (node (lf 102816351084699) (lf 1004411577950584844) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 1098989367538212938) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 7305757411287486660628) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 1687630) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 105014769303588) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040680) (lf 801715503818375176) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424567) (lf 1062947375842476068) (lf 3424567) (lf 3424567)))) (node (node (node (lf 756683911430455428) (lf 3252619) (lf 891813885987192880) (lf 756683911430455428)) (node (lf 96218744414351) (lf 117661569302606) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080987069898670224) (lf 114362027737136) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132506990739664) (lf 76969035464716) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 7674566190327676371080) (lf 8265105194513416765456) (lf 1044932977064902706) (lf 7674566190327676371080)) (node (lf 135802102669491) (lf 801715506838388744) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 891820484734795844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 9003056020057410568204) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 8265006128515753967656) (lf 8560226107782356140102) (lf 33537050976269)) (node (lf 4362575901) (lf 1062972117002059788) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 1062964968028889170) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 9002902902068126203924) (lf 3350935) (lf 3350935))) (node (node (lf 1315106069458231300) (lf 131955623329876) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 128656686538890) (lf 111057050353700) (lf 128656686538890) (lf 128656686538890)) (node (lf 1117024664621449384) (lf 8560036922513145774088) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178821) (lf 1062952873400696868) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 129749620588580) (lf 1204357)) (node (lf 26940786663461) (lf 7600923345159537033262) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241689613) (lf 860288695038050342) (lf 6241689613) (lf 6241689613)) (node (lf 13429788193594314408036) (lf 801715506637062152) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1946296333) (lf 6420223621556246741008) (lf 1062957271447273520) (lf 1946296333)) (node (lf 11216124826914795094032) (lf 131956428636256) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1089990970819895442) (lf 936846585403932722) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 112434676557187077582389332) (lf 945832893065068556) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 237589) (lf 7084387479601361141788) (lf 909828285973217336) (lf 237589)) (node (lf 8120705081) (lf 1044909887320743944) (lf 8120705081) (lf 8120705081)) (node (lf 999919527894007962) (lf 1004413780866187334) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067245805) (lf 891794094777827348) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 846764701413228684) (lf 1425454) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564855) (lf 882810540257738772) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 1099008066416705644) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 909818389160312868) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 7674674288259443916838) (lf 9463472261)) (node (lf 31339370061833) (lf 7822284278442500816950) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717255) (lf 1062972118746890278) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 8560172030501967134728) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 131951059927056) (lf 1062964968028782640) (lf 13892722831)) (node (lf 3825623077) (lf 9150593983432754987092) (lf 3825623077) (lf 3825623077)) (node (lf 7852433477) (lf 1004411580903374904) (lf 7852433477) (lf 7852433477)) (node (lf 16712130803) (lf 9002839847275296391180) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 8855392004271011168284) (lf 9002893916859104002108) (lf 14429642887)) (node (lf 1531963) (lf 105012756086796) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 945866978798223434) (lf 8389402717) (lf 8389402717)) (node (lf 2056439) (lf 9002812830075578630164) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 131953878499386) (lf 1826977) (lf 1826977)) (node (lf 15302557893) (lf 81370236551188) (lf 15302557893) (lf 15302557893)) (node (lf 16577798375) (lf 6789068426640514777096) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 6174408740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 8560226092389193351210) (lf 13355786375)) (node (lf 1342130966965346314) (lf 119859653066816) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 6510223377) (lf 105015306240048) (lf 6510223377) (lf 6510223377)) (node (lf 111225344864161882050265136) (lf 6567707499954620760076) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 82209907429028706310520840) (lf 7896071233846752313360) (lf 846774592655032370) (lf 82209907429028706310520840)) (node (lf 7852236837) (lf 860268901815189512) (lf 7852236837) (lf 7852236837)) (node (lf 134154714382484) (lf 1004411581171810364) (lf 134154714382484) (lf 134154714382484)) (node (lf 136905775554793) (lf 8560199054298754662412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107389979) (lf 123156577386536) (lf 8560199085085080240196) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 936825694683004940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 114355585384528) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 846758099980615700) (lf 8658034785) (lf 8658034785))) (node (node (lf 532513) (lf 1835104) (lf 532513) (lf 532513)) (node (lf 126458200121478) (lf 14965669924) (lf 126458200121478) (lf 126458200121478)) (node (lf 136905372803303) (lf 909801896485879816) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359035) (lf 891813885987192868) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92368641532038) (lf 3473785) (lf 1044936275599491120) (lf 92368641532038)) (node (lf 855780147877691534) (lf 136353267253326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512453668972429395) (lf 12818546736) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7718199347) (lf 882782497342259212) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155217544) (lf 9150593946049359642640) (lf 7231970454783723536440) (lf 936836693155217544)) (node (lf 135801968418983) (lf 860290892048072712) (lf 135801968418983) (lf 135801968418983)) (node (lf 794711) (lf 1004413780731969604) (lf 794711) (lf 794711)) (node (lf 16980598971) (lf 846758097832935444) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 113260972589096) (lf 8560226109981379395658) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 105013292859412) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 127556167467100) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 9002920916466635718676) (lf 3293449) (lf 3293449))) (node (node (lf 10847144907794660253702) (lf 131955757547606) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6241787979) (lf 115455096930340) (lf 6241787979) (lf 6241787979)) (node (lf 8255266859) (lf 8560054936911655288840) (lf 8255266859) (lf 8255266859)) (node (lf 3342661) (lf 107758314094628) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 80273610948740) (lf 3293523) (lf 1099008059235991588) (lf 80273610948740)) (node (lf 31339370061863) (lf 8855301942174068244526) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 882810541465698342) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 7231952413996934955016) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 8855193839290336739344) (lf 1062958370958917680) (lf 702640716170477700)) (node (lf 3959840787) (lf 138555109113976) (lf 3959840787) (lf 3959840787)) (node (lf 5704933445) (lf 1044940128856637490) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028069) (lf 1098955282677366796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117108525670547) (lf 8265006121918684200988) (lf 8560226100085774745656) (lf 117108525670547)) (node (lf 8120705081) (lf 1062972116733624328) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817045) (lf 1004418178912763974) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105000128748) (lf 81370034864148) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 270351) (lf 131953073193006) (lf 270351) (lf 270351)) (node (lf 96716463925156082222497824) (lf 891794096455729172) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638241477) (lf 6567671468958578475016) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 1062940778772611108) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 8560172046994641551398) (lf 13221601413)) (node (lf 89464347826477860678582280) (lf 116560447045686) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8781650092566125297862) (lf 122606955397162) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 8560226073697495678984) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 7084333429808762830864) (lf 134148203970608) (lf 13892706439)) (node (lf 4094058517) (lf 9150566962934502342742) (lf 4094058517) (lf 4094058517)) (node (lf 51132995510293) (lf 105015709237304) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 8707709956493916209164) (lf 16577880279) (lf 16577880279))) (node (node (lf 270357) (lf 8265105201110486532124) (lf 8707773033276978577468) (lf 270357)) (node (lf 94905178124558541550665770) (lf 1004400582834143244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820701) (lf 122609103241290) (lf 6241820701) (lf 6241820701)) (node (lf 2023663) (lf 7453313349478921994260) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 113262583201856) (lf 1826971) (lf 1826971)) (node (lf 125358554259588) (lf 1044957719029415956) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040911015) (lf 7748299118475156291592) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 828760191729549348) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 882803388063301680) (lf 13355901063)) (node (lf 128655344124075) (lf 138551351017536) (lf 128655344124075) (lf 128655344124075)) (node (lf 132506252353743) (lf 107758515421232) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 7305577262904345001996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 116557896908816) (lf 891810588928819250) (lf 79724190736521)) (node (lf 11363716799950966112276) (lf 74773166325768) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 5839052823) (lf 105015977672764) (lf 5839052823) (lf 5839052823)) (node (lf 136905708437736) (lf 8560226075896518934540) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14698127515) (lf 7084333443002902364200) (lf 8707800059272789360708) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 105012756447244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321697) (lf 1062972121565462608) (lf 6510321697) (lf 6510321697)) (node (lf 8657838145) (lf 7453367392674450538516) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 116562057658446) (lf 6510092321) (lf 6510092321)) (node (lf 7181295691) (lf 105015977410596) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388457) (lf 1062924286098178056) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 1044936275599491108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033271307) (lf 3391869) (lf 891816085010481200) (lf 5033271307)) (node (lf 35737416622121) (lf 131955623329876) (lf 35737416622121) (lf 35737416622121)) (node (lf 12470512453668972421138) (lf 127550328922160) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16443662547) (lf 1062926485121433612) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 9297915703657241051164) (lf 846777891189915704) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 891817738707189768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991317) (lf 1004418178778546244) (lf 991317) (lf 991317)) (node (lf 16846250171) (lf 936830091722522644) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 131952670539816) (lf 9003056054142271029322) (lf 85837127663780156267462668)) (node (lf 105565801365660) (lf 747678908379611156) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990887) (lf 129749620613212) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 8707809040083765051412) (lf 3408145) (lf 3408145))) (node (node (lf 127005338443943) (lf 136354072559706) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315480645) (lf 14966030372) (lf 7315480645) (lf 7315480645)) (node (lf 15906726091) (lf 846751500763267080) (lf 15906726091) (lf 15906726091)) (node (lf 3260743) (lf 909835981346619428) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 2483101701) (lf 3277145) (lf 882796790993518630) (lf 2483101701)) (node (lf 57728185999399) (lf 8855392014166615818286) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 1004413778718703654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554573168868) (lf 8560117987306438590472) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 85771370446980) (lf 102264245534736) (lf 1062960569982206000) (lf 85771370446980)) (node (lf 133603213631667) (lf 8855401038958056620110) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 1098983324385181746) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 9002812825677532119052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 116558232961156) (lf 117658213859356) (lf 9002956965054864048184) (lf 116558232961156)) (node (lf 136901614297257) (lf 666609717040283660) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605909) (lf 1062958376529264710) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104597409980) (lf 6936777493816350752788) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 778267) (lf 1490998) (lf 778267) (lf 778267)) (node (lf 106115557171361) (lf 1004413777510744084) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008067021611204) (lf 8559919828922833928200) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3260709) (lf 1062942977795899428) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 8707800042780114944038) (lf 2617319431)) (node (lf 128105521160329) (lf 8265105215404137693238) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092016033906830) (lf 1004410480452206634) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1044909887320719368) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854093) (lf 8855220860888101011472) (lf 6936804531906789441586) (lf 26939175854093)) (node (lf 7852154901) (lf 9298167937122211463254) (lf 7852154901) (lf 7852154901)) (node (lf 117112149942421) (lf 1062954527768805432) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 7748515293456293724172) (lf 16577650871) (lf 16577650871))) (node (node (lf 270345) (lf 95668786282536) (lf 9002947960054632546364) (lf 270345)) (node (lf 138001394393267) (lf 882810539720867852) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 1062960575552520266) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 8560117993903508357140) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 123158187999296) (lf 1826959) (lf 1826959)) (node (lf 1468220762757849094) (lf 1098983322371915796) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9076870068535266164902) (lf 9002677715489687502856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326257) (lf 909824986230177828) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2751602697) (lf 3195253) (lf 1062947375842476080) (lf 2751602697)) (node (lf 1433647) (lf 9150548936441364922432) (lf 1433647) (lf 1433647)) (node (lf 131956429430990) (lf 122608834625584) (lf 131956429430990) (lf 131956429430990)) (node (lf 1085498367919587536) (lf 8707529812508821061644) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114908697043081) (lf 131951059927056) (lf 936846585202606130) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 105012487651336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 1062954528037240892) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905574121656) (lf 1044912086343974924) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14698111115) (lf 7084369471799921393704) (lf 1044942872669552708) (lf 14698111115)) (node (lf 68723839311931) (lf 1044912086343999500) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709957996704) (lf 122609640112210) (lf 123709957996704) (lf 123709957996704)) (node (lf 3219847) (lf 9002893894868871446548) (lf 3219847) (lf 3219847))) (node (node (lf 12953329809) (lf 131955220676686) (lf 12953329809) (lf 12953329809)) (node (lf 129206509461643) (lf 108864469516324) (lf 129206509461643) (lf 129206509461643)) (node (lf 9150666052579048063144) (lf 6789149491433807593480) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473729) (lf 909830483788398628) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11476770955) (lf 3383707) (lf 1044938474622779440) (lf 11476770955)) (node (lf 62126769446959) (lf 123159664394326) (lf 62126769446959) (lf 62126769446959)) (node (lf 133605361361107) (lf 860288695843356722) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 9002776796880513089548) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 1277980) (lf 7674728341350577111096) (lf 14161191059)) (node (lf 466999) (lf 1004413776705437704) (lf 466999) (lf 466999)) (node (lf 51133398278219) (lf 1044942872669577284) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558077) (lf 6936723450620822208532) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 103914386186381) (lf 8855392010868080934952) (lf 8707908152260916215888) (lf 103914386186381)) (node (lf 138551150198940) (lf 81370236190740) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 134155384815708) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 1098959680724238356) (lf 3522833) (lf 3522833))) (node (node (lf 127005875364007) (lf 138553498501216) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315480589) (lf 129749620613156) (lf 7315480589) (lf 7315480589)) (node (lf 16846250187) (lf 936823494652854280) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 936859778536783908) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p36918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb2980c03902351f1e43687c6a5ff01440e052fd8c5e1982431c7ed10c54bee0ed83a4a5f316ec2d986d8a5ef166c1db52f58c22184c2bd52f382be0472978c74304da0702977c0590b7a0f42976c0b50162005a975cf1720fa059c74852e9893212cc2578f58860f0c1c18a830312c128b6376871a860f28b41838964a5cf0e4405681228f231f943c852e58dde0d421dac03307694b8e2d985e2a5c318ac314857a90d721b4435495f86320c5c184895ea5bf01340188066a5bb3d7c24d915ca5b71cbc38b52d78d064b5a96cd0911e36129485852d78212123296ac05f11c128ce301857a86a70e341a947b58fae1ed24b1ca33062a0c0c4b14a3392d60c1c51952d381fe123a968d2c925994b3e0098066a59b013410452cb8a96153424452c98b7616dc3a152c781fe1232962c6ef06a54b0e424876f90521dba960c5b304094afe2b681f10ece20fa1aac38d06a94af61c686ef06a94aee0aa818ea573180c045825aa56f1d14344870884eb0e4413a52b58716076c1d052b38b061722958c271255f18dc319857a849f01d412752ad939613c44e952a989e213bc54852a7a54e4aa476083f71dc14aa695392a907ea3b12955c58307554aa61fd92a79da23b342068ebaa54b102420283f322994a8e39786dca5430e3433a867906ad4a7e1fe83f922c14a7603c824ea5371a8433b84c68fdb20a43f652998b321c5434f46fb8aea15dc37d51bf8b7a46fa94bc11502e54a562c985b324c910ee2a48459015e10ea949c1e307494a4605680eaa51f0dd41d2528d8e960e62945c5410ea6114c2ac528983be0e92943c7af0f314a169328742a507153c2a683d0a503078492f527f8da61d0a93ec079049903be30689fe81d303bc0d580e8916f09ec14288b68abf15240f1855e81cf02bc073527b844a08647c6501f9f4e084c80f52798af61a4430a52778212124216fc38705bd49d63b687e8a48f0e0c923527380a602e41e8527181020f92937c15702a60f92936c54d0c3e005c0a881c0a4d71f643dbc87f0f6d49a60d681bd01cd499e416878b90f21e2a932c6eb24c71ba42bd526183be497e05680eca4bb3eb481082131bfd02862fd863a813b027400680a0a4b702041f35259a1520fdc84c43a787160c741d35253a4b2455c929914aa4b349641fc83f71db149668b884111d95495e2ff83e30de215ea92ac38b074d494e1ff83f71d7947762a780b923b938ae04083e888ff1bc423f85109b3b38ac71c84111b3949469289157081e3b62928c40d08263af2927ced522f610448a9524d8b2617dc30c524b8a82075c923855924931f84419c8351065491e0eb839ca48b00d48f080168dcf1b9c0a78338a4870e3437b92418c521d0a2aec5490ab948fe2a5838d0df21d0a91ec039076548ee34c871aa473078c1d352378d0604241535235815a077c07241938ce615ec35886a2832306440d38192a46716ac02283c2a463084c917c1e7245b01843cd876d90e61db2915c0df00d548a63178662a44f00d408d522581be0262911c0fd244300d490fc1870235487623584c4a4371bbc3a15219845a079a90bc75b0fcd485611381e6a42715bc1e65211812e05ec0c081c0a41f0d040e0484d90ce2132906c18501ba025a905c02f23fd482635f813105ed481e31e8462a40b00440068068a40700341d95201802200348ffc0df00d147f632b8742a3f71a0437c82a8a3f31afc09884e2a3ef1b3c3a151f5806e0eca8f9c62d0cc547c60d581a904ea1cdc17c41238c5e09d208ec6ed0a2101c6091800f023901be038800b00dd47be2a4855ea3db16cc11d91eb85d247a602a8208a3cf478408d51e58c06022c1f351e38dee0d428f0c0fb01f207028efc59b0765477631c843aa3b70e4413951d98a9e18e421f47ab8a9e10ea3b3c7670f551ff63d487f990521fe23f8c8710ff91d6e3ad87f0a3af00048eac5a703dd474e3f8887110811ebe43887ae902b0fec84547618ec22052421c5a507811d7e3af8842a3a317242b4868e8fe71d7c3f951cf8d8a3a5a3d3c8730f4d472e2ce91caa39b165c1d951cb89860ed2137c39104dd1ec63d388730f611e9643887a4a393169c2e4477b90aa1dea30fc12b025e005a30dc61f0ae2186a8e3c12d0252005a8e2c54b015e02ac00b84810a22143c2ff83e6874b0e2c1d251c38dda055c28851c18cc6164c33251bf80b208228dec36f03b60e921cdc383073546ee07e82a68d4f018c03280168d431a9c2b986a0a3730c4c18682ff146546de3258647224946d607e91b38cf20a9a8d8c1a90362063a8d7c15302ae0fa28d6d1ad2226104487e51ad87fe0fe488351ab882244a28d4c1ab0366063a891d123059e3f528d2c2e3064d46868d291a92341465e8cb91ab055a0b047e051aba19a0abc7f04e9b9d3639b415e8eb8a35346a47f482af21a146968d282c5055a0b047e451a3a3460b141608fb4a3530acc1648fb8a34f3e9415e9054a34346848d2d1a505720b3c7db51a59fb60ad486351a39f460b3c83951a19f9642fc15e90f8a33f467c323864120fd467e840864b228d46768cc919b951e113c46f5199889a11145355197a1823f4c15a90f2a32b014402a81c0a32700dc1db5191806a04828c7c49709523dd2011c023231e006c00f8e48a31f008c6d280251b21008e00e80230052364a8c6c1d70731) (ReplayFast.packedGroup 6 0x1e243c287650182050a9eed3dd02b60a8a9f6c5990d3d4f8e01f81f0a5634f8c54a92b113854fae23193c98c724f229eed23727ba0a92958d2b10c1a0dbc94986fd13fa14bc30d9142a7d3180412d52b18c1a4ac4297931113f94ac62ae89b113fa1b9495853e3a7c622c29f3c10f038a05ca9f2c1cb089a4dca9f1ca010dfa027430d89090c1a023c29d8ee0a7c31b8c38553df857a38229eec6810a214f6e01880689013202441853d982a2045c0c553d781fa0a8a9eac13109c94f4e1408998a7a30b7c3e6872ca79f1244266534d8e924d329e6c27503ea07f419453cba5da09d29e4c0b904e94f1e009811aa78b06cc3d553c3863649529e0c7910e114efe3af856ca77707cc138826f0e6e4eea9dec1f304ea4eee0dc82f8a77311e48fc531781724c5a9dbc75f0fd14ed60458258a76700dc97b538b871a4e2a9d8c03124f2005a9d7c1b301d94eb601983b0a75703f408f5259a4b2421a9bbd377083d0e6e1cd817527531e3c3f053a7814a03429d2d35f07554e8e306937ca74306ac8f7415382a2054c353539f812a49b29cec15102a6005a9cdc15525794e660a8811703194e5e397871ca72b3a4474383f51d154e4e1fc908ea7231adc3a1538f87aa4e36313841ea7171bcc1a993898cfa1d0a9c3c75f0f354e160278068a7074e0c20783fd21094e0e84583f921354e0637b8354a6ff1afc91f537d81461894927537b813a3a129bcc36b0e960e6a9bbd31b01a14dd6051827d01a14dce29987490ab14dc63988354a6df17e412b53678c5e02b4332936701d94db62ce83b6a6d70e6c3859369907e1f6a9b3c23d02454ac63a992b103a94d9601b83b0a6c709bc13a863304b54d860f1855ca6bf1e8c3f7535da38e0be29adc4410ab54d660f991b8a6af15cc153535384fa028c9a95355806a02629a9c39b2672034299ec6f302b20a841ab533b87ce494a43ec62504fe4cec42c86508a0f18343a3853b02921b8c1ea870b267a141a3c8c79110f94d4605780eca69f0134103534da56215629a5c5b3040d4d262cd83aea68f07748f7534582ae144a9a1c5bd079d4d060a48527267f1b8c283533d8fae21ea390c715099d19560b086f90a25193e32a87210c9d4cee0e4875507354ce63be87e0a66f02b48ed53358eae0e6a999c69d0e2d4cc60569318a49349242ac532f909e194a996d08b080a3a42995c081013d4ca62018e86a64f05d4933855890b31f8c42c532583c21572991c1e123dd1e1e3c387e0a643187497e531fa4f201aa98ec83310ad4c6e4028774a63318bc8ed53178c72476a98ac62704c54c4e2d992cca5b34ba496c52f38b2e0eba978c7610fd54b761fc8feca5631c2c94fc83f10594a361108fb0a4730e2c91c527d8f6a1e5293dc1db24a949e6024804b038149463b187929077069441d524f81a219443bf8858a49718b421e52418022019a918c62d0cbd48ae05280d2a42b3e9c2c68fb4a42302c4137520d8c5e09c28f8c7cf0671474608486830551471605491c4a31b0e44978501f806a48424b1c59924f1257e2c091d0916f0e449584885803e48c2441d2e925b9220693d901e90ff0e0c9254879a4a2493a43bc3ff253d21ce01092aa90e31bac920486792be258a430c287116d216e1c1928c90ab17c493e4853835a47c241ac02f241920a6017922a904b161490a439d87060e722acc5410ab10b861c382e084c70e2413142dd870e0b7219bc385066d09961c482648fcb0e0c8c6439987060e621cbc383072d141e2a18506883f151c20f47e38fca1f8a3eac7e50fa91f363f287cc8eff1f943bf41a5906a06923c7c8350f1d202e41a880a8faf20d4412477d906a1df23c3c8350f0d00263eb80088f7f1f5c3df47a38fae1e8a3b8c7d70ee11d8e4148762904320a441048179052205a023c855008d213e42a885290132154404483f90f221da411c8791045200e43c88028fa321e43e8476590fe1d92402c87f10091f3e43f87ce8f8721fc3e1483d909e2182413c84f104d207e427881e901f219c40747ff90ce1ffa3ddc8670f752076439881c8f7321cc3dc479790e21e5a3acc8710eb1204643888108e5b2214396483b91061cb241cc8810e5919c642d86708adb20ec2b64797907215b23cac83f0ad91e4e41e856c834b1e5c0d247698f2a06923b2c7930349011e3b4804680131d9400447638ec600223aec75d00111d663ac800886730e1419c44218a8e10828c7c4b1231d4b962a592f2a58b0e34972411d8a960472945c38d258907560ea928aa48f1d5c923529d8be24a72948c1df252149de3419276a62307742ae5213809e484a373c3850dcd11fe2a5847e82470e4409151e3871a478a138c39104e110fe2a7843e8a1b152c28644398a9e10e221bc54f086d10f62a7843c85eb0e3c17a42f9871e0be217dc38f05f50d5e1c6835686a30e341a8434f871a0d3a273c54d09cd13962a684e489c7153427142f7871e0bda8dec38d2379137e2a684de89c3153427043a387160e8a1d0c38b074114562a585148a23152c288450f8a96143a289c54b0a25156e2a4855aa51f076c94751f98a9a47e2904c38f24114c3e01b91cca39700e48e5530d8b2a1a7a985c62f0cc921b60768051040d1e16436878484e7080c10485b704e54c2607f8120a60f09bc05a80ad00cd4c1601583aaa60715dc34f47ad90da)) (q (ReplayFast.packedGroup 6 0x324a345c02d1b02522434382bd059231fc6448c97147a083462788250f421e6c3f6875f07561a2ca334a3d871e0e2ca2b46c795ba3604a4e86c7147a2fe2363cd8129124ddc5ef8bfd17a219b43638a9515a94dde6c09489071e0e4415e802d19124ddc64d549d97b22bc615e8c82952b16941fb8be529322f1c2f6949d0f251b1e343873f0e76511c11c866117962f5436c86430d8e2a5256ecadd15e252241c783911626316c6c08bd1193600b49bbd377040608340f3820d0b4a1e6c3af85c70c86313a9bbc02d009a2b9411693769b030e341c7839119cb0a941518577197f004c1054b13871a0e3c5894c5b871a0e3c6848bc319052c4e6448bc31a492bc61c6838f1b0e2f0c64b4add95ba2bc467e4b0780fe097257bc00b01352bc66c0840d1add2b7656e94a115ee2bc4a238239055e329257bcaf71626511c11c82af197d2bde57b820d288e10345834af7805a2bdc0f3879b0ebe171c321840d18dd2bdea44838f072216842d2820b009a2bda56ecadd045a528256ed48915ba33945ef8d1f005a52240f387a10f361fb43af83ab2946190c62d54a389ee173256ecadd29432f64a4fcbfd081a2fcaa4ec0210b4a01043fc87ed078613ac1d54add8b4a010400f8adca6bf007c9af5377880610441fb81e70b4a01043cc87a10f361d6c3b7875f108601842e381cd014a190c31f9376a9330e341c893bf8c06022c12e4b958c86171a586c38f07161fa43af85c906261b0c1938cc495bb079c3cc879b0eb61d7c1e18a4589e2172214dcb29172a15f42cb859d0b360e441c7856f040a082c026838d0ae200442b98013055600f400583b1071a0e4412e820d29120a6c58c8b1315ee2c3456e8ae50bda1694362866d277e172214dd4890e7606ec272820d293a0a6c52285a50d8a300c6c58c7b003e190c4128d61a70e171a522cbf91b0e28f615e8c9685371cec36b838d071e2a0c5228a3d09a60a6c6b084bf02762eca14dc38d072209742d285c910821d6c421841707ce526464f8d8b18920a6c2f68796a93352645f68be517fa2f4425f83fb057e2eb2a4cc38f0716050415e9498a93b2f7c64482bd1a49526e00783b6a9330c9c63f52698aea0f9a5cacb2924d22e541d9549789f22acaa4ac38d071e2f0aa49c3c308e652463b087f6958716042e48847107a1a3c2978523158523be2778ac291cf13c427c88e691d723ac27788eea91f030c917548d83ce1e6c3af946d0b91481e36e91b897430c8c65d4b95a9120e341c783910016003c00c80390066080c105820d0aee16842d982ab17422e545ef82bb19112e86a468bb317422b3c5b785850082079c3cc87a10f361d6c3b7875f078201842e38417017a481aa46c38d071e0aac09d8ad505762b92a45c7990eb6210a934c441037a1cfca44843d035a0ecc019803724d247bc9fad3f514d6111c46e5489871e0e44a43c5bd00b2082aa42d4850d961b246c3548599761b1466254838aea5206008820aa8ff17dc715547d8b2e48f2a3dc06928f3004404c547788464792a3ac5a5077951ce02783cea8df0e341c781090d060aaaa2cc5f70c2951262cb9454a6df21343074c3188b603b2612c38d072251ba60bc38d07224dba609c3311365303e0c3837698170e341c58378978719e41524b2996522f0a5bac71706f12ca6a2c8c0b05760ad415e8b75182630c46078b29071a0e2ca2480709653061c6128b29081e472c60b4c0fa8b2302c1578c0f28e30e3c1c58326a8df01fc12a546d8d860c9aa35c5a500820f0aa34c73b0db9519e2d292b2a8cb16c41e754638cde03dc23954618062517e260945d81fe047aa2dc73b0db551661c6838f054a4f5c33c8b7505a630c2a2bd44b0649515601983b2a8a71c541bc54518b2e0ed2a27c67725a551361c7838b0645512e39d86d6a8931a641bd5447871e0e44a22c04d0405492e22d924aa8870da442d54418f861f629afd35f03cd50fe2bb83cd090a139aa1ec5db0cc14e2634093888e171b94385543b9e72446c1698fd2a87316748fa54378d2a1a74957543583c211748f75433836214529c6c0a7271950c639b8660a85f058437c8510a85b1a6436d542b815202ac00b5339a6720e72a14c6bd05f51ab623191ee824f1ab409382e0a84f077ca12c32124a9508e8de9362a8430d944d74e43a172390c1129012a83f08a47d8541d8b220eaa94fd29f0e19506ea0d941d1fae0894837541d846608b47d1541b9bea387c1138dc8a833187c272524580fe4912077c0ef13f52ac629385211561462e18481250d520b82893d127224a1b248c551278d8a1b2c8934aa989e213dc55452a9a55229faa0bc4ef12e545d609884e6a29b15d412d4107a54e21dc8a6841122e9040e08381030381505629785310a3224eaa09c03300d9504623c84dea81f10fc22f4a7989ea29e2a06c00b0022027aa05c1cf06d21d2c1868398a8131d2c371852326d5501e1c68155038150160aa8354a8071bcc37b91c10af5500631c80b90879218e431868ea7ff060c8f053fda7ae46829fdc7d10fb54fe603f93f78bf209629cdc37327354cd60eb9334a7eb110c22788d4954b11342218aa4a7e7055494553f189861a8a9f7c6790d45179e3db87d9073917962f2856f0bcd1e26017809682df11e427140c1828e0e140e380c102de02fc06187698ed21e140a140c18f1a) (q (ReplayFast.packedGroup 6 0xcec7c24d6b8bda093a662ccc50cd635aa6cdc2e30411361e2d393e29ad70b4c16882cb054e0aa473b8e6d1cd60b64171833b1cc639942d38221007e17b495f4cc5857e0b4c7344c5b98b604ec6d14c938b4a1722646c45907991e9e3d381e698b7316c09d8e4698b715cc2be8019001e04ec6ec82bb059a38547148c8d055237ac197833b042a316c6f84c8d858e0a9c1718e2298930b8c1534bf38ae615bc007800b17e63e0477c8c4909a20f3c2698f62989331245384c5b8bda079c943824e989311ac8fc82bd054e3caa601c13b1b3d2fce09d8e4505a637525f6c49b09323e025e8c08901160d525e3c6bf22e92ee62b8856f08460f345d6c01107cd2e6e012801f1b35048601a81211707005404f4b338b2200b459982af16722d5c2548b83171f4e945c6c591005a079a5c1c38f071608341914b6f841e079a3d3c7a70f3528d6016941c85330a5414c868b19060aec5c7429985320a543458a34963b0fdc5b1439b83920e6a51acb1d146a2e0c1698c9e963b28d415e82bb177d28d651a8b1d07ea2eb258ec3f705760e341c59453193528d651a8c8d05762e6a58cc38d0716514a51acb19146a2ee415d8c9a946b1c5451a4b19963210345d64b0781ee2c1a58cc2bb081a324a583c66f08e90a6614a868b0532320415d8b8c948f16643524299852a1a2c14c4a358b3228ae2fb861c85330b3415a8b82852b1a2c5e88b1d052a2dbc15b8bd6852b1a2c5918b19163a2f5c5ea8bd10e6a0e3c1c5829506c60cc4149835b178e28d4583871c852b2f645eb82b91806312414a81ad053213045f68bf30aba03dc5ec8139071a0e3c1c58323064e083436186d50d322fe42d392b31082204423a85230a32291a14cc38d13550a561c6838f0cde0a5414c8bed098228ac624c4a917e52f963a8839c963b1a2c5e88bd916460e341c58b1d181e2dba58ec38d07160afc60183790e2a527a58ccbd1164604f45b7838d07160ab46078bd68d171a2c591946f071a0e3c1c593d7054a19e458c837917da2f645b784a50e6a0e343a0838b06ee470c5f984cd0e2e51fc5f284ff13c52c666018b6f05a22f5a567c7a503dd1a2e148868b0b22163c62d468b8d162c645678d450d162c641698b1c9767004404d4ba7805e51ea5c4c00f16d3005404c4b19871a0e3c151897d801e005404d468b9a8a25f417e8b19292a1a2c5df4b19858e25f693a8d4518924d7c4be8b1d05a62b3ea4a8b6892fb2b3c4be82d3292a02f4a3781391ad62c64252937692fb2b3c1c6838f01be25f41698bc3198925f6a37949512fa0b4c6c3497d837606b439d823f09c6132c8f784b112f725ec277897c959f51bc5d98ba7171252545df84a328ae2b3c11f84cb12e1515ea378ba7292a2efc25180bd02724dde01f8ca498ff164c63f535f8272083c106838f07160c8c6284d45871a0e3c9eb4c49871a0e3c9eb927528de31245d38497005a0eac3f787a3104a2df2624d275005a04e42d3946f071a0e3c1c882d305460a9407880150cd215e433c825d16d231246b584a51a8a209463d4d458f3220443cb84750bda17c427e8d8b28fe351293ac291071a0e3c9eb8c5b1a4b0b4c5c74b07871a0e442fc8b069923018496185c69913192c2e34b298b4a171a572c67709191a2e16482d317110a6e261811e82732ca41c7839105361a2c960823d1912324409c8d2515ca00b40108ad495cb0e3c1c885b30416004c0058ae5180646d45e89275055a2f5a93ac11b030e2c8c2078bf295cb0e3c1c885b30416004c01e800b2582083411e859105820abc6c08c8115ca313c08d8187291e2cca6bdc187013d349609c8c9119120e3c5ec8d09236a0abc6414cfd8af2097209ccc8902720b1c1578d81170504e61c78391258208f409c4c9199120e3c1c892c1047a324467e413995aa04e45b74cfd828204f45674c91991232441648bd899230e3c1c885b30416004c008803d00164b04106823d1922163467e8ca5017a026c1648bcb01862c8a67ec2c915a9335e2fb8cd38b26197430c4ca580420eac93a80609923124c08f4c89871e0e44960823b194a0e3c1c892c104762f54016820d0b22079c3d087ed075612a465b4c7f8cba1772605c5f124fa4a725efc5750c392c4e1c6838f0722095ca4182548d170a6c3458b130b0a160c5ec4b1399fa16445fc468b85361a2c5944b0d927e09f44a24aef8aea1852363c5f724b51a2e34586c695bb185454ac5790d3d1a2e1c6838b1b021a2c5ec8c83293a0ad4684945319911a2e6c0838f07161a2c5e88add17aa2c3456a8021152a300c33682b917ae302c37e8bf3096a0eac3f5883d28da1a3a54ac68b1b022f4456e8bd5071a0e2c5778b6f056e2a52577d48917be2c3456a804100422fe42d281bb0e7613945f984a907561f9c3ad83c309a62fb456fc67701fe13042464add871a0e2c15982ad18062a56a298bd68d170e341c5868b152a0ad41578add15be1664589837915dd2e860058013023d2bbe0168ca3161a2bbc9af83ab0926125c352867719a52c4e01687151946335c25483ab26be2bbc586c239288d2b7e56e802d291234946c385a5161a0eac2548d7a95bb0834a23820d071e0e2c5d08227045a2b7a54acd812912327c5898c97152a0834116944715c92a5601681e70b321e843cd87ed0ebe0eaca3384930d861a8c33b8c91093a) (ReplayFast.packedGroup 6 0x4bde01c92f6a74b0ffc6bc53838a9a153c2d385a524eb30a49778d1a9acb3fdc8e58d651ae60ff46b2cd651a6d3fde5d883fd173d35ce1fc8cfa9acb103c6774d018cf22ede07e82a896c30b8c8da48438cf2210a588c54b0a9e49c21dacd73076a34041fa9274876b0ed45b084c3176e04ec5888d3d8b3a5152554c5490a9a13e455443b596c234f468083b523962eda1dacb611a7a34042ce813b076a2c4269ecb611f0a359424b8d3c9b0b01142d583c09a7b15242a68a7194e213bc53a4b6196c234047fb8d3d07ea35ca5b0c54b0a9e4e945b092711a7a4e0c6c283fb1ae54f4606f8460a707153c2a593a516c249c469e859b28aa2c449c18d72a74b4e9469e83fd1ae54e967b18d85082635ca9cac4f915414e0e9c1813b09fe2edc9a18d64a70715242a687390a961b5c9bb88ef156d4dde2a4854d0a9613c4a4b536b809e4a0a9b4c57329354d7e25e8f84a6af15342a78f2c97bf15bc5ef5343897e122a997c54d0a96153c1f283e3002a15e4248531d8a96153c045860307d54b2e33c82a8a57f152c2a783e507c600342b883b6a53b4da438352878a9a152c93b527d86760dda93acff71a793e767ce8558a39320743f45175837e06bc2cd945523ea03927fbc54b0a9e49c47b18b61082236127b2cf6507393e7698e86529ecb4cbc3ef4b318d8615242a684f9255124ce5b0858312662cc47ce8f6507561fbc3d181e7164d3efe13081ee9f3b124c24b848b16a92cc65988b60967b15342a586690cd62d5459bc0ff092124ce590893316da0b4c593493396422d842588b370d8600ac2c183ab0fd21d7c5988932966f2c847ce8b3d253219e459b82bb164d3e7659082cd164d122e2a6854b09153e1633b92ca891703fc2454b31964e089c5984b47968e4bbc5964f65805a2c9a7b1c54b0a9e3d862fb83e29e5b013c1e549338b0615342a79467168e4bbc8e48b2c925724cc28d892a9e4b1be40b083549e1f1d2c371936a9e034e0c9ca4ef59c9a3c441fc8f0c9cd301649a14e65897a0ed25cac6cb043e1722475c2331729239e47388ea9cb301140f74e5780720eb423584c89b8f1aa49e847d18fa20ce26d6cdad057a0afc6d24dad9b5a0b4c6e34e4f8b620f32725c6d70e6e197a6f8c473000a0f0a1d6c3ad075d373e36284fa9b871bb42864d6b8bf2186262dc6bb0af52fce2fb83e697db1a3c30685c48f671b142e244fd8aea081a1ecc60307d10f5e9c381e6875b00dc019803900320034005859d0b360eb42cb83d709360f62268c2331f690f665f683d9093236fa1ecc5710afa15bc1ec87b309a2126477e8f6f045a0f9c0f384170f321d6c7148f670846102c7b944d19f063bec7b6866b045a48641f483e70f321e8427e84170eb620443b78e291eca0f3c21184d11ee211dc062800500c11ece1ff84991f05182e15e8f2c87b3126473043d78ae615c42be856f0032003c006800b08d62fcc3d98c5b07ae397c7248e610cd60f643cc87af0eb620441678e530c1639642f587970b4a395c1e782bd1c9e35ac725929d23f20cbc1554d6b8ae6003c19d91f90555182e1f483e709fa105c2378e2909a20f3c72b43d9845a15f40f343d78ae615c42be856f0c163e0c77d866b045a0f647b283d7198b1e640f343d78b4a1d6c3cb8e2907ae105c1f38f6c87b308b433583cf09a20af479681e707b21e647b68811198a0fa21ecc22d0cd6079c3cc881108de0f643cb85a71e020b2415382e31e81210e19d82a88c1715cc2b8857d0ade102c6b5860b1dfa3bdc4218ef317720ffc77a48438cd60ffc77a83e907ce13f420b8e290fee1d84269846e8c17102c11681e70f321d6c3058f7307fe3dbc1f38423082e38a47b3460b845a079c3cd875f0f3219ac42183ff0c1611ac7b083cf1b5347e41534d9186e60aa2421c66b045a079c3d0876f0f3220443ad83e907ce13f420b847508de001426883cf108601840618f0e9ad715c42be8d6b0f3248642058ef71dd60ffc77a83e907ce108c27e84171de62c1c2d2804110261fcc1e04d6b8ae215bc4088d6b1dfa3bac33580f7160e11cc27e84d107d20f3c77a8ef300ee01043ac4d6b902215c46b58f2f160e0ffc27e83e91edd35ae2be822d03ce1e6c3af840b0cd60af47938d6b1e46182e2d287970c16171a6b5cbb907fe3c92662c4fd08dd316e6de8da51b7e364433585730afa0af416782c91b5a36c46d782a705520b8c197833b1b4e36a42d385ed24fa35aa3d9c5730ae2003c006800b01ea316c33587b305a6375c6c982d11b96331440c87b5057e371c154832f067635ac6e14cc588ea13f41f483ff1b9d1ece2b9857d198a1ecc169866b01ea37ac15f840b0ae23f046f888130fe60ffc7df83e70846105c7de8e298b4a01041e04df188ea13f41f483ff1f7d37ae15f8fc68f6715bc1698df1041a08d411087b31fb2366c7cb47b38cd603d42b985710ade0b449ab82a9044208d47328deb0f66205c239847509a213f41e783e91c5137ae6f582e32835399602083ff1cca0fa41f384fd082e11d4a4888429ccb3f441718f8e9be315bc2be82d30cd603d42b9857105a20b2c15382a91be21fec40c884b08e611d426884fd079e0fa471485a500820f042e383d50f2a182c8024e299ff60ffc7fb4df1865e0b643da87671b0e37ac1718fd91f9635ac19d8f9c9bd70cbc7cb8d6b1f16)))) (q (q (ReplayFast.packedGroup 6 0x103426a4b27855e2de23cfc5a50b4e1e7c0a089328f3f04ec2d285a70ac2170403985eb102e1ccc5bc80fd006a007c3cf8ab7164e1e840f34b27964e1fb4439829b09a91e7e5bc801f0ee62c9c2b085690d8a079c3cf883d07764e0a590c54d0a9e2c825cfc5a50b4e170403985eb0e662de415782c119162eac6674b8785922de25b6cc1d168f08e40268d9a967b1a641c04b278b4a169c59e8b27156d2cf62559382964f124c2d285a71f0a2bec24a93829643322c9778c0c95f715342a78c2325de345a561c54d0a9e2bec9778ada926715342a78caf25de304240bc47515160ed42d385a516f22adc40b82bd1819205e1da854d0a9e4bbc2d282bd19151cce2a6854f168d11d603983b50a9a153c23a85a70b4a2d1c1da84750b4e2a2c2d28ab7164e17ac07e80351266487c39981b706aa4f5c171881692670ed42d385a5156e17e4590807f04b60cec40bc2cf182911d61da8b270b0a17ac07e9287151601cc39e81bf0a9624cc5b68d6d006a51fc6a48ac3186a085408d811f030e124c6bf84ff08ea09d49fc4475a50e35b439981b7189a0d542f882a90cd21e5c3c98799102e079c0018474958700d407e8733036e0b8c5908b9f27ad24ce545873915861b5c2f582e3237615cc9eb80fd250e1ccc0db8b3d06aa24cc0c39191247a1312499c5eb00e624cc5a1803927ae03f419391bd02352cf62f582e327ae03f403981af036e0cec59089331686063c9804b2185c646ec2bc8bc927f12b0e5938b87250e17ac5618a8b1782301a561ca8b0bd601cc1da85490e72152c5aa8b21167a2cb424f82150dae1b145614c0781fa1ccc0db80350236061c1aa871b05522fa62bc85730c392f062f580fd035e06dc2fc93f904ae096419d800d25052c9e2f58a8b00e60ed439e81bf164e301c5bc8bc10bf24fe413a8bc980fe096c19d803501fa06bc39c82e3074a005c0fa86d706492de62a6854f16f12f062a5947f17d22f242f88581250e2fc433580fd0f2e1e54420885d0f6a2f040c3919109261b142e2868f0c7a1bf430d4bc19792152ca3f8be90e6606dc1aa93d705c62f145e7826110a92a2e2f580730a962a2c593947f23962fa45ee83f517ed2ef603f8258970f1cf40df827496e71ce45c34a8b8bd60ed45458b72970f1b7494c4b73a39633ec0168b811abe161424b83ab0fde1e8c4128c72964301cc5ad4a8b876a16142f580730a962c845b9947f170e2a2c677802d093a0eac3f787a30a9651fc4128c64970f152ca3f8b81170e33da5d5c0fd030e4642571c227045a2b8a545c4ff092a15242a6854b14e62a1c53e852f151a13b434c8a8a974b00d439981b701fa340400b807f173f487c1aa4b938ee21fea5c3cd5f07ea34c25c0c4c109152dce4998b429643472c2f54ad385c60a922f5c073164217ac5de8ad31726152ca3f8b9f07ea2ec2569c073164217ac5de883b8b3647d23d9c585044e32222f5cb730bd62e045e08b87076a20ec2c2856d0ebe01cc59087b3174a2b4c1da8b730b0a20ec2a4854f08ca1b1431e85c48f6717ac41d8bc1170e15b43af86410f652e060398b21175615c42ce8b9316f60fdc5cf4b7b8a96153c04083ea8bd717ac2f68b9f263a2dea569c83b01be2b4c4758b80975701cc5908bab23ea2e4a5d5c54b0a9e0fdc9388b9e970f15342a5866b0cda2eac93b8b869ad31cf42a4854f0cc2117a64ec6c50d1d1556153835680e715547b18072812312bc1d54073812201cc2098bf68c1318242e24c37a76e4aca1ddc7010d1d024660080738aaa0ed41dd8c3700e62ef43b98091265e35a23b9c54d0a9e169c2d28d64812302442c2854b0a9e32742f483e2812301d401285850a96153c3b9879903ce3fdc1068215162e30bc01892df017a02440b283e51b1f005408d4c9d8f5e1e5c127866f0cd60cbc64e8d011b1d221601f888480e701cc2098c72a507063c08d4c378aaa4c740398c3687773d8c2aa40738aaa3d8c2aa873d0a92153c3308073177a102c22f8ba480e71cf433083b500e64afc1dd8d79081e341a1ddc411082633ea039d41d0f3200942a6854b0a9e4cbc1f283e300e600442f485752506515c32189ef13ea277c2098d5f0776346aa2bc7a30b0a35e46b48d23081e16946838795098619ac6c75417a82e253aa29c0fd023550760128824a7c7117c67953a588be34b26c2c4191b0948662d3803f044207ba7fbc585243137c62c281e69acb348c9778c2e973317e412d4b798b4e1694477cbc525de2f8a2aac5551fed20ee2a6854f0b4e16945bc92ef1731155e492851d152115564778d6507fa0ed46a485550d8a140a2aac7390dad140e2a4854d0a032a442778a8288db15ac2b38df0877711b41dd875889af160c11685c889ab15342a785a70b4a107660d92ef19d1106e2a4854d0a7e152c2a78a6f15222a2c541841d0836155c2aa85030a02135c26a883aa43b00c411c8d73809a01b2694c4f124652ade2a6854f186a4bbc69448ef9aca15342a58d7f11de357c93b8c95057a2fda477cd371aca01dc6b983b51afe4e9490e83b51afe160439c93431abe1b5c36293830a9215342a5854f1542134c68d92ef26ae30a4585803f04421724420875908da23ba550c54d0a96153c55b83d515414e9624993830002000c013801b19f62c2c9a193571abe346c33584d3292535ce69b93a51ae6) (q (ReplayFast.packedGroup 6 0x1394565c05303812b0e0fc82f8957b08bc11a941e95732a4c27a8a7a956f076405581c0956b0a244da4aa995520aec16990e295533dcc15e8f26954f2a9c15e82bb1ecd2a9e79182d321b12a9655290eb05a63caa552c2bd05763e02550c139042a084465d4a8b96662cfa541d389055125fe2a780af038124d636192a8926724cc20683f7226524ce89583fb225124ae2a085451579245608781131229249e27a84eb15790b5e14982d690ff18c42bd47418e621eaa39cc75710fd17ae03f825a8a071cc438b44ff9296017c453448b829205d220dc1cb02e505d60e581748087122c02185c10b3a472c20d448b883a122c02185490a9a06bc0db854b09fe134c8e5818b0a0614c42928ab28a0715242a6854b126a146449b44ff8916010c9af859d0b822d5427f807289171704021859d26be10748e5848b0bd613fea2a813b1609122e2ce91cb083617ac01b83b71622134ca2a848b02762bfa245c5490a9a152c27f8ab30a5e4ddc55c86991541106e2f59455124d010e2e080430bd62e0454587410b82106c2f5447589a6518a20dc583083a106c2a4854d166211d490e848b10921fb4281802d0756171627a84eb14fd140e56c8bf1092e21ca245c58309aa519c2e285030c862b8c5e744758e72170436e85c11ad21cf42a4854d0a9e170432f84750d962a0c5488aa509a6353223ac73d0b82197c2a68cb5198632cc2698641150111b633b84908087106c495804d0e8211d420e858300560eac3f4875f0a9a152c02186770922003c598806d041a519a09bc04d00d1010e3a08475083a160c01583ab0fd21d7c02184f109a611b4a33404392661d0423a841d0a92153453f858300560eac3f4875f026e1f9c3ad84d5077a0f0c021854d0a9613e42e2862308921d4c2ac882b100a122c20f49338e8211d420e858300560eac3f4875f0fd6207c086854d0a96131c5549467126613ec28c8aa692671074269846c925711d408685490a9a24ac2638a709257152c2a6927702762ba415d8ad8924f04ec5854741924e1d0409d8af48e83249c3a08bdc924f107439e854d0a96170403985eb15162d0c5c08d0719ee134c67d8b1119de13fc62c86610c862ad248ec6790d3d1dce495892c8a0730041168b1688db2fc41138c6c883710742e0846d1836140c20d813b15b5140e2a6854b0a9e01cc2f58b2d26862c446118c1f09a6299c245c3d514f911b620e84d50e7217042c1891d124e01cc2f58b2d08da308c24584c10dae1dcc281446d89a6125c1d587e70eb6204423683c30f2e00f4335866f186a2e946064927985215242a6854b124e29f428c8a7e924f10742a6854b09a6308c93b8c0d05762f1248ec02d1789155e00083aa883711d408685490a9a06bc0db87390a961704614841b183e2c44596818b02d2247448f8923124213b428d8557124e23be34c86d688371074565810d0a9a06bc0db8c29083630d42ce88ef1cca2cb40c58c2302d2134c48f441b8e72170434386c50dae106a477cb11183e15342a5859d1852399461184d311dd1dce3628c348e831d040df82d3059a0b1c15d8773186a338c6638ca1009a08e41718d9b0aee2d1a3b9c2bb058e0b3469e8c1b199a32a464382390cf21cf40df804d0ee523be27f8a7c8ee70b8c10182a50676476a399c7f90f4111d624984751f0a12b42598d7e88eb12b424d8d5e883b10742a6854f11dd107620e8ab716e61dcc56184d50b8225fc39982bd05a60b245908475126525fe00f858511d62de442547338a9a153c6b2441d96e61dcc561801f0b822db42f5873312fe130c20e88730fde2de63d18ff696e715342a78c5f25de30224bfc5c10e7a2db43b98ac3045a1ccc54586610a9a153c4bf92ef1a46190c53b497f8b821cf43308245185e190c4bf4b6d8ee604ec5614afb86e61c6a20ec54d0a9e1072399c5c10bd615342a7849309162bec39992ef16da33a424e8d1a96db17042f5849309162bec8e58b6c8e6717042f5849309162bec3998b6d89322ada399c5c10bd6124c2458afb00e61ccc5b68c1b093a30a25b6c493102f16748c94773a6ae205c68987730aea15bc2a5854f16da037c39983e328aa343c1fc8ce896db4d5c40b8d13130715242a78460902f4d5c4c18ccf0b82307440b8be316da0b342f54b6d856a0b045908b611265260e9ab8c5f0c9611042e0873d0cca307440b87730aea152c5f1822716da01cc2f5873317022dec57d8d1b1a1e13fc4c181fb047246d449982af16412db69ab8c1d17c601343b985770e8206fc15d82c7164224cc1718239168f0a9419d8272964f061c9aa4817a6ae2f8c55b82d3183a1dcc2bb85c10bd60af41648b2112660b8c8dd4773a6d62f8c3b98b2116da24cc9b58c1d0b82205c16482c10bd62adc6678679164e2dcc6748d1b081a348a593c7390b3a130c36e93ee8f3f00bc03f92248ee74dac3b98933055e2f8a3b9d36b17c60aec60e85c1243a17aa26ac5c10b42169c2d2879f15864dac60e8b470bd613545908b27243a24ca26ac5c10b42169c2d2879f15864dac5a38b790bd62db44998b87173e0b0455b84c3199e19e426a938316e610343b94b6da6d62db25a3c5a70b4a1e7c56185a1183a2de440bc2bb058e2c845a389328f3f1e7c1168b788f3f169c2d2879f16422c9c49985c116f20aec15e85eb102e2adc3b993832396) (ReplayFast.packedGroup 6 0x2da60c38b6902353e7e65780ad01ca0c9c0d481d924fa0bea7ccc98f04fe26d27c5c5710e7a32bc05685eb00fe027c0c29407238e0c9a791cf23050209fc4504f23931a0a2444d4e6582061242187c7370dad075608780c0822b0c3c0ea8e650b2a3f947918f8b13824bec483836d14061a744f38071022a3be27c5c5951fca1cc41b4871d1405240e08989029f0b10948f24f239cca16542ce8ff10ae23c8c2088e749e5715c42b7873f1b0e03944bf80ad0c753c8e32390071a460fdc8014eb78186228a759c70313a93ac67588fef07f63faa758c3f7081a4002732c7310e3235226e5c04f1c9d35264e88cc38c1a275237fc9550dfe0a1494489c4916722cc4508285111926be27c88ac91670a1c14489448e0b281427c89fe8dff255414388b286cb18344e241d5861e3f9c1b281d51fb20b1480b43658b2a404a0eac9d1061e3f9c398871903aa405c80985d9047e15cc4d7870504761cfc39e827f05120d94661826b114635241b4836705a20ae44858efb0dfe3f1a6a4c7310e3226ca661c5710ade18ec12c889b133602bc03f836b01ca076447c4bd1892632921b2cbd1280a0d9447c836b13352f465e88caf13360d7c4c54caf815a09ba5e8c8b306be227a4d7c731074a0c6c0d38dcb1cca0d4a382c9c50d12270a37fc15503b246ec17281c086cb0d540d9826e83ab1cc438c830f1fce405c6618fe703aa0a141b4895483ab404c7f3862106ca3e5c4da9293074a077c0ea821915c6375a0eac955129e223437f870503aa114c443c831109e19321b2c731195e3e7c4da83a5034e0d541b28d48861f221c7588643074617042b889c1061e16741868fcb1f9a3acc12189af17a209a412c808b00fe344a759c3a313820c347e5895104363e246578bd1135d0e5613e8996861f190c1d189c10b821cc439b87190db2280c500830f072a1c0c7ed430f8d120c3c87c4eb1910e0e8c2e087371fce3f641ca86dd0d96270a4d9ceb106d20d6c4d94eb1934e0d8c4e2488795a6221a73bceb307ee3ac26b6c0ad03b203b2689c41107ee39c265ac403081639ba645cfed082239ca5e8c73106aa50140d38907074a0d9c4e04ad38c86274247dc3f91d6d221e64585c10ae2344c2ce8ff3110e23ec1228ca120122f448028cb515a5345e27883c2996b00bc68b4ca18c962742609c07f013523ee2b985710ade1cc465082e3054e004c0ac820b04d20d52443c59d1fe63f9c2e085710e6226bc3259009110e09146b690050e3a23ea569c3f91ced23ee7f383f91cee35942f580151f3e4b2c47d8fc6910f3f9c2b985710e62221c7cf8ad31f8e1c7447dc33118260da41b689a725f623ea4d7ccb5135d344e6458fe70b8215cc2b887310b3e1c6480b8f23048a00cc6e58d130c96402468b8bd11cee40141fe900e9a27280c689836906422702791d0171fce15cc2b88dcb19420b8c732d1bb05a23bea6e5cfe705720b447e38bb71df5361e0d381b301c9345e2b985710e621cf4667807f04b2027c04d826b02aa038468b4d6d8ae215bc21292b91ad318ec90883e69a2f0d4ca0382e51a1f04041534ccf86aa50140ae809e9917333c3218951043608cc2b8856f1ad2322c2ce8d0f08060fc42058f8d1b9a3fac68b8e6e9a1f16742b88cb5135e343c6b64cb586c20d6c65a89069adb3e347c883f717a23e3a645c7310e7a1c645018c870e063e646ec8c8b194135a62b8856f1f16372c9a786391ad216747ee841107ee39b492d8fde9ad3170439b8fe90dae344e3628a00999f344c7f38731199d344e398871d1a25359606f8d4d805e026a5e8c731084a2f441f34d4998da250c1988fc69a27344c7f34d3183b20622691c42524b5345e9a7863924b5344e4aa836906da251497d88f099c7013c1e64ccf843608cc7cb8ccf19c61a5c38c4d0f8ae615c43988caf19420d541718105054d330e6438cc3140533de2149212995f15c42b78cae99c715c42b78dd7009a4d3c6cd826919423f1c7cf8331135e170c4d84ccf8ae215bc6eb804d269e366c1348ca11f8e3e7c643836506620a144d34ccd83b20392663c2831381330e1b4836d138246f44834c87940626bc643835f196b4bec4e04cb38502171a657c269040e32a6008825899431cc41a8835304d2021c12c4c8b85c6307a443c26904ad0d961d292fb190e0a1c0ef8887113e0d944594c8984f62742643c9072842280a636c5730ade0b8c6cd80130555317e0d991c4989b1cc4a014c35816a4f32617c28126f92a2e3458a8a8777161c1dd48eb8afe23aa43ec75510f9308e0e99352983f511c9684c1d895e2dca574c5ad15d1249e27b8926891714742454c1b804a079a60ac583260930461c6921a956314745584a7989f229e2606c0a7271d30260e99374958704b45614c07803e3fda600c2211b0d2fc62ce8e64973700b45cd4be383924de25e7c1cb26e51f963ab87e497931304a274bc5815e492a5e0c54b23852eae0d381b301d52e961bc8b9f870205541ab4b87806e4caa5c0d41b044608c46ea4b7b80ea17b41264b7989620eaa5b9c58d07552db635f93d496ab16b42d78742968f1aa416f4b3380fe01ec8ed48098ab220242104b318ea6183494f93e4965b055c2884b2180ae0f2a58bc1b10352062a582c013025650fa574c5f30b2615ea571c23f00dd2b6e2da83cc95b31cfc39b854d025e))) (q (ReplayFast.packedGroup 6 0x28ee5298303147551e60ac86a6846308c410b8f94a4230c4c17f88c894830c4c17f8a40a36f46dc88c8643222d3ff611782171b813ef62b8856f252248440754ef39ffa3bcc15f8fbca8df020404d546da3a20beaa2bc03300d1513e01793eea01302b41cf8d7320112a0654084ef151d403e0b08356a00b00dc9f7498789f2261a758ceb1200a3fcc1fa900ea88f016410354419b82086c6ea541fa6220272958c0b125614e3e6d68dd8a6fb1d440e7938ea6a706cc9a9826ea6f305840ab837e955f0cf41544935926a2aba997c63908c6157a56cc63915b1492e22c92129ff7076422f80ec9fa3078422f4e498bb21b72694c7370db9344e006801100d920d667b84e48c9347b40e0413f809a012c17d4129801651e208ac9d1022a19247fd85951a5204a491c9255225606ac03785d9047a481441a813f26fa18e41379363233a119c19d900b05663f0209fcfd91cd6191c7e98467084a0ffc7e841299ff60d642b987371c92176411e813f1a2646e49dd82f905ea0cec09482a89c93165439b86db265d34a608a86491ff616546949239225639242ec937926fa18e4233924aa6fb0c4c484524b8c72467492589d2a6f33f6432393789a5319247fd937d0bb209041828d291fb14df63248ffb0b2a1cdc36d85e4a6eb0c344a24ffb9ff648e4895937726f93fee7cf93749a270c4c6894f9f861a26d2724d12b1f9d330e5b685018a0213e449a49af850226ba60fcffb050f09ec143889a96d300d45b446498c920454398873d1f3e165c661823f0bca0c7460f8e48a7ab11642af53018c1a242a724cae3047e0e7c4a3827b131e02b4804800d005e00c4a1188ff021e3bec72484111de1330e7cf81150c920e7c17e8cc306360c8411d93011e56486c2b8856f13a64f5431d8459280713e44e753d58b2a15c465785eb06e22754344860d202d486e2b8856f24354c062ca81d511464b7c31c89c70896118c925c8a32016374434480c313aa492c7394cc3873e179418e8fcf1e564c041cf85710ade251c13d898f27aa32bc2f5837119854f56398873d0e6e47b4104918d00164fba980cdd7128e04ec13d8efb131e00d49804ad995b60f2400880b515b24d8c1a0826e8f631ec40f747f98b56011414081ef09e21ea63d487f924653e7e3248f9f279b0c849c1c9d309f248969b089ce9ff34b7c31c84629f3f04543248f9f1ff14026036873f0e7a004493c93d5195d3e7e80486431f3e15cc3988fcf128e036c06f827b1cea263c9c189d3082248947f85383873e1cfc398873d063a307c4cf931d195e3f1414989a906de0d0447f9279021e01b40188ef8a013404c398873d128e170c10d89d31f2e0c7460f4ff9822a19247cf8fcf073e3cac06c93cd0c8637542b78731128e08647ca900913a63fe4912c59d202a1a2438b89d4a0130e7c39f873d063a08240058055244a070477c817f021e23fa7fdc88d050224fa7cfcf9f0c8e4e0a7cfd0130c964022324c6490b2a045455a9373047e176411d8f8b8e621cdc4da827f131e3e7c7c580950e2e0e027fcd01328063fc2522d3331295192608a8ab50c924dcc11c8a4520263e54323900701be39d4323900719ee3fe42d58045041a1cdc4da827f03de1ea43fc923309e2274c20886d70b3a3fc2522c1150c924dcc11c857d0c86192c7cb900919ee3fec02285a7041a26d413f91d50f521e943fc8841148a48ca324c64926e609144da827f131e07cca0f859d287f1cdc36b8326a83f190ca0f8ff0a84310a402c83cca83f190ca01c40d20194fbe03e817f013d4f561a093628c93404c6eb864904664f349ea86391f314f5612281e91bae404c1ac85710afa15bc31d81f303ea2b6c7fd8041136a267c19385a505fa1b0c2e48841039e1d6c1cc83c30fba1f1c09353cda026375c1198946956b2ad4451537da33a119c9be93838c86401a9bed19d08ce40229bccfd308ce4dde31c92de9f9f251c14388a2860b274c4da827f060a4de44c74d298b2e3f342ca8fdb041a15f41208dc91a5218e40fa8e4f095e3f3c55a8041194934a63238fd30ae215bc9be4d13a6ee270a322c9d3062e26d209fc597041a3f647e686471fa604fc11e8cf71f123f3c2d580450c8a097c0f787a90ff234a44e946458ae215bc31d8f23084a037c689413f9fb219141208dc903d24e0c09f89d3136a4e3e8c5944107314e0e12086471fa6165c7e685710ade4de49bec63b084a0fdc7e8537983e6267a9bbc27f13314dd67ec86431fad4cbe894932f1fb2190c2f28fd6a6e7251c14289b4a6d71d6c1e1521383c215c42b7928124254d7e0658ca4a6a70d040439362a6870d0412d51c5a38a2802997c31706322512995c99d050a250298ec73f0e7a0a9c152833d02020702980c0ad24494b7e45192d18502263a95fc4f913294ac603f826ea5531b5c7fb529f86e20aa2941d28304fe0a1449f5283928a09ec4c6527d8b4e171a6b4c42523ca35a2925c3750139489639f873d030e479a0eac9090c720752795cf2b243f06e4072521ba4c2484e0769211815e18ea8e2c4f913f5470e9618060a26709fc4c7512b83be4952894c9c3050a254a800c63908c93fde4e1828911613f9627c894e92134f4c45841d587260d6445889a513c23f94092854706ea0dc448481d513613fb676c80c31c713f9650292b111613f1e4ea868913a5) (q (ReplayFast.packedGroup 6 0x7c0f387990f5e215492d916e8f1b43fc3c1802d0f4d1e0e817910b0e4b16ac72c470b956a2742326c99d05122272093d493024e19341ba46ff89d248ca326c9d1128e09ec3268639131d19360ef8fbd0a0f4d8422f44f39fca254a210c105155d0dd69b989d086cb03947e880e883fb1a6c36b419590461f6a0bbd28312a105d60ef845f2435049ea4981150ae215bc0bb8227041e089409381fd27aa18ec0ba81df074a44ac2b8856f06ea0dc42f58507032a32bc005803518da0d94104437582ea077c1d2912b0ade0dfc2838195001600d41ba82091b360d9618e85e506c90dd66578da706760aec6ee4195813e4fbc03f918d195d05d60ef83a50ae215bc049817f02ea06520fec9d1024e524c0ef83a506b204540bb8225044e023413d81fd06ea0dc421088f9132a262c3a981cb089a14c40a39326884315c40ef83a506e217ac1ba912b0ade141c657918d18da4fbc01a8421091736b46df82bb1c2910862ca8365a92e36ea0fec17704f6049c08a8225044e524c2b7862103fa0d9447c899b132a1d1c30693e5089a221a1b2c1df074a0d6404685710ade1cc4310863924b61084283921b088213cc4ff8753039614c42ac882d0f16122c1b289f88a0f077c1d2912b005e027c9f7807f231a4c1a279c6390e6215c492d835906ca13cc4ee850713e513ce0468533039638fc933859505a61c92210c90512164c044808753089214bc3268857106607442ac4365a6f2144a0fec1df074a0d648de809302fe061c0ba898b13361c2c4ca417583be44ac056918d2845049e08a8177044a088ca49857102ea049c0f08365138209dc4cb863924b652740f081fd0842037c8f74421a83638642cb83f71c2d0d96093811502ee08941139493050a0d94988878d11f90d96a49811502ee088c1128175024e0a14a4f836503fb446406f8e20824f05d408a81770446524c21089c113f609dc0eb8757132e18e44ef812709e60d6437f87e2824f270413b89970c72277c10782231406049c1ac87e50fc220cc41b80ad0ade1cfc39e81d9012602540bf81c103fa47a4297903088430894107822704460a1494189bf0c7226dc224878308421bfc47e853110f51bfe056856f0e7e1cf40ec8093012a05fc1b981c103fa1bfa210c9c508420e023c1c285250618e44db84490ea6083c11382230c4221444e284210f0623f243dd11501be38720bac175264a524a3c6c1e10e621c5c8f785950d3a037c4dc85371c7d05d608a81770446524c3c68175138227ec13b81d70eae265c31c89df09e60d64a5187e38732241c3f088330fc61cc429687170d3a279a279c7310e321a7434b89e709e628020bac08d0ae21cc41429283137e18e43a989b7089221441ac94a311fa072c92d85310ab220b43c5817509160514435c5131379214639887190d3a1a5c4dc84f322511e3608a8177041e088ca49878d138227ec501827703ae1d5c4cb863913be049c1ac83990fc220cca518837920e110c5e7412784ee265c31c89df0eae075c5018127120e0dac29983990fc220cc3f1c4430ab1049e13b89970c72277c056875703ae280c39e81d9012602540fe89a3088614bc2ac882f106e1f1c3f181270fca27bc643861f280d1e36107822704460a144df89c5084223f431092830c7226dc22487530f072f3c418884f29351c9672080df22f910869418639136e11243a980ad0c421cdc0ec8093012a07f4995860d0a5e193442888570f8e20cc40581270ab226ec0cb861f084105dea49817722564dcc4a846ffa3d24d8a0bbc951011a524c08a85710ade1bfc1c981df074a47c44788943129e05dc4aa83710bd6065405e857d0ade097c657828b231a1ee49f7879b0032079a0bbc39312a202f42b8857d0ade05dc0f3879d0f760a2c12f8195a7aa18ea0bbc53b03be0e941ac82fd00521e0c4a9872502ee06540bc47258d121d1c3c6878f10d621ec95b870d0e4a4bba3c1c029003e1d1c17e831d1282071409281430f061e2c41f94a49287524c04686ff022a25448f888f103be0e941ac8753039625241b88943028e29140ba878b105a11342ac4a458e6214b45224949811a23c40ef83a506b20e4c4a880bd0ae615c42be856f06fe255429989490c762ef4057931d12a61a24598531d92aa14cc0e58753074a0d64398831d263a0d5c087814526f205dc933894d0f1e191c43d93e09293072c12f8639051625243dc84490f36499c9a6c02903cd47c60ef83a506b246f4947818712862554a47870b8c1a1d1c372844d0a5e4d343858f7d032a21d415d91f08dff0bf44a89493128a4a0c3aa863912921bfc1ac94a3070223c40e483990fc220cca509325129d52862248559294214b434e894a8dff25444a2875525060bf40469493022a1cc4a5188f103920d9c1cc87e10fb61e3c41f94a50e3a1bfaa52c60d0a761c341698178a94702b40ec8093012a07f419154a188922f3c2818954a93f0784a4ec44123dd526e306864c83fb1cfc39e91c7280e07049b1815103fa005aa49cfcf13a11086a498420a92f0aec7084e5f9cba190c72f5493877213928c6c7310e7a1cdc8f5918ca4cf14cc5e7926702f1523e9b0894ea5df190c3664c1f983e331e4a888af04f2265a459c8b312a2331c4575273a5de49cc1375489879a02d41375483a88e016431c8adaa8f72b1c560c4ef1581) (ReplayFast.packedGroup 6 0x1ab24d1c8ad05022652454c1a526c222a24a1d28f0c3522a641981a48d5b4b7c31c86ac910f375415e8e10906b0c84452464d834e1442225c1d912fd06960d289430122164c2cc87370dae280427c84f113f620d44f741a5a6e602442c985990e6e26dc95481a5051226dc4d189430e6e13c441a88a8834b02442c985990e6e1b5c4db8ff70e9a250c4508f230c72221c22580911346164c4de864d034a07a41938242906b15740d488350ab526f627889bb16da33dc2ad49b7a64a268a4d7c12b091d268e04885990b261cdc4cec6d71149250e4a189d0932f3fc41128e2e90d721ac11982271ba125260928b468ebb01843b6875c9287250c9b9486ba00e089471b47e58a621f9241cc7570fcb49243f24505954a3be21c3caa71de5069605286a9070e151c3988621039a04948c587cb0f8e202c0d28839083e051428283d310d520de12281f3106d250e3c380910b2609140f985990e6e1b5c2c98837864e092a3c6cf23115e0e561ca89c082ef05dc94189c104ee265a3c3cf9913a117be097820a87074d4c0e04333a562508c04f4305a3862ca20ead1e10265049e29789ea812302444e84115820a0702048c09103aa049c182811504fe263c11c8caf039e08fc17e805d0e6e0ccc18f899f024a1b5c34d869713922754089940b0f0e050a199c6390ade338c1c9873713a60c9c1c184f11395045609381d510f607544da81df060a049c048823f00ca02f410681150ae215f42b7873f0e7a0cca1c1c239178e04c417d810923a2094435343338666037c06d84590c76097c14587b90f36079c01480251cbe4784988811a8667077c8f74305824e1cdc72481d52256049c048820d022a18843c6824303d20c144da89d3236e073c1c1827f0eaa037c4c7894304d207cc321899f106e3304756904b0d521f0c3e3941d0fb220e43cc83990bde0ccc3d7824e928715c42be91251d56306c3cc87af16f60ffc824911104d24ed23c6c1d52256049c048820d022a15f42b78597047a26d4322827f131e18e46578ce3138e250c222878c9287037c8f28941a35a3ab475183f71d49024604889d08ff307cc193409183aa1fe4220894301223cac0d581df136a09fc4a0898e92871fe40ea80bd024e083408a85710afa15bc895824b048216542cb85d9284226d4182827f131e18e44a18e171c4210441fb8d9924b638624a1c01f03ce1e843b787ed00c2010487d8c1d2219250631c8364921309fc4ca47f983aa049c08a80e9242624244e78449138e18e4057898f01da09fc3fc47a78b560f12048c115024e07543d3823b0bb2165c2ca85710ade024431d898f249609fc43d40918ae2075405e8127041a04542be8731195e17ac048860d13aa1c641b88f8a812325047238e31005a079c3d087ed0121250600f888503ce410c81c87a10fda3072484c7a70bb2484c452c82d139d1e9e2b8856f0f4e097c13f863b249621ee4da8833939e509c416c4f913a51fe60ef89b48f4f1e9c070898f0c72157422f47a7817a263c122820d0ae215f431c81f504d22b6c3d3917f1c7245a43ddc01f180e0104916478384c240fa0f7c13105f1075608a81271066274455a820d03aa16542ec81ef0c8e1eec11f823d24721e0c31c887a8f0749540d59239074648142b8857d0ade18ec671846704be09bc9b1833b0ff2306c3cc87a50f060b2415790e28ff33b6c1648ea68f774ddc231857d041a07542cb8b9b03ce1e743dd87a10fda07bc55a93770c8e165c1c9820d0ae215bc31d825f05161fe40618d9c8ff3165c2ca8edb183a3af20f7c1d50b2a2ad40f7823f12124ddc4169181059244620f7c1d50b2e2ad4106857d1736079c3cc879d0f4a1eec0f787f926ee0e4c10685710ade18ec233825f252648e40f1828b04762b640618e350e4a37a23fcc1ef1286032445141ef9b42250406588a283ab2ad410685710afa229490281d50c8607bc60d87990f5e1e943fc84630c7210941ff8259209a2dec130903b0472242691c84688ff3190c32392050ae21fe431c8259209e2dec130903d08220134a2b91548ff315c42b7863b19c6097c8b38b7b209e09a4392903c83df190c32385731dae07bc2128ecf0ff216740198ee700d2004c026824306360a9c15e8e9c8ff30fdc76141ef99ee3b2410685710afa15bc39f873d0c76119c12f92932472078c11c8e7b26a601142d5927903de01a43d280191989075655a88a50ade2424772820d11464b7c064863922fe338c233916b252648e40f182fd04720c6c19081d50ff24102484c949283a1e643d2864b114a481410688a325be0a0431c899d006601a401e804d23aa24224cec64b08c615c499d49498c962502452cab5072608342be82451292191c32188a50f321e743d787bb133a4b7c12f826905162dec0618dee933b3fe476b494992924ddc41649499ff2250e7f688a292833fe476c490988c640fa480cacf0f3123c60098068914b079c60d801f1b3d221e4db8289114920ce093811510661c2a43dc90910a326bc95f483393a215cc41986470c86027497d91bd03b6061c92a831b054a4ddc2b8846324b62aa42ca917907f645ba41bd18b133d20ce04e81db106615742344833813a46f42b992fb03b6495418d82a5030e4ddc4168f7105764382416c9c70896228a411c73106e61c723f1d36f0f391e9e3218e37209e))))) (q (q (q (ReplayFast.packedGroup 6 0x24264848a509b4f3844510490992122a3a0bcc3671b4e4ea40bc4a5394a6113452849a58e7e1cc439e89a49c3317ec1f34ac7815e117a531cac714c609fc5144e11957609fc52d4def80fa01ec0e043838e7e1cf4134826b070520ce39f873d10660b749074de9820a0cf41514dad80a60f325bdc5fd04b1283e0568176934b4b24105499182f6027a3a4c1a7275d1b8e0d4874882e71b8c293814902e520ce2fe82568d5b1124507413593221ab45bd85db0c5618a40488737026a20cc2bd41358d5a37a46f789a513221ab45bd87050bb604d25bdcb7b1b5a1ab46f7d435139d2dee6f486ad0c5618b431480910e6e13bc5bd89ca9bd313d44e44dad934a36b44c74de39bc608947c84dc78b6a50826ddc5ad0bc136b64518279128d369e0e4836707311c1638289b4932326444e94ab58aee15e431d4991914a4e0c55a86ad286a1ab44d280910e0a18ac316873725c213c455289ba8d5b1ab44e847919372264413e88a682e705cc3c892b6825b0bdc17a812d040d2e060dc80ec8e9306e4075429f8e621cdc14f8b8105f50e261c4874913850e2627c838881830d84060447b88f6138a6d0c1a7074936760d8811c8d5b26943568f98970306c41ab46ad934a36745c094270d59367e34a87169b3b26947cc88a5170233de0ef855c990f17cc30b4c6d8b5a1772605c94f04f6265247cc27f11f12e6e4c8827f13712e4e2f986189703269496f487f8c6a21fa4d2c9a50c5e27425bdcaa50af523ee89b88fb22592cc67bb84971eb92c361b688fc95b3078ca124aa99396274c27489c8934b26949928aa89573274c55ac4f713912aa655a862f265e26964e789a50c6618dc31c80910e6e13d42bd89c9154b11ec502c4e309be04bc1e649fd82620bec8fc86830af526be4e789a589de272a4ccc31b2786214e0f9885290f700bc03648338d261b5a417ca7913c920ae33b86a29013253c27a894a900b11ec26f47e5970208bca0d4749916209f44cc4705931e09f44514389934a22b20fed435137d05d60eb87570a5e49241859442819b075c1b387e48123024406681fd0c2605d42eb866708ba0e22355c4e5135e137a1c4c731139e13d499989c885bb020c12c4175812205d4317838883fb0b744ea4175819a0244a1a80910e6e07f435581fd0122033494481df0c5a18bc2b9856f0e0a184c33385d710da05d428041fd81221cdc32d874903fa1d2404886590e624ccc382c2dd0e091d26048865b0e6e1d24552876594f229d427b8a908e930b7455c417583be44ac39b8371065204c40ba946d09cd1c36005801103b2027a355c5d50cce16a62cc86d6866b14d4346870c82eb1cfc39e8737288e0f3417d801300a605d216ec091019a50d4048833505ba175c33385990e6e1b5c04880cd140a18b416e8aa710661d2216ec335140a0244316862f05ba16a42ea8aa70d56199c317856f13c24d3c55442dd812218bc066912b140a18b42be8621154e0b7219ac0cd066a11044e789b110f51d264e189b113f91aae4a789b1128916a64a989c304ee266219ac0910c5e0cd41c44559932a09dc4df438993ee251a19ac091019a1104502862d0c5e15f431082dd22550b86113820f1bcd0b7617e89cf131e271c4e989470a821d240e8852f0712029c18e85591012267c417882b024a07ac3e387b7100a1d9417082dd04ca107c19a85a90d56302a553c9cf0886271a4fbc9b504ee263a4f0c9e113ed281604880cd286a500a4fbd007041e40f2436d34f10d92786113821b1f2127761198219044a3e52066c8a3019a0244317827d131d033606689b4937b1a7428149b18eae073c2979249281526964df827d132922a619d8256819b03344514171811e23fa066cb0d01222a9c2eb862d019a110406580c90cce1664454844f136202442eb84410cce184c2cd8599071218b44d2862d0c4202748de81db24aa157c18d81709363111c4f049a588820c4c4d2855f137926966d18ec71d5e08e473e83ed04c23b4c8f28e7e82e30c4c0b84145802a004c05d40cd961a0e240488aa7039a033497d91bd251e076c1ac9255284a0bf418d814513a6076c92a82fd251e46f43168621262205c64ff874513ba26b44d085470dca0a4c0928dc6828b13e44d88a05134a1b9414987490a5e04942ac882f10561f1c3e782dd04c20cda066caa7161a23fc0669224826b1cdc59840cd8122175c0878a4509f22dec56c81cd01460244316873113c2023c2988135019a1dd43bb88050f164e34606817107a627dc0a28512826b04d40a080910c2615043988a790d3a1c641ac8371018226c25bdc737140a2cc619086dc961b0244317898e95b31a5c4544a45839a043c0478a44959f2b3c56c88a104ee226a56cc88d159f2c34141827913192abe09882fa9553164c32c886a954f02444a388a30c5e09e44c74aa58d2e1b5a522c36d24cd24be0878113125d240e0878902940711944f549ef863a1b624dbc4f9125914165528505136e40524f5caa920163bdc15f8fc093830104a35848b972601820d2c48b271d024604889d082eb2abc0e0409182ea02447e74175834a4d840ba49b7857e0b4c7e24175936e18e40d2912b03be0e940488175201200bc22f8fbc937b1a244ff49b781221ab64a3827b131d02460d280910b26166435689d311531cdc19086d88d5b22a40d2940303c6) (q (ReplayFast.packedGroup 6 0x104c85b52a98cea19cc3a152a784764b8a94bc6ef06ad4a3671592838dee180c1aa5267822e046497640a7814e4c52929c5930bb9494635886af0af5492e97a86af0d221b6290fc1d3243d492635f9128a45b1acc36b522583a6017c141921fa672034a90dc457242b18b43324189811a0622909c6910dad483e0c5808d0531410e26d8057079d25a635984e492b7165c1db488f911e256c44b827d12d13ec68218fb10456087c7c351f18b721d0a4abcb550bb922468db85e4911f2244144827f111d22464ab8281112138c673482750c7238c28eac01725da013413a5033841e088c819446d899e11b426351c3a67203428dbc2410b6617728d6c8a713720a244f3518d93720d6c4d55181936a0da44ea517d8aee36b2577c56f15dd01ae0358049009e10f2821d06f20863e8a8b5c04f00d545a601c83b0a2cf17fc1f151518bea185a89ec7310cc144a60988b6d23f2413ca3651258e5e1b5a88fd19f20f544662ec85d324c944563988662a22317542e79264a21b17442eb92648087010c1da510b8bb6199287fc0331ae543ee2d885e09f3b164c2ba85f524fe177a3a9c22521c10c1602086430afe08cc18241cb8ea6072c7ce441f833a107a4acc16902da3c2a356c27b0d5919464ac865096f3423474983f92139007600e8b789bcf19646f34fc58b223f12444c1cd111111ee35b847a92931bb4289430986122522402c6b710092c1635b8b04983b008460e50e18b16306a866c6ed268907be35f81eea09f16f4a234d238bf6348a826c37327e540fe22893a2a04b00bc06f903e9f6340941088fb0a09716dca41504988522b6a7b8c6571ee1410e10a901aa07f4d1c04f503da0e241942088e829da3494c768840308160fc475d4ea7a07a3a9c201840b1d453a9e753841121fd40f688c9107080a3ab281cc6c90d9642ea804c0df0ccd401e007801300d93fe620083ef21093fde2d685970bc13c3678684af09623c6a7f6c5fb07c53b4676883f3080a4542768cec507da3b42513c9e1144d3de60278ada9107220c97484b1092e3de27f2c5930c313dde2cd94549d9716d42178ce29d7f01347bb4e7387ea3b2a738c4a71d7d39b673983ed1ce138f671e8e6c9c0b10242079086943f09dc1428a1e944f3eb485382152041287613b8a1c81cf078422c80e6942b02b407249678b6e08124acca1504ee0a1451342e185c23812328c95912cd0e76328839c89d713ac4c04317928a0c5c4a94fdf9c863f46703822d1f653f3e2da84290c7521664b78975089225da328c8590ca13e5624d84ad23053dd625984ab09323dd271ecfdd07f23f7a70fd2e517e5379e2cd8b9293bb011492842e193ba0b84a204a9f89de2a7a6eac2291bb537062c790bc846b08d46f38dd51b82087c6e44de79c3e08ac1088de69c3f38f470f42359f9e08d410e82291f293f3e7e78f8904423f5a7e7c22d042640ca7e2c5890b06404a7dec5850b1616448b24f778b6e081a71ec2151bbd38ce90a858f0b224242716ce2d0976129488f4e2da212129c8804db79c5a36cc6db84a31b7d38b671684bb094a38f2716ce33094e38b2786d09109663c32702cfbd1c0a3ddc6e24fbd9f7a4a347c34fbd845a084c8124f999c0a08ac6e24f8b82763c5a788cf111e2e0fd47864b83801e2e0a7bbc22d042a376a7b8c5ad14c3164c2f04a1594c209ec50a4959930a09fc4ac4f2b94f21d24076897f1b593c8e4bc897509da25ca757c6311c56397a720c44314d9367e1348b7a814310bc05048e98d0623a252ec3f108064212518c917136907460e781d0922f23fc1ae89a883a3074448b4a298e6e16d45028e308a3b4664547441b8292147420d439d8eaa0e72328c7550ca1289608484ca918f388c0618eae8fab17ec21283e28e5b0e14354830105261cb43e687d510ef2d1c0cd8338820f4a9c08388770826103c8a847d1808a07c23e2c539252d0306087812506120a4c0a380c112921c9c3e887c4916b231c45a491986c20d8c48c417386da05ca0bcc10f02f1288e12582e9048926f64de8d9f25c1284e1668f729113073c0e28888919f3cc485f82bb1f95231e4638289119d282608a8016940f1cfc39e8e4125fe082a066c757019923b65c4922691d3042424748c791d228c23d3c0450f4d230e0178068916b230c45a88c691d30a0450348d182520f32467c27d141122d613f88b4872b28941ca48bb91d2233c45d48bd91a222f2474c8e9050209f452e48d194520a2446848e994260a2451148bd917a23b2467c8cf04fe23a2514ca6104fa289a468c281142922f645e827f11a128961448281141928865108a2909de2892510c4f909e2288277cc0ff0989367e3988d9e9de7166430a41158e7e1cf408081149db70574a3c4ed983c202bc22c80ea9da70bdc11c82fa9d9304c42804ea5a1c60ad48054da79fc2433415e913e958301c40854a63a8f613e42788aba94bf369c52f8ac114c5297e52f8da789f213c46d34a5f94c613bc52f4e7fa27a190c89d4e7d85c609126f5cdeb1df5397e0578438890f121c3424e598082392600f922e9c8301544d24e398b2a31b271bc59718d938d6992845e9c6316d41e44e2f8352487a708c011001607e48e3805a97035064280491186b60d9c1b4891094f306a45c04917838a245a49ac4e50a01249e4938a791269297e512827f14bd) (ReplayFast.packedGroup 6 0x41340aa92bb031a00d49d546478d66137a29fc69b0d2615ea286cd971b460af46c9415fa5c219920a1c4410ab6050a0adc15f02b510ce01793e8828715042a3814314d50e862bc86a48343077c1d04143a6b64724323935b0342150422081430a1a10c623c8a748287191c0a1853f0cea06f4219843125522a2435d93c08ceb0f74323814308821aac3938675028626142bd47278a7e050c323872708821aac1ee879d0e8215ea3cec53f0286191c39384410d560e62393c6770a2206c40da879d2551144e378857b07ba144a323d35b0fb9068627b81a0886b058437c8352834310d49ad892b0a8615042a28ab302861c9c49b811303422afc5e08adf159228fa0d0c6fd0a8a4d6c2a08435028624ac0898727126e150c559849303421f1435241a1828615142a084410b3a16642ca81a11576191c6828bbb15be359c24e8d768c8f191c3208c768f8b19d433b8b2c8e4f15142a08d8f14b60e2c088816509261a1c393819f03321c8c0388a3f0f8a2afa51fc5450a82150c559853f0dda4dcc9b78743147e1b4417f8b8a9b1f04440b285450a82150c55984930e4e14fc0cf81990e46363c55f86ed26e601c41868ac917161b443a14179861a05e26c7c6870f8b0db43e246738b6251ca21ac4350a86150454393a10ce510d633981bd0a7e050c21a92a908822a246c792f128654f060a18441130a50ca6c7c72f09b25102544c1bd037214fc220874315120f1c2188d8f0de12a262738509086d10d633981b90e6e10d4272498587321d062ce8740912b225422889848e831d0467c84031aed1f1629c93c10f891d0620084071a091aae31a83c7087919ce0a185430a8211043a086730e6e1aac33b84e3035247bc54346ab8e6e124c355842f1b1e21fa339c741028614fc22087ab087a19cc1e381430926508c9e286070a8611048e4932323e62a22a11c59d075d4f160a1839909263414258849717764b4c6b343998b320e623a0c1430a7e11043a087ab087a0f741e392f10af619ce95486770ce606ec27152f182861504220859d0b32165432f92f1278a33fc320855b151d4f160a1859d0b32100c978cd05095235da3a0c1430a82110431687410b3a16642ca855b151e4bc4a118d04a5e3100c3208cfe8e83050c22087410cee21fa6c7c1430b3216746c78d4107da34123a0c737278a138c21787409b1f0fc42018cec82874d6c0a144dda19a01c20adc15b002d11562558454890700346c741438a8e150453592f1028614fc22084dd0fba120c43f943309b20f1c378857b07ba1eac0de8742a86721fc21b843d07ba06e4993857a89bb15142a084dd14fd1d060d881b90e82145226ed2f108824f1426e87370e6210bca1984e289bb11049e283c725e2050c3788441278a511c26e853f03761d0aa2bc13b1599511e22093c5078e4bc40a184e30e5e1adca2087ab07ba15eaa20c1b3086214529e2c4e109be06e439b843ca5e34d6c8e44a89a5e22a229d0c44127414bc622888daa393150c2a08a869b875154074450d8a1a143c39893c498e311e46e146f18de21bd42bd484d8c5a1eaa423c0af0879211601c83b6904352441df481d8b1a4bc23eec5450a8229fa3dfc08907d11e7639b842f09cd1e162d786b70af51e064758c568d1b00dc04080988c1f2e441698bda8be348f4264457d85a62c9222ac4b3175d0e662fb857a85bf4fcc409881d1b9d0a362a3854300f217c41ed42658d6e316a0f8c5750c3106862a385450a8248c454e41438f3a15f48e49441108e050c2038c7082871904a238455044e1cac39481990342068c39186c50b9a2104424884b108a1e9441087a30f7e21346e782d303ce000416482cf057a1a340a1860f0f021e142b385ed0f6e1f0c3ee82df073207c4132828ca88f101c5fa44558a8e15040658455180d211e2cd857d17fe31e432582270d8a511c2e6881f108d511e6e79443895635da6e7c5450a82373aa20d1c90b2e166c6c184071ae1332e1678ccaa3934724a208cff0b2634142038cf8a883472467c879d17b615f42a285410d8a12ac27d881f108e315c32582270b99508639993aea3931e748e49420a84710046bb51c98afa10045fa802d0a8a150425786c50756472427d52f189464bc2a10c40108065082978c3ab25e24fcaa10cd770b2635c29f9c5430a8a19ac23753e98102005a9f2c07f002d4f8609d8b1aa7ab204440d53c3903e1fda9dac07b01021eaa9d7c5470a8a51d29d4c49307614e8e2a1854501ea11c29c7c0ff002d4dde02083be901f166c91e479da6ee2dac3ce880f1a154dde2048d7c901f35f4203883b1b191e762008d7c88ab1154407879c96df16445b7401b8036018241cc7a3180d075e0eb8838a6e71a4434b887ea6df0e3c35a8742a6c718bc88543d981160f6299dc45b015a048c997c059265d4ce62ea93338b9e15ea8cac62d23de06ac21e409181224702790d19504153bc677882d3057a3c82997c5bd07994cae6e282bd1be54c9e35d84e49f770d0c9f44ef19de20afc7dd531d8c5e048c95fd2bf04e14c562ba85710bc54c1e9c482a491eb017c47a46498c92048a7b6cf7d1eba0fd47b65301802202c41048122a5bf479496f83e6a5ff42d484d83ff1d214bbe33f867b0e854ba62fa861ca3a7474c59452e597e6479496fc0b123b54afe058825aa56f16cc10452b19d2e))) (q (ReplayFast.packedGroup 6 0x17e499b4d79a79238646bc4a958ae22a526bfcfbb0e8535ee08491f89af347941384d5f88fa35460958b9497b302cc5ec4d379f7a3f147f9857f1fe1349634886970af52e3e0168b8e917b078407548bb917a13bc45d4a0b85fe282a68dcd1b1e8a12bc7aa4d1b896212cc8974d09a7924792521c36d1485340e8cf8e7e99f711f42654ceb8d66296635f8328943f3d7c2558f5a87a316e435983d08eb31d6477287591dae1d642018ec2942303fc0df421b9422086c1138f969423404c107904084f7287c508827b14b12fb62fc8bec942f285c7c6821b1fe1285e113820f206d22fe45f8227041e40ea45fd00304363e3a430c21b1ce909de4308277117d234e0d5827484ef09e413b88d2917f22fc1418a16999302bc05483e6992b445c2028eaa990739ac2028fd298e730ec7c4821b1fad315609a86649877089c8194c299666027a607c67707312fde39b866497db2e6412b808304e92f661ef87aa97731acc36e43b1815a09d21d6c3ad07612ec6057862d08b61eaa5cac6b309c52d6e2fc85ea968f14fc9164b3f826a1982598c94700be228a557c6bf155d2c8e83082bb1e351b963728ff49623169c5ca417182e2228a585c1c101c601ba27ec3e9157e13f2578c5a51ac12b7e211932e959317549284abf87b24c5c1f24ab3810a109c1f24a5b8aee15cc2ee468f84124b0402891da8adb10442b6841321a51826018804d047a01b22b6c4130c1215b491e859721cd18262098abf0ada15fc8e59169097e43a41e190e48adb296c2098f288787134c2d286c5093219ac559800507861fdc3ad87f3107a21042b686090d1d2afe20583ff0826436c86b90df15772ee421183b30016003493483cc956719ac2d2858709a61b14239881310221d7c42e8bec951716741d94a8988460f3252dc41314b6515409d8e0e90430104269882108e1296e209859d21d2104c1698fc2947f105c714499b857a0b3c1698f1e930b261415d82cd21a126167aa82b51e5d260e0f9827492b30c0c13f839c874315c41d047bb845a1eea49bd29b0d3d243e4888919121d24ae8e5830892030e341c58c0e916b098490c4877852642fa2a6c54d272121d69c482aa90d3124c0388f0c8a4f15cc30a439b8b3218620cbc1d903190356018938e819f033c0cb80d482931d2c0a48527073520561fb881490334cbc5b647d3857e3ed2139c04d04e51f3638987428f93160c65247c792ce4b0433243638ade15dc352400986c600223e1c211042637d23e0cdd520351ec618e879d8d6a1b723cac409080e3b123b1c76325ba3ffa3b1c3f3080a3faa3acc759080a10448bf4759a2ca102c8aa47458e6e3afc17c47418bee0fa2396c5db0ccd1c262e985d90af51c1e5458b2283ab07540e0430188060c02372cef121aa0aec7af45df8aea15c42ef46a98ade0f3a338c5750ae2177231fcb6d209e07ba313c5db063e1b722b3d2e10cc10ce61c783910526262219bc4231b950c2619b8d03071a0c2495c8c2519d60ffc59f4309866e315461d8309067233241c7839113120e344c585670526320a2b3c735071a0e2ca4a8b7486730e441c6898b0716263439a835906be0cc44cd8c83292a1c6219bcc55071a0e441c58337182e0c244c6835b131506260c4868a866f33245ec8b191a1234941c6838f27ae2bc2184c13904c230ea180c3a910f210142008ee085ab402446141bf8062047a0d7cb310962126c8ad419f92b239340b58e8481eb01d43ac407785fe22d2039c65d0c35010e5fb8077008601cc67d8b111a6e15242a7883b1af20fc422f8d5080ef010c0398cfb006e067c0398cfb261e010a039c04301ea01cc2a5854f00ee49c46a88d370cba0fdc6bc407381ea18f40398b0b0b220ed416a84d51ac2301a07ac07316160c242c8802d008615242a780771aa2119405e8c73044a48ba03bc54b0a9e0fb403b4073808615242a793d10a9e010c2a5807300ef49c469b407387da3542021cb5b00ee33ec02182d5041a03d40d780730bc2164c2088d7880e7010c03982d4835f2d6c0df81af082235e432e80ea81eb260c2a4854f27ea354203bc3011616010ca2482d480e716cc639820f1851010e1808b0b0a96153c19b8cfb008634dc1f1857128a9010e1808b0b066e33ec021858528920ed2021cb5b00ee0c04585833719f600940f3807300860b4c6bf4073a89201ca021c7a126ae346c19c80f50ec601140218c29047a43fa19ccbb100e6130ca28433796b60fe469b84111ec635e2180c05d16b606fc2a481af0a9e03941808d3707e611846a843098a9a153c01f804124e90c062a5854f1ec60f8c1f28d790ae2003420883b319f50b5e03f8d64849b00d46bd40f581ea03cc12642d5876a089c639424d992a4a1c6af419f8e7a477c330419d8b3651620cdd36108c1053603a814d0ac615843d8824c829b079c02387990ace1ebc126414b8b0a08b460393871925011e48081e680130c0414986a90dca1d1434487410f8221a443a82d705aa1b343848707005212b42bf83090fa61b9c19c8337033a066c0cf814b029a17b45a3872d0f921f3431f85a30f3a08b410a84f100121fdc3f98761008e15b2004c00910321e54023c4710ce100263da8009049a011c31383bc8f3b00a46b081e686130a4c3e383088e831f0c3e788768e4f413c05c932e8d57055c0ee818c8ceb) (q (ReplayFast.packedGroup 6 0x16cc11e85e08b9b51ac3ad884109ee519a2e5c5cd0ac2172a8f8c5b523e11ff62d5804504c20f143fe872497f347dc300853e8fa71f4c7d0437b823a0dea10fc13917f2087c5ea4f958e6219920dbc1b5036d1d1e3a38f948a7312ac29c4ed986b23b620a4c36b02910c0622083008f87083c3e14b6f8dda1c5a419c02d16dd0e0e1c18832954b1abc552517f82b245fa8cac4572329484e3579212a07f01fc7dd4bd98c622f625d1c143174531a60a18c6899e3050c6784b0182862c026a9c1431aa5353e0a18d4e991f050c6474beb82862faa5a7c143169d35560a18d549a57050c6954d4b8286352a6acc1431ab134460a18d1081830d840604f95850240fa757ceaf108d05e60e78178906717f44194aa58aee2a92522c44f148924662598f9486b70d6c48c4a078b6e281a94dc30326f949ce98b9272a50f1f047c38fa3043a371293ac0af0f5548be35988ee99a3050c6685225842637da90fd29706ed47667e08fd305623bda8e4c3152449433e8a28fe3057a433a6d0cda1069d3cee79d849709363cca79dcf3b096244028cfc6b5064545fe14e8356a2bb16cc11e92cca2b70d4c1a78601177945663118f64986302bc618515581024d528a4c65925514476549853b124512de25b84a5223917262d38585042a172284dc6b10b7d3fe68a48ff921360fb48455149a13242941fa9086958b469c84149dd8de61bdc99c488f8b56277229cc4af09324562296c4ab095212548ae45218a4214e42968ac4833f067c97545a98b52187213bc277111d450e74590850822427a7b2c7551ec944e62c98614a26f14a439c47c18f861f0288dc7310e35445e85a8815213524ce397871a901724cc89b912d07ea450a20dc10f08351f5e3168660883f02b44c143d590161f5c22283d5083e4cfa873c1e9014d43968c78f5b093645627acc4951eb111ce9ea8472a1bf117c23490db815e10fa86bc4af211143463a5921ea0bb0fe489c504b8426083c6f941b7836e1d0a7d8c155069d11de2a2854308ed0536012814c8c4f1ad43134c0da42e0eaa4cdc72f0db51f462d587d0900f1cbc38c480384623ec220acc0d07aa201c4018414930b266c4c2504185d6082281dc1db284940de1fb916ca067417485b82bd1f5d406e0d59318a0270dc46d0928aa01306c40d4818c9fff069c2ae4fe78172476265ad3fb0dcd296618e83a28e4f0c7435a82f703520e9a27ec56f0aee173c2b343d1a6ca45a40c5434d809e4d5c1e8839109fa3de43938a590e8618041a693c9263a372c1e68c110ade4c8252cc5b914b2338c626d1bf27910d367bc87270c020d32585c8a3050626d21a6cf790e4e3f9c1c8935706991c9e906872723b50d3639385bd237e04c4689825b189a0d345854c8b996a322a7fad11b20160b0489f4fe79cd24f2479644fd80de13f42f283d11b964f249898fc506e93b867a98fe705a6452227ec4fd128d3b6676c82cf13093b6676c8efd05723baa76cc2b705a23f2256dd3c915b609d227eced91dc239a48df813114b2138c997804f10f601b401990071a260f44825872707224d5c7fa87ab09fa05bc7f84ff595be041a7f8c7430a12156276cc3d11dc21c9c2de8e69237e04c452c84e31fe24cbc037804f10f63b64036803300621b5c7f9c4cf0ec93fc633b8feb8b32383a7e2c1df074d3b861e8839126ae013c9e48adb04ea06cc0d580ad263e00bc0198861142e118c77043d187a201ba7dec42317e53b862028a268ab34bbc24743eba6f20d1437d43d18ab215441e883eb09e51f36194912a87d7013c036803310f60fac8278861142e1f34208821a8f9b0f4482783eb046204d43e6832c94b316e435f94728f9b013c43d838b0f9a16e452c94728f9b077c9ab87cd1f7a3b842b78ce3015e03ac22d861a9f7b4d5c78f4ee18c3a1f363e692888ab3013c036803310f60fac8278ee1142e15641e6856f0aee273c7de8c89131d15668278861015e3b647e280eb03be15627e2c42307f222fa770c04f10f63b8476c894e9dc3253c02783cd0b7215dc2b78f2d07a204d480383eb209e4d5c7de8ee107164a4c91c874306522abc19f82a89f7b11740af4f8f99923b4261dc0af08b603aa1f5c3d10bca16c46e58f790bc6116c8e043d198760f4487d85970b260fac19b80df020d34fe20883f91a7d30ee61d89469de3180412c4c738b721acca394c3ba09e3bc47c788be846330ec1188c729f1f0fac0278423079a15d47c6cd1307cd3bc682783eb01be218473d83f9142d39ee027941290131c3c30a43d187d6013c824935708b6372c1e883cd0cc220241c592890e86398e3898bde90c3398c10788609cc739ec1138e629013013c1f5904908b6117440449f7881e0fe46994809809e0f346e5866107a220244778bde901327dc40443eba6ae013c77881770716077c036887b1a260e940198bab0dc625fc6e583d11e5a0f3456d86d70ade15d42bb87430e221a940b783eb0c2a041a778c04f1ef2199433185b11b9651cc0578ef09ef318b47bc4ef1976217dc43d86e301d64ce45ca81ad0cfe1532372cef10dc93ca6027887a9e3f17cc2fa87429dc33b840bb48d391a60e925c7c591171d3b864598ec5826a0ec24fec6bf13f939fe2cc86770d49383e957857b0bf2476a6eac5f7099e16641cc86950c39368e38784ce9b2f1ad4a164d8f8be6) (ReplayFast.packedGroup 6 0x164c0f885dca94b399410554a39bde026aa50ce650af5527e36e86df0b324942a4ec5990c392c8e07e80168fa72c8c3e947838f0642a2a4dc1d902aa062a61fc5d30a7e0e3476d86f7187e0d52a4bc2c705963ed2a49c15b0a2152460d681bd01d5523e0808132a9070b1c165900a96470b4c591547f8c3e13829e1d3c309f551ee40f84faa8f31acc5024c918a7e3242817cfd320d6083c8174f91842e088c7c8547585a63d2aa36d1fd054d058e3768162a8c71bc44bd49dd871a27743a15451a3a2195493b50c1859a0b3c78d4f27a1820b1c1578f26a1833ce415d90c09fab39ac7ea81691dd9501e0ae8159002d4ffe3af85caa7c712f4a1153c7956e50329d8ce87210e0fcc84252599b86199c987944901d1370e41d859b1b85297692c8a5d213e0fb484753ab88b647ca9bec5db25f92e7e5cf8350a6e307648f34985930a4df4777487785fe21da035c84700d50946128815d26e2476a9d2c65d2717164c87d50bba17608941138e44a7130cec8e8526f80aa01440e051af836649bc8d7863108794dd6084868318914dbe1a381c0a6bf089c4a353058b1a4c12670c17b0381320667082bd19014cee0188cee94730e441c78a3902714c1e30f8119162d4bbe1c582eb05d235fc96ec087038127be35a89eea1773ed485d822d1c114b361f383e50bfe1442964c0e123c14aa60e0939d19dd4a562c9929522a136961c58727246647f49664acb9596050409d8eec9597372409e8da48087010c565528580864b728f8c04323e149fe02193aa8f0b010c3c25149808645225fcc04317f149e602193069e3f010c78f4ff180863fc22acc0430ab135fe0218d7e83ab010c0ea4875808621d2541c0431505255e02189568c93010c3244def808637ba922c04325dd490e02192a89e43010c7904f9d80863e72919c04326dd2ade0218ab696ab010c5aa4c11808630428fec043271147de02193fea3cf010ca0351e180864912081c043020545d602193b0a03f010c9c54f99808649e27b1c043203d21c602188709ccb010c9644d57808649fa6a1c043250934b602191f69a0f010c8fe4cf38086490a677c04323cd33a602191e08e87010c3a141c18086070255ec2fd157a1f947cc497b80864bbc73244eb92f613d42754c91a4a21b6a632c04302f6479a62cc04315960f3261fc0430bfa2fe25eed3a10ca92d9e0178d7296a3013411e934a83af0dac0eb43c38b020f0a5a6c5770ae6178251cca3903d6286a3cbc5ab0f2d29362778a4c968715dc3514aff8426079a57ac497171d2a3600a825a950b08945c743b580164f1a021c3b5008526de10c935e9263134c2a5949128c522d61889374909300c408d473d8b6617822a4c5491525153e2ba934e8a97134c919454989de2a12297c9b7126113562bc85730c310ed629783b50a92153c26a83ef07ea4f8c2a5852f09aa0ed42a4854f08be0ff41f78a8c8a9714bc1da85490a9e117c6ab452f8a96153c7b1945107c513561da85490a9e13546778401274913561da85490a9e117c6ab8d2d107610245a6441d8b3618621dac73d15ea198457a873d0cca22d42a7854b0a5e0f8c2a483b522ea33ba1dac8b50a9e152c29783e318ca2bd41da84d50c7a15242078583169a118405e80df15fe008411985c710921dbc030803f0082107257ac8b50a9e152c29783e315ea4c3ca3a8cef1a86100432e8d2c95eb2d9c5a6865d081234b245ac54f0a9614bc1f183ef07fa0fec1fa88b515ea19745b3930f1a0d2bd639e946d0cc522d61fa83fd07de1cf433083b50a92153c5a88b4319e611845ee8c5901be2bd411980bd09aa18f42c2801f116a30fc9fc933b19d2010464848b5803e20943dd8799116a10725a8c5490a9e20ec8ba8b50a8db33cc546c83b16a114bea3685750af24bd4a3c854b0a5e14645464bb380162ecaa3cd46d0aea15e497a85490a962a1c2918a92a2eb45d423048b58f4a22d2a36d45116ce51b4a3a8d4307ea341aa3ac40d07f633ba6abcd57080e0fec6964d579a860fbc6ab546d8ae215e4987856696cf51b45b383fd1a8551b620983fb169951462b8854b0a9e49c41f2920328a2341c2098b42a8a310342078b669bd7123c33b86e90e352a862978738843f2a8410f460b9bd60b4c3055241801a4902386c86d0e1a081a0bcc74b0a76023c0bc54478a5e075a4fec9fd272b413c5b6531f89de4e524afd31f0256138248ec5950daa247241ec7eb0fd220f43af895ea883104c8474f1d85a63c72a19c6b30db54fee5578326a7d3416c85582bd1f593a067338e81057a3a5a9efd0731f460af482953d59b8a4f7c6f953d188f213829e2cf1b1e0e0af477453c1861e1992907c1b5035a483a538c5950d4917162e28a709597015c5655141a26a0fec8a053aba762062a9d0c08b0c0609629c8c15506e6065a9c7d47f07d217fc38e537d9fd20afc7dc5379816e005a9abc44d01993676a0680e482df11e46ce816ea67f413c8ee932e8f0b17dc2cd85b10766002c00683cd079e0fa421787850de21d0a990c595098219dc36a86a2a63f137c5b686b7054d264692d8571232649c437a8081006e2e1c04d926f032e12fc596462380fa26421eac5230c460f52989c7370db14bc62ae81a902dd48562ed9214a5d700e407f84bf023d1ea63d487d0a5bb16cc2ca91f725524b36300857aa577)))) (q (q (ReplayFast.packedGroup 6 0xe4c1069597135e1acc191942c812350d4452835f08ba116c04883152b2e26bc48586b317621b7467986db0b9e196c1bf9479194649e426088ce86bf50d4106835f1762024418a83932b2e33cc4858379205a418c1078fca86bf1f1c998862f2452363c98591c12b065552048d26b286a024443b820d072626bc359835f06461b721afc65b06bd21de106839303b205d4553831510ee26b4191902e976308341c98322935b4574a9d48778cca4c2c09a921e82eb30ec5e28f2918610246a1a88a5286a08341c983150646565c679837920c6328c09a9279012211040ba89a110ee26b20bac17513a90246831813521e602443318aa717621872679c9af0d661b6c36e8cf30b2a1a4c9995597939213d44e7559586ce23fa923d2130d3223bc39786b125ea1c6290fc9cf131e267c4e3924703d6487a1afc9af0d6627544ee835eab1b56344e78aa113a9564e398871c86bf0d7c4d455918b3618741d986ed001a1d02485c36906ce242aac6c315136949aea1a88a4a43f49ac0534ad5a43e0e0210ec1392b1a08741088ad4ab1f26d44c789c70616073c053926b072d563609c8aeb04262f5218cc319062a270aac5c1e9040a526e09c8e64a72b526c1bc4529a72a2aba093c529024d56268a992a51d81106620c90789d77063c0c88031273939be96b888286a30d540ac946d06a139b61c791c7002e070408282fa8ec71d8c7368e6e9b5b36b462c817f01c92c662cc8b191d75467e8cf86d6a83729d453d944714953aee97494e087df10241f784011d7516a678f85a8957b2af4a0d55878d7616fa736c7631cd956161958802ab0749444ee55819f5a4084108906aa0af3e9c84882bd20ad55fe1c681c0aafb22046fc493b9a4a1c6228bc517127555ee8e3832aaae735b438651298c3e471cab949fd8d7e27f46799128825b0e3c2bd86b923fa04b28d5c6010e8539de8d58e76aaf30c3c33055778022080a8d5c3ff2355206640c8aaeaaeb1404661932f155d55ce2d786c0aae34c0412b556f83f655aaab6cf0b05a6420aa9dc74903d204e40ec8d6d2a7555ae308861324ca53fa974c71325d155a678f94b4aacf1acc0995565a8621b72ab1cd25061d057e309815eaac307a409c820b1cc65292aafd3b1080a0fb4745554389b2132aa0aca23064d37062c58dc09f173e2c701511da82a4472a5dc0dd2a85520ea5d948305923dcaaaec5d10cae19742c9857b27ea17dc3d5555b8b261872aacc1b923da09d2aabc5d50b9e1b4c6a189dd06f14d0e04393429aff0e446bf800d0022005495b93caaaab096c98e85b32601554e19d82a50af217aaaa8ccc3064d282e1898a0aaa9f54ec1204f93844a08647c9554da38e0c8aaa5cf1f1fc955269719428aa8f471c194544fa89e1d22aa2c18729e9550e06b8ce90d4d2436089890c9cb71654388895686af0d5c3798e5aaa831654921869eaa7f12cc7bf553d810210faa9dc5b31e4154e678f8618aa6f164c9298aef0e26255aa9ac0350c45518ea318742aa6709a412055318e6e1b6aa97c0d50532040a37bc6f30dee1c226bdcd7b241154b62818d42a64f16c499354ef871a1d0c67994eeaa571cec0dd84e4aa471cbca915529a4a21b5aa93c6b70e853b361f68eccaa4b45fca1546179e3e185a97cd2f90db21ad4105539f81264e7aa8bc6012a2d548e30286b8a01f1be480751498b3245243524add8b322b72a90cdef013d547e0ac81c102020d5aa8ed24327d9536600894d88d6f47c41e786b725e9546e7908244aa330c6ca43824482e7043c0b955178686095aa8ac1ad037a0392a89c31b04952436087890caa2349bc101550f83b2062aa86c1e902721c4c9f79506aa1700dc2b883b2aa131cbc19f82faaa0f399479052cda59a041aa82ccbf054d540e07080d90381540630886130e2653fe35c8742a9fb1cbc19f82f6a9f70e4413891db00a253caa7cc0510411530600894c0a9ef3f6c7db82bf1dd943167cc806c9fb33f648628f40a9eb2e0c91354f39cca0822a78cce922e9257e91b895ea9df1bcc2bd54c18016530262dc54d18b54a6641d9299099d53b62bc825aa9d718bc1c8861329654cf669293129dbb4cf41ab8e5b8dee15ea252c4a509763b7272ace551cc2128c72d4341868205fc1be46bd82061322259c4b1096612b48b146b98d7a1ae42bd54e98c6e18cca73c53f061d53962ff8742a18b0aec86254e380ca027aa70c6d10e85537e9928764a9bb2fb413854db8bf215eaa6cc015026552de8fb818302fa52daa6bc0b908c953561a08087173129365268a50a9a71c4c3a14f2b81da06f479554d19e3e1872a67c73f0cc12ec62fb8bb09db73b6c1aa5263a4c61872a66d2510db134c66c38d30a9974794768425580fe456c12a54c9a62650f2820c5bb2081531e7a084ad2241531678f857aa98707a409c81c1238e3c82a60c01323a92d9e11e8b66a97f06cc0d5818ca97b1cbc36c4f6380fe3d8c9aa54bba9063bdaa5cd31708c951d62c985f928e93d8e03f8f63030201548f054b782660702a5ac59927fe187287cd0f905a63cc2a50c0fd28d94ffe30991490e1e52823f4cc1d0d8a4ffc3f454758c2e0e4413485b3296944fea3a913ea96b1774a59d2511a8520f636284af107a3072a58c037013552be9028d64a95b077c07554ab85c6521a7f4c2cb1fd152a66948664a94f) (q (ReplayFast.packedGroup 6 0x40960f4949a92b318944ac467586e619d2324c3910c911ab614286ac9ff702447fd436581220d927cec5f31f39408e7848fa305a641ca141c9b912960a0c4534ecd9d9a41aa80ed55f276242641fc8e8c992b32548824319859a0b3c7a1431786320c5a402c501100a1d9250fc4a9203912ce2598a1ea03b12bca9f4fcd812201ba5e2d4832875071633c8bc482e707140b94147828e4f9a7e1c2cf05723f0a20cd077083241ea7cac40d21490bde8e382f69dab41ec7f08227227515361f7916d1daa0fe48a943ef87de15327c9d5490bc53e467c88e9526523a327c8cf91210e10448544f91881610148474f899c3608947e94f298022081a641cc831f993b3683483f31d05399617084f29bcb2abc2804dada3f214026bfd30f049533ce6e3893499470fdc8874b63820a0702108c1390422085c5e54b5796ae10342078b6296af35d42088b56954b2a9409c4555802a05742aa4b05a0ca1014741485b85462c14152474b8e964a7442d4a39947225d2521c69d25c10d6e1ad8a4298b7187c2714b7989fa198431495628b5316a4701902304263eba4aac4c7020611b2192c38b064920fe2a889268a9b56249528ecc81230244935445d8c264bd4932854c82bf176c0af845d107e090a22ed4cf16f1057e332845d0ccd0246a1a809112aa057a5bcd43109fa53244388d24907f07a409c86130c224ffca66415f907e057a22ec62b2495057e935809112aa1174317815f0cc2363ca4f445d88ba49aa4d8cbdf04091176048845d12ab176c4a3445d82be1174ab2472d81c6036c0e0445d92aa117439681e90272057c5ef89b103f21ad4ab492f89363082c026824a92ab057c62d86668e5b2de40af824308bb1cb40af912b012225144aa8ca308ba26c44a74ca38cca04d4186906a8e5b02442208ca30e5a251a651c44102be2de462dcbf70cca1b64314949c96f3176c651415f82be49aa2f3c1e9027255ba22dcc5b0e85057e0af8ca30476116c0f481390bce50c4a1e84fd10e2558a2f3c5e702be328c11d845b03d204e432c86130c222ec241fd597245e26ba22dd26b02be328c11d85e708ba20fc2f3845d1946057c11d845b265e2f7c6794b479216273a586d1111aad179e2f3815f03be2d1c58682390476544c9b38749140e19925a3c1e9027201343a4926e8bcf057c0f4813905fa328c11c823b01d21d2453c8f952616199473293c7026a18b4105831f131e26d44e389d3039e029c3a885e6961b077c944815f161a4104998862f015a4c2c9778d7e961b07a409c886d26963e54732494da19a27ca485c9d5136a4604a23415f82be328c2ed926a8fa704343e9483f89fa50f43148b468fb7242c58689c48ec71acc4d74335848a251a0afc15f048a328a0afc76303be0784071815f0cca0c9c3168aa716f1057e9358667063a0c7c19a921302bd0cd60488665026a2514333860712aa0244a0587db107e1d2c1b481cf28120cd44a6894b286a4ee4a0b47638ec649aa08ac11505451d8e3b1845d1b5a18a43158b47ab2e2d1c4d74dad99461d8c22e845b287a36b430986112b2e377e92888ee9b5b328ca1e8bdf19c633ceacb89af12d21acc5a381bb1e3d2de64e789b509de26c44e589d5245e565a3b1d26b0cce328c90a910b026a1d8c363883b1ff11d8e36180eb026a18a4048863d24b233243b18b792762172c9c38b8c994702444a34c3b8f823e8c6e482191f1130c67d2922520392f1633b810a8f8718bc4b347c18f821f0c11282231bbd2ec692895290e1e1d0a552cc51041e2f52514c33f054928168178f912b0127f6005926f27de1c7a3e6d26f040d1c360498095002d16a67c98de5041e374a048c09124d50d7e09389e483fb0cfc541409181220e3c35a81fd0b9e0d7c43885a90e62195c69287168b53024435a838f06be21c40fe85cf0baa52ca1afc1fd01220d7c9d585a908ba1c3499787c68e1b16a404881fd08ba4b9c2e785d5041a27f44d745a9841a02440fe835f0b9e48a43e680e90e1a07f4048835f0cc618a43e68a7926724eac35a82fb0d0628a42d447cd812207f41af86631ef216a6a1a87c701210d7e2ea86b5071e53420fec0910d6a0e3c1af887103fa1984315956283fb02441af86b503fa1964919870f0dad07f61068665261607f492c81350c5a3afc6898a2717e62a9c812955e86bf02447e2835f088211742d48b3f0f9916a62d4809090ef0e049b883788f9b56344da47c796da26ba2d4c6b5071e16a20fec6650c5a04d4315809126163f1410680e905c207a4ab989b52b2a563a0bac2dd2a4902460ba8091041a1f32048c1750122270c27c81fc82eb0244106943502ea116cacb89af136a1acc552838b251244ac0ef87c70baa173c32d88771a8650d44d7845b0b9e196c35989dd06fe2814a1a89af2b2e037c689834d260e139243bc091286a05d44da912b135e116cacb8aa525121f1c2e79479246e1b5432d85d5041a077c1c586b31a86116c2ea85cf286a26bc359865b0e86495c4ee837f10ee28166d684e5037238bc4d6c12f273d21dea1a89af08b6037c68994491b96506401887d31de91f1e916869b25c22c642b34175a86a0244106835f0baa173cacb89af0d6626d41c5912b03be1b540ba8a05154a48dc55393e9026a5314331435f8cce2fdc33286d70c5218ac2cc8d250c39024693594350122) (ReplayFast.packedGroup 6 0x111616684448a9f153c74394412115153e2a7840d081e3a522a7d0b50a3b104474844458576415213dcc4d228508c67d28b8f20e9019e7e68445046200cc033827b0a3a0054045888f2661147628e8231006609ec5d59491267d14767e684450462019c13d89df1cf60f9c09a884684f708c47e680672276490401991d480cf09ec033844fa1523a3420990a484f73ddc118c067088a3f34118838b089e09ec037929126e23e3ca658575269e153c28e912a8a9f1d644f08951127e190c3c1451d8bf617fc6ab85de889f3e4413dc06f046252b40549371112d09ce2c98962846308c41a68fcd02ee01bc1c880ad0dc622f450b8969150108c645a806720d6319c7e68f91243e019c8358f91065a0c8c35a82179f9a2a8a033c4451f9a09ec10b944900661474033823124724a44a5693711992153c72042319f9a111413d8217289200cc28e8067141e3f34222827b042e39eca2480330a3a019c1399401108e194439b8ebf089a1b74118898684e73f34222827b042e39eca2480330a3a019ca4891e510b2294c3568231050a02b499b82730e6e2db436e8a6280cf4904033804d046235e4227923904ed147610b803304f63f343a294911756200c28e88b526e20c4442c48039d0610248364745842e00cca24827b1f9a019c02688030ab6113a28ec1e121890c562fb841c842f09ec7e6831528121d147c88217225649aa10bc7451f223f34222827b062a1474a0488b30abe113c8ce8217044650046458b511f2d1d167e68445249a0c5228ed24d1d4d0c5613d8fcd00de2c1418a9239141d0c566418b05069a01bc371827b1f9a0c549b89401108e19443a2844d14750c566418fcd0a3a0c52641cb0504f63f346418c950c96089c4bb4b0580de09ec2228f910bee3324a5688b516093af61c5884903b649fc95a4e419006216250bc34d0bca3b34026931e93bf17ec3018ebc92c749444b186da915f3e8c78482bb20a5225e5f984448a3b11147e6851d252252b40548cc917e615d47c88759269e192c50b89508a3b11147e6924117e63e443ac864b115e111c4ef427b888a3f34037949117561b8c28e832d04f639eca2494550ae2167444b8f8c8a3b157c0ef897f09d74664720851c84f701bc3718bab200e344c2228fcd065a0c8c99186b5278a13ac9f386d5099e50245b69401108e3dc413d8f90a8130d3487d85931f214f9e7e684451a2601bc1969323278a4f9ca00884702ee17ec31a830f12c63e429f3cfcd065a0c8c35a834d15463e429e2d1e51c322fcc99b86ad1f214ee634c8ef2a7630c3ca3687d2a75717eca7253938bf618d4a7353878a12131a93fc17d24fd4dc605794aca66304d475ed33702ed225e187884689d70e3c27548959d7a0ff48a5444f912a113c2268896a43b525c77482c91e3542861688fb49f8304d4a6081769dab0ae41678fc087af16141eb44eba43a13ac17d43a187423bca72fd3071f591116222932300dd111603786e3088a428473d944912d24dc472f92910f6251149984e5fa6e201bc22290a12892524476a8e5ea6730c3c9774ed59f9a04d40bb94c1266e0ec49b392a30c02449419181ff1a49397e99c937100de1b8c22290a11cf625a472f94491f9a05dc05680eb10ee0764a0b87db1a063b54221c44313f54cc69989416a6e34ce454f5367a46653ca99fc1df21894ce67bb90a1a03a0d3403786e3088a25a47e68a8125223222540d417149a0a1454044eb806213aca295059aada3e927d5cfab20b20af4850532981fe212287fc6971a85111699490ff088a4cce1a694491d994cc64f088bf07e6218287fc445069a3f349948ecd0bbe3f947684ecd89e6330c1948230888b43fc037901d1cf6397ca248fcd088a2db41948ecd2256219a87fd0ff2039289607e8a24a65301bc3719491009a4cfc98fc93519861cbca7953079e260b4c85552f98c0217f4a7052efa4660c8a229c453114d4b9ea2694e0a59f0e3c35a8f1e8fa71f4c9e2509da2da1b5a551c6dd0dae0c8c1c7916c953f2a8c84e8a9f1d29427620583f11d152a8e746909907fe42a254fc3f3213d170e2ba8d8f269d110e2218a9e888b3c8c5318445144d1126746909907fa4292222d09d089211142e18aa2a13b3a4c1f9909ca59325a44d75269884649a467152a5835610fa94ec38f29fd49ae09a8177266e5004a6550519cce3e9c1fc8faa9f1f3e3ca5647838f06414250bc21b142e10444305259886a0f62626cc4d27263a52626c3f724b11bd670c83e707ca1bd4a704a1d989a5002356c65110b2294c3568443143949661ff8e8699fb0d1c155ccfd0555495e98b92b91fcd283e50788bca3ab04d48ea8c1ea49715d42b885e0862b294c18a885888a7279422989e6a45f0f6421a93be911f50aca5646858e6e03ce398868510fd01d633680f300ea17b444744eb83b245d213dc65109d613d413d52258b2617842ba8fe4a43f3e747f2444988924c7a644c98f1912251a81cd03920de1b14839521590fe10f28e0d2af04e945b62cc9538857f416c85582bf1e2507c62b781f08a4f15e4293513b801e4b3a737c4931cdd443e84890a107f23a5a834c6d11e3e14fa7b1d0691d060fe48324b1396263d8a882c0d9259126de01f89b692b3073c4ac43ef88820fba817c5f72b212a9630894ea842308445524a298d0228a2128c0b104a1))) (q (ReplayFast.packedGroup 6 0x25ae6f7809892bb441c88184131d451f8e1f28940891325e42788972862f491424442858f82505a13ec96b04fa2572117c223045e3742096c597108904ae3f181e680db36641429225050a04ac048806d025a1e7469492a3293e17e491c94fb159e2cc41838df4825b01b4048812b050a164c2e78f710cba48e48f78b31035606b451391db159e37d418392cf025901b66cc812b01220a142c9865d25c648e48f78317166206ac0368df4850b0a146cccabd128d0a1614285971b3217842d987c1128d36660958091050a48e4598930f116a38846cc84131c390a160959239116a04ac6dd8e011c36116422092390b82251c4da89d1138e073c14291589c0304ac91c8e009c3704ac91c93231c0322cc5988d729b7704ac0489239166222d470b8e21081a38726b9c8b51be9357e70d813b1e71344e519901f257132a672b8e00992b0244a0f4c8b87ea427a2dcd32f0b71320e1d082a6989b0f3c7188ca8987716c421f4bf981221182513c5f90baa173c5648b630db5284e8d18a13144e420a5b1cbf906212d1e92193f08f834a1c61d87c11ff92c865aa857a960b1ae417c45b983de0f2459085b905f12bde38a861c957f0f3c008809115ee0f3a347c5b30d1d29c6010802b1b5d25c625784b11e852586937870c8d4b17f43008d2c8c8f1fac362947a8c7f0b3c87944dda4de4d2a188c6cf1a86490c538412b8256229210ed1f9237e137c27085bb23d104ae09581ff977226ba095cabf128e08744e781ff0b2a04ac04885cf16623874acb86930d324b844ea8d2d0a361bc44e6412b957e1b3c2ca8947043a273c0ff8dbb169a17842d985b1135e565c09594110d322b2c4e689d50a3638741099030825716c43678595264e191c09584c117921a947f884dc83ff0c4455f941712ea1acc27a82ff0dba25c44b085950d26357c31f920903de07fc95792cb29de178255fc8a5286626ba551c59721f52a061598fa094a702b416e4a3ba1f23f2a513c2c91f49287e1d082a8942f11045a34a13a346418a507d45127423c924f0c6df1fe52256a36923701fa1322295c87f086d145e290852b0a2d21e68c790e5095a3d623d4ca1f09651e5626987a882bb0574736454d859e284a1f7d13f1fc10c0643c83010f2a45842058ec080d70fbc2a6806b112922f645e8fee930b26e439c89e4917b458c15e90d2867b0b9419e81c082bb00540ae81c090f73b644c244438962125c7a641778e1e4a72035c40f1ce5019e037806707220e2c048817700ce0e3c1c5806b060e3142035d44d00cf019c03780df2646019c43d804f13c2512445e804b00de037c048802f1ae625a4a1c830f282e01ac513919908852786037806701be037443d8f9913c2513c1d249e180ce21ec027806f01223f0406f80dd1f3250348d78ff8917b2784037806701ba49544f0806700de037c2af806710f6013c45e49e180de019c06e887b009e037c0178d7323de02442f28cc32b0a13ca4efc0911d8a05da0acc1591db922fe0c2817f0381225e989933690071cdca9147c78ade4c0a2e1d0a11dd10e860808b628437024430d406d9166048c567406780da0e2c10d806700de344c80380e322ea0e8442442e999d2047a09fc2e9255101b609f821b00621f1c036421b80ce170c0378d13006635cc7bb813f2892200c22c94550ae2086a430c3b11911086e1f38947117e086c1ff88609007170c4019413009604fc1a692c89007170c0198d73266604fa3e3cfcd1f81170e03793250b851ab636f8ab88ca3467c19645c3ab2e170c992806e8b87200c033806f01b604fc7e6865122561ab44ef869b0d26170c8ae87c68b8701bc328912b027e3f340bb8fcd027e01bc328912b13be1ab480391b30b860c1c44b8ad31fb1170e7e6880300de277c34d869300ce036c2e191c093bf01bc328912b027e3f340bb86ad13be45740338fcd2792117a4efc8030ca21b7a3e3d1c102ed1ab609f834d0f8d1946401865100de3f141c5806701b604fc1a68fcd1a26117c35689878daa133a356c4cf0d361a4c356887f087d1946689813f069a0c8c1c78fcd1006019c09a865102ed258e97c853e8ca3117c32894e1099d25465b692ac917b330c19448979e7e3f5c15d90c29013166478f8808911f089c5c7413f9a2604fa2e1c5c32771057617d815d2595085e9d583e2827f085c803813f1d7a04fc45a8e8320da103c20990651eee41c209fc217200e2124033806f01c600c4036813f07163e641d0c17d074904fe10b90071092019c03780db01c600c4036804b23ce047c19683230d6a04fc6808bb723a215cca2a84c4842f085ca2a859d0ae6401c1d08859854e1f4a1d0c217289251542ce83a0842f085c2a743a1900609ce35a86d6842f085c447880300de019c0718fcd07421c541399289244a0c8c34886dd0d620e6442c42738e1e1a4435a82730dba2ba491942738b321b549678ef30aba484c387923310fe117a10bc8031f9a085c4cd86df28b6492c5aa8272842f401c4018fcd042e0c8c1c592252761085e7e6922510061ad40378fc5042d223e2a78803099e1a6c34c8fcd2772516464385f525ce21668288f63058e3bd2401c06700de038c2ae88a48f0746cc33c8759820a0404abf82a48e8b487481146ad8d361a4c36886f5275621fc29f94e121365114328cfe7270e2afa2efd3ab07d1) (q (ReplayFast.packedGroup 6 0x23026dbc401211d22660f58898910355f44408dcd041e37824cbcdb7132d36e62068db89ed310341fb8f6888fb005423e8c5a92bf2db44af4ac5974a2b12783c2b51e0d460e2cc9182930704d44c1878c93ff07cc9e448b193fe22c289dca250a293c4609a878d07221d0a500d1a50fa514be297810f1e2127fe9e98a00888b3c2c2228fa4812f005c89d80968a2b1454a364127824e14d44ff51a3a5ca17dca4083e6951b027401a8a8ca337513490f44b597be41a224ec4b5093a42c28ccc4d5176d463e98c94f904e1460e26a86a2a2fb16645f4869ea2c701ec05d51619b2a088473c5159a01e0b9c91f4ffd9ffa10fa8a2d08709623c4a880c4a1220118ee78f863a8d731ae41934f899f560ff47404a9d8a8215142a38a9c845f08bc7c448258f4620928a1c035023d448e0d5855ca023409410544a3a15a128c85b43199b623d441168eee858b448c18c82c50582404289fc085242944ee9ce810aa25f1754ac150f7871e55aa85dc61127fd3fd69e38bb28ee706d43b94fe9a7fa0b427f1c129217533f60438cfc9d73024430c45fd8c6a3ae2135c5fd04d53196048955c8ee7069c632451f81024e3a0fec73103f9145e3b985170a3d05b616891bb234105ae520816d02d639427f0d39d031d3a8608c8117002d290679890f702d23a82505ca0b14820a0490849058a4a24127edc13529ba1e32700d007086a495a1a4c3490e8536d609e81411b69041615382a5020a4af2684cd09274109ae13582dc8f7f1efc70087409fa70cb403642b985723e827aad2ed14774abc8ed43199fc60b248a242d185a23d5418c8fe91ddd0c6616282c31df90b4651d83191fb60b44776463f8c7e3fd416282c91fc118fe7fa863f1fa5448e89190f69eab0b1c16082c91ea944861d082a29c4b3d2c09d8e24a227443415243518bea0e348f18351221b0e3c1738f1e8f571eac21c8635079d43f659991db297e026287dc92309de247a4b3d1bf1fce259a87cca291bd2541a879cf9710fe1eaa872c2d31f59129e8568f17094e42da86bd1cf1d253f5e7eb90b2a1a74cbc8ee8fdc9faf380c7d7814b2129106620c8fd6a19f03fca3f50cb847e019a864d4d315dd43160c1817d1f3123c600788f094c74ca42624a2185ce0cfc3a14515871a0a8a0adc15b0a29239e51088e70502298a861c49921ad42ee5c48432a14308e4033508d809e230a1b2c0ad262e0d92844cfcd290d420e11d873ca0ef131477c84909f9b4c5c7e64e319c6202d405c83ca9b4336841aa86f3054d3f367e6932f0ade5222814cfb52052084c704506d9ede0fe47304dbb830236ea831c219041e374282ec0d9281d255e38789569df33be4267505586122e3c14a5015a0f6376685582cf1f59134668493be84db42ec80a84d11bb10456672927904da0452829c38b0636546a6e9c233044e374a732c2451cc941466c38f2088a3466c228844d11b940c67e6904e9b6f08cc1138dcc894b36dc06184a4958319dc33c86931581408e8449091093e422a805d3c90762118a803d31707b23f9a53dc1f704d252ca28dc51b14f53ffe122831f290d3e9e7d3908d045a37e27fec0b704153fc61718ce49fdf0adc2228fa081f7489c47680f901f6540a7eece6923f2521a7ebcfa520fe37dc83b8c070082522a7e7c5190a6224827e6d317265e22dc8be826e9f8b07cc1224e059c0a4cb48524e059c0a3a1c2008e8c9f8709141964fc190d63eb4853822d1bfd3bd6a748e9ba5da476a488cfaf216608b4701490f810a2fca1a5c2e505ce0d2c0db81c086b7243c488835a92cf413c101896700a210fa71ed1b5246e131a431ce3d1d363bd41fc8863057a432a7cec3c716d918ee31d87429f2f02cc9bc4f8f9e3e3f3c3a14f8d80a210f27b1c87f1d713d661f78bb71b4d3d3643f84629c6b38d42314e1f9c3e3d8275cc3c72b0d320613284e297af32045eb4ea5a1ba0fe474f4863a0ba3ae22c6cb730b1a218a6d3cea51b4d18ee812863a9e4b169c0234ef7a62211a277acfdd21920af48974d9ba7ae46ec3409404869707041a58a1e85f7471c17d4b2d9ffe0d3a29cc0131b3514b62968538918b017c4624a73a3f62cb228dc51b14e524f61958625a3f2249a29cc53922c6125c8c141cf839e0e76312839c9273055c287451f927a147c49c4edd8e5e1cdc22d4c839ce2433a067c08f019d2ad664182a5156a49e2641c35506a206cc55a8c829dab3e7489c4ec7899648dc43d4ea59daa3a92738cfc320220ad487447bf8bee1efa3acc759054d3956737887a8a9b1d0403543ef87de153480582d11ded17fe2ff925a951b0604a514163840a409437781e9027208141019511204a0044009816290eb3b7433343498c020d2454688748a2b1bc428a44a59caa12947388ec69dbb1f5c2304ed9a4ca1c62766c0430382316405980169d8b219c6284ec181064b7275fc0fd15052eb61e483cb0aea2eb275ec1350cc53ab688687169d474b843314e838f5614ac05b83ce9cf727745414e73a75638aa736c07b2a790c4e18989d29caf30948d585ea9c8318b49da4e1b810a0fa2700c08503813666921870f23e24bd24aec95d1b32103c20891209b333ab42068ea89947523c9b749739b3225cc2068ca29b77045c0bd8043002d3666883912107ea444a694c24100d9289e34a869d0af525ce88183fb21f9) (ReplayFast.packedGroup 6 0x186c1c3831b14020dbca5289fd0df6317c1db438792fe02448d29323223d094e18284cb0b6a0c7c129940d170618ec1228387048a02440fb91cf09aa0a9c43d463b97061d2401b809f00fe4af4151887a8b6b094c12292891209094e265863b284e0ddc377831f048a4094129955324260c3c1539337197d094e31d84cb284e0ddc37783050e924a5c03f82451b3e1d0c359831f204a16d48f18ca304a600dc53d90510b3d328e9f7809f00fe4a5a31dc4cb060a18ec3a482450e2640945008377064e469494b81f327f128063a481df24c2414a31dc245060a1d24265863b06360b8c175837715aa1bbc03f8d9f0e8518ee1828245064e077c9308d8f2a3229e405e9521006e38ea265c63b251218ec6518305048a0b8c9ba91a5224a0c3c3ed80910c36280468184cb110629da6f3c4cb0b89363e17181df24c243e2651c63b10f5280601b809f185201fc651463b860a0e040ef9427063649842af9063048a29e4a8c85bb8b7624d2226c9d1089a273a2dac1e12502418a050c0a10ca90e0ea8b83830e8502862da80a0883b015c09943058c7639f431d83050122091420e84d503e2541220ec305083a4a24122863b264a0c9c048861b09aa04141348763069118ee43d841d860a02445008245083a186c3898d8f05d6534c31d8de7026a10947804d8f860a02440f884d51402361ca878245083a3fec79080110026077c9fb8c4915a9280620e83050122038430d82451b1e0c6c18f82eb29a604d45004d8f9ff6002ca86441da00a091418280911b1e10747e29325246a0c9c048861b06ca09a4a6986b320a31c842e25005848a07d418280911f8a4c9422f80ad0122186c07084d50eb24c5c31c94d516b6534ca819013209a0c9c5c195669ff7269410585bb2191391e7e29235287e4cda5eec2e310f520be17187588d7b4144122452f85ca391c0e0434197ba403a182c34103be0e94182824500b216f4646834103be546450a80ad063650947618ffb0d7a554c9ba912124e64cdc2658883237a20bc691852e8d7b1f4c09a85010eca550c3a1430586820c6c0ef8245017a1af40119235060a43e41d24305860a1f4a35ec34103be509435e8efba526229235ec3410636077c12280bd0d7a3bec87c8e3a9df727f48fa46bd86820c6c12281f50d7a03640ef80bd1c7637a41d0950312be04ca35ec24503ea03641a0831b03be509401b93ef2a063bec35e895f291d1af6802939f0e1a1af44935005806e30a409a87d29ff700dc06c809126ca117c35e93e5262d3bee67b83409c7706943e986e500420c12672c4c9124d20be07080d9026a4cdc71d950309b6220c265882e93fb15bc2cf90051e41182e4e9899f253626d21a0d32506810e1e89294a486830e1c07080d9048a0bf4048834113fa0c7c89287190c1601647ff8e31273e333e3ed8d491dc1182e892830f0e32038406c82450882024422f905d199e025467293170c163802672d1252742328a667c7db170e346c267941a9947333c672887a93fb0d0477d460b9c7644844af926f19450d0612283411cd248b412291a50c150d061c380e101b20914aa89125061e27f40fa9337207e0e041a08ffb0e1a401c0818510a07f449438b49fd863e038406c824513fa0e0443b817f23f53b0e398903f266d27f607091e3012627f4048820b134a52942ba8ec320b947ee51195070489478e1bb940d07021bbca524387870e09146c391e303c22854482831f23f5478e1c382451c5e3bec9648e69172a4dd443d4efb848a24168d2887a870f09141c391a5120a02b4666837706760c3c99b4905870e09141718a291b0e24140f09506920b09141c391a51ffe38bc9644387870e3bec1c38fff12090e1e01182450c16116499783871401182e50091e30a0a190c30551fba24a541a77dcefb120b24143e94efba45a38c2482c023070f02f4182c1a50a0a0e1c3dd830502763bea298c5311209269e6a4887c91fb1f6c47c92bd06c20d9c4d348f991f223f28c6d18d202d00264ea899f001226a23aec0410eb947a60ec8a0ea3cf4eac66451e3812247128eec4eb07dd447e27589eaa0c71d24a8d4de3a0c6378a043c08725f2096a681cd03223d0c961c78324a3b33524840487d91fe27444c7887d13691a0689091bb0d0215e412c8354a3ab47c41e751cf8b3e3b622a6c9971f4d142e2a68300811310fc044850b036d46ae0489330a267024422f4907aa9e092a47cc8f9120d405e83e907507ea41e25cdd13313a1279e5cd89e684ab2ef412a85790eb1182e30590ed202e0aec7c1518580b2005a422c59d1089459656a834ea207440c25b8f3c9f1f02241f34f2793a223fc4da898f0fb6352443e4127824e0d7a285c50b07d12d0e2b78b429d871bb41f44e77a4ca1c6a723c087068e53b450f4e459c62401a71dc3472241383647f83671369374671d8dd1057a3832709cf2723b1378626c8f8e9b9b4e5c47748fb9cee23ea64ecc9d1d863b942068ede993b32748b2840f23093276209841122bd283e0488a0f01d12026397880886f750bc1bd45818b02327202dc2e300b533f67098dd7057a391a482c90513e5221e4438e44958f0e2c6c392352a21283e56380e492f707041d08cfc8a47273429189d482bb0e3c0ae48c9a9de3afa28ed0b50a3a422a460d277141e47420a2c97b028a124244cc8c91132)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6e079932522650d5e926806a81e70d5c07993250b3e372c37192c886af4c94acb80670b3e0d5c1ad9427167a035c033859f0bb208f41ad869323821a642499427041a024461f89b30d510d6e1ab80f300ce4c9411f835a890b0244275435b81220d6c24184eb17890d6ea71806686af03cc0339325047e024427583570c7e02442758093049a2f121abc59f0d9e03cc9928067047a08fc04880d70126019c032935d09d603743c19197049a384a079c0670b3e1764992806300ca02bc242808d01ba03cc3678357002a54bc62d8673242a1a4c2e243578b3e03cc24280670bb2509c2e9806300ca1a9c219870d00fa4ed403f90f326e604d4950867906b60d5c80b40f380ce08fc2cf848501e61a9ca9893b481e7019c0578063090a037400a808d2a5e167c03285d901e6211c6a8867281e71cdc50480f2890b02bc033859f047e2eac371949101d607645ec8ac12a62019c2cf8bd9002a211c339850b090a3542285d2750e120f742854ac18bb21b3c560927524864eac3844ac1958221fa5ecc0670d4e0c045ec80911fc933ee16490aa999f02446a44cb79672103c65b4b9b936a02445cd4cbfa4723e7c81e4ca3881a40da62fc06f00d930a62c994b324a52a262d88a8897a301045e84bdd806204da326c47925e21574397864c96271d0c173927884cf099c5894b999c623f9a562d24508b6124255bd4871f1a082a53dc65908b902ee02480ba9403013c9ed49fd878e139210ec4f30a02087417045fd8bfa11724d3d0072aee0fa24cac2051cc6562a4b0c2eb0409256698893548f933bdc04e46bd9cce36541168e928d0310fc700922e8b6b49bc820425581563672129c0371851039e12980e90076167c073825304aa0c7c04894f503b205ec92f861b03e239dc79085d90489094e01d859f01ce024434085b504a6076450a831f03e21af2129c59f00760ed424180e701221a0412985b5063e13548dd80910c3607c418f8d87048a4a2c1058b991c8d16d606c80e101f605ec67489610489094e048803b0b3e039c340831f120a16d40f881d904a51a062ec86d32a7116d601d80e70b3e241418f922d076a0914ab08a1503c226ba073c03b0122039c074874914f24c8c01a825529ea076455b809312fe2c8c2758da684ab551407440e78076167c07385d90da6174c11d831f284e16d476c82551b0e1a040ec818e8d031104048932508be4f2479342559db248f4048803501b2038407d809302f6540c6748e350c3e450c9e484c50d020954a31915b13661cc409a8ac48b6b00ec48287c90076167c48280e70bb248f4369942709060e041bb8b6f0dde177c2da8d56920b061c07d40e781ce03a448280e70076024c0bd8a791fea4d1c7509596920b039c01d94f501d11f2698891e881cf039c98881d90f92283a47ec0612586324a47dc9fb132a03bc4ac47c981ce076401d803501b21dcc0498ce9002e49bc12240e78b3e509c01d820d01f6039c47e80710926024405e91251b9a1f6c4828d49228e44b471387c9007e010481a913115be23ea482c3b525d600e4a299493223a320a47ec59f284e21de265838081cf03ec04880e71c691aa64da8b9b046118ee75089268b6b04d413d459fa64a22921aac74305d65292129ca150d7905d6048810f11f100ee0ac809102ea1764369953902b205d4369831f0bb2174c01d823b1db20d54717859f04a621ea2cfcd871a62509c0f08a1501ca479c2da81350b3e0d2443d43558bb2174c76c942701224c941aa874914f218ec0ec897f09d64604712463b8122333a1aac09101b2038422f93c90c760d5443d463b8fb6024422f93c90882269a0bac1590122529c4528159007605d47178d871a6202440f092930382285433880a9199209642cf871f0b6b1f6c742908107fe41e22cfc09111f223f40878ee11ca60ffc7a44155899e2ae201dc1550076077c2ae8a0e807700ec0ac80910b3e164ca9b87131726355a2cfc03b02b205540748e2f0122167c507845f03b20ddc37788a51aae10a4964459f9b0e07840c584cb86ee1bbc38b403b82b205542cf81df284e0394265803b28564ab467d8ab8899738bc265459f82aa38bc6c38877070206ac0c5415582aa509c9c1415582b205540ba85d30bb21b4c0488d431726140a0bac159264a4c3c7f9415582b208ec0488379070202540498155063e19c48e388772a1202b40ba4155870207640ac930f099e4c9419385d302aa29e479589690b8905561c08093012a4c3c267837902aa540c30f85c486fb4c441c0435786fa027c03f8356899702442cb85dd264e4ab220cc1e1015e116407643879e1a2722182c765245a17120acc30502b203a2129c8a5135e0c7c91b8b9482b30c141298159268e076404882450e9229e46b6897f070e02448ee4387a68e0dcc7f8911e86ab44843ac81550de609541aa43838d520eca0acc09104a6076418282451ada03b40ac838320c6521c2ba8cc9070e509c3c3918108310e1e77d8326870705645ee824482b30c1412981d91ada0914048861b017a056418f8fff13fa47d471d9375110613344e4415984a60c146b682450122186c05e838702b2363ca8c8e3a82b30244129861b070e167c04a8245060a0764076942b14f235b41938379234a0bac0fd838302b10e1e1298095048a0c140ec80ed0e9249bc6b68a790122) (ReplayFast.packedGroup 6 0x24f62e985d91db121f634887088e33445438c45678d2e1a442b34863a22244f2095c58b025520f62cb873c8bd717ac41e48499eda3da47ad83fb1ead211e1938e1106591ab638b91190d5920f69a1818a89472f2496986e90e2d1276811849d09451b9612180668d7b4a3c19346ada97a1c5a344c9ad236119fe39b873f223645b4ac945bb9f7609ac3a1424d8e3e16ec37684690cba368c262824d26522c822ddc4690e32197492388a4849b1184234871f099e3be426289330e36197436b92650cfe093483b8f9d064d09362ba8159074a54a442481a91cca16f42dd415990fa0564246824d0e1505660ac824d0d5a123435e806704724faa0acc93d0b26166412686ad10fa23a4246878d0b36056404e85730ae211044318651107a133c35e868911e215740d3819f0e26211c153831f0dca2aa20cfc19f11fd20f61da93db107924f6246824d10fa1e3490286bc90fb0934246936108d11af61268159013a123435e861a907b181c3c686bd0fb621f235ec5930b36166437e81711d2636547438e970d7a20f2356c1590b32164c2cd893d0d59218e1268862927b2c8453184ce8dcb2db46f091f8890f0e2c2438cee849b1b94126838b0b261664892830f0e861acca1380670f624d840ef81590b36251c17085c5158e03ec26746e5a70609362cc8593049a1b94474c38f28960c9a372c6e5049a12342cc859301ce0cb419186b521391b960ac859b0b32037c07180db127a4cec26787a9139109360ac859b0b32164c36f8b2101be038c06d893d267605520acc48d0c36093447486e503b2166c2cc85932622254c0c8920f03161c4c44389e102b24ce41964953849a1b94446824d11d21b940ec85990b2624f44a9897104e6167a4b8c32706461b5c35980e700c6036c0ea4953a62216642c989438dbe229249ec59b0b32164c1c78309289646e41938cb6849b23a4372848d0b32164c30d80df012a024c590893d2a6a093449986d712861cd438d494381be039cabd9502927b164c37280df1642123430d9311012a23a42cd85990ae6133c90781591286055c9f781511266123c36b893c9287024c04a954d2a0523a62468942911b361c443c15300cd146e4c2851b14e9218e24684688dcb123477b46898c3612362c9821d1642123401880910a0b019c09b8242891b16642cd84cf0b2608742cc86130cb2166c2b9848d0dbe1a2428289e88d13220c737923723a24dfc474450585a25214590809106fa01bc12182ef05da1d0ca7e837f24f60de2246c6df1392141437289d30d9625c210ec21d012219642b8848d27b60044024804b009e2e841da9311167a10fc1f493d1135d12965d988c2891b16642cd84cf0b2616642cd8573094a2724441848d245a2ae2252c09111e208721bec8f1054d0d2e1a58758843b0df4048859b0cb216642c9856f289a087459884a5128e265c17091eb110e06941138a8d1b26103c6e944a5a89a15cc29c82e1094a0a9c541827314420cb44a992932805129644680fd021228944be84a5129514e62b9856f0a72312210ec37d289a166c32c85990b2615cc10e922d04e60c8c344936110c644ec2e24689812225f45d982a702662a343e9421d81220df4a2686590b320cb410e897d013a4bec8de8b6915061f4a10ec37d01220cb42c9859b0b324d84194846109e6330c10e8fa705c21af4211937507f23eaa1bec59b0b32164c1228abf06fa34c434491a510c51a262c98d31157e0df412295130d11218e7409057081e40ca344c59b0c2619642cc856f114a274c4ea84570d12218a698c59301220df41229383064e07cc3824863a346443a1bec5930b3248b44d7859b0b2609142cc922d064209cc55f86130cb215cc2b7845723460df469891bb2302218a698cec71caa272255fc593048a024432c85990ae615bc4be8c491a622afca0f845e9a6302442b9809d1a62061c64a92990ec934c6048941f012211845d9809d12fa164c12286591a7e00d4a378f971a6210fa69fc0910ae6164c122897d1892166443d4d3183d204e401a818123c204fc8444abf81222ecc04e897d03d204e4916912504e62afc1aa8133017222fc7004b21849601b232bc5950e1e184432b92431641340e91b942f27b932c638f8fbb0e2d32ae266818d06e6474262dcfa12096406261fc45723e530e66f1925c97f304d4a1e878c97b307a409c90fe978b18bc6434b49a466559a59ed31108bf2fe422f4b3987221d0c608926503ee4c7258ec33f06fd2b06919911113dd2826190815e92ff115c918494180ce01b2433c5f70735211e12c8ad48de7019c07446a980ce03b2285c0d90ee6540a283cef10e8513461708946890f024401880350716361c0ef8e2f12fe141c07443d987160e3c43340f380ce01942cf85d90766019c079859f284e3e7a1adcd3f163a2d22079c0f301be019c2cf85d90ba608f40318065047e0d6c24384d10a162a247c283d88a171344048894129b61abc29386912a62350a268c309167252641fc8cb0890f03cc06f806700c608fc106848702720c2459c8bd51872314413083f9029a32c40228a891955121e079835b00ce08f49e4823f0b3e037ca138091090e1e1c81e4487843603cc1ad8067047e167c2e985d901be4c9404887632a9625042128d4287b3436c5b1808b0c0628cc26883d9002e494437982a1090d)) (q (ReplayFast.packedGroup 6 0xe2c1c4836d18ce06b48f78a390aa631ba1c4c65d035a47bc0dd81bd07220e2c04885db0712319c632850108f61d92147c4bb2609032611d883c8177089472440298daa179200dc59922a2321ca708adc80033f2400d902b0192438c14790eb042a169c0008e15003e1e7a000c28f00360004876884b0dc900067e487b3004a3a7c0148f2f005a435400080190ada006c815828f21d6169c10a85850192438c64f86410b8e21043ad87a523ae097c9c290d91b0a0f0486e841701021a3405d91af030253c23d9c01b20560a3c87585a71f92085406490e30f3f41841ebc3d70f6515b6048828f21d6032487190e92646154c547864b20c10a3e147856d21a90a3ea3e828e8b9703cc8b5456d81921ef2147c28f1e5e12b4874428fa0c20a3c06490e3003640ac7e4856d21aa16444db84051c2a3a7c079908c8adb0a3ca24856d21ba165c06490e323ea0fcc74f456d803640ac70a803f0192438c0658fc9041e327c3c290ed0b163922147cfc91e5e00a406490e3003640ac86c85ab008a41841078b8f21aa15b42c590ed2892385406580610ed61d6c3d28d851f7e437414790468adb3f2406490e321b2418400d902b041e2e3c86a8045069a512470a434d81963922064d061003640ac7e4820f019243b42c5856d21ba0d343cc88411066438486a8e9f261e2aec87590d90c862ca21a6c56d21ba0d347e480c921da006c815820f0f4a1c9486c8abb130915b606485cb21d90e5606f908c869b0324876834d0ada3a7a1a6c01b20560984823825f069a4e8486e434d819243b41a690eb0c86006c81585a704c2411c7e4858b041e0fdc86a8d6100fe3f2406490ed0b16006c815820f193e301c9a68e151e5e4eb43cf87731d410d3606489e121d9032600d902b01920d3412f826127f2411a1a6c01b205623841a6865d1f920e5486a88330f321e94064820f193e1c9486c938b0482039c3e448e1869a3f2400d902b072a435441987990f4a1ebc064820f01be00bc609904704c21c9442a90d9066e43721a6cfc9003640ac1ca90d510661e643d280c9041e43ac3b78e1501be00bc4258c130486411c1a682610e4a43623b7c5a710661e6c3af87990f4a16441079219196622121cac83b01930e5406490d4872b006c8158fc9041e20cc752879b0ebe335c87585a7256613dc447428fa3ca022c9e493f68193203c7bb8e1502763cba00dc8e1003643ac83080c90c8643b432590e3051e1dbc74f80c31c2a3ddc86a8fc91096431ca0e879b0ebe18f405e822708d248e41ca89ad21b251dc75249ada8ce22cc3619358872b006c87590610192190c876828f0ede3a7c0618e15109602f432590e30c7a11a491c839491c3006c87590610192190c876864b21c60a3c3b78e9f01863854425863d017a11a42319239262e1e323b7d061003643ac064864b21c6190c876828f05120a0431e80bd0ede027430d928f262252e44c6476f96b60274826861a8193032486a876f0f7b27a4871476f803643ac7e4858520c2089c06490d5171a1e6c3af8b2921b22b7c86e83f521d1032606490ed051e41847bb8e15018626b2064c9851f92006c87580c921b226c470a8033051e02f409b40c9930a032486e85cb87f643a2064c059051e02f48308abb21c603240658e9f1c2a00dc034428f8b9643b41478e15009a1dbc2b6920b1d3d1dbe00d90eb20c2172c87186671941172e1478e1510963ddc86a8fc920c2006c8758227171a1e6c3af90c7051e385436f86cb11c2172c9599467111e192c2d090d90926438c67184590ec90a3e64f805d051e006c12580e711450a3e7e4906100364d7c875401b957e38544ef8e9f20c23f24112801b0f7a298c86a85970186473491e800b1e5e0b1c863823b21064d2c31e825f051d006e83089df1d3e2afc70a80c31f9208943b78acf00364362567ca6321aa277c74f8c9f159e438c1f990dd0f0a15b48764acf80b216cc53190d5079e277c74f8c9f1576371c86e83ff21da197463f92950d661d0a531d06113be3a7c55f8e1501863f241128b8d0f421dbc752840521c6006c86c80591511006e020801a93bf2b3c5319061164e277c86c4985930a43524efc04113be3f241128591171a39243d080bd0fda02745e381871e5d2c9e02c8fc920c2089453185b3193e4cbc1e789470476431c9049487211202e403f82c71e5e2c9c8f081df1f3d2f1e7e48ae38b220072567ce15157f08f40334a6393c243b441d90d513d2438c32e8593210646824f4c40121d127864c289dfa61e43524d8c585045a2bc460349978d6a1b624c2c40d21d1212e4cb806f15c63f2411c90eb130a4184815884b0f4620cca0e90d5135b20ec74f4997935a265c83049ada1c603cc8758091194241824cbc067047240ac06f8f7721aa04d41d8898f1d4a09849d09046930b41841138985205608e44a34985a0c2169c4c287b321c5261683085a703d2089c2c285c70c7a118c45193c925a11dce1da804900161dcc0c08f9891e738a431e841708c50db64ef8ace86d30db41b488f290b747445e3885a8b87416486085c2891b019c4c2838b026a12341948d570bea556a25ad26f256d12364c283290c3604d43328997096a12342ba85f9231d12362469528896b261419481350716490c25a8a46932f26144d882e0930b0c749c149718822337a4a9c625064d) (q (ReplayFast.packedGroup 6 0x13da155d4491ebe011c2028f7280ef51247af804708063dca023c04728923d7a023c04701e60974106823d047e3bf478d8f031e8620cc3cc87a511e248142df8f67008a16ac39287d11f7e097c16c82db1e0a0004155833b074601da2dfc0f3009e0cdc461906c89ef164c614861484bb03cc037404781e6011c11e806e808f19747c194491ebe13dc32d8f1b0cba3e0ca248f5f0b7e3d9c78185f10b123bf407992410b56011478d820f005a2e34023879904be09843ad8f050c06097489789790dfe2e3a2f8c5ab008a2efc106823f0ba2175c77e8f43171a0fdc3cc8f6f0f4a1f447df82db1e0a00048fe8a328b7f19747c1833709ef0fdc7b744d7805e51ba118c65d2449088678182311cc20f5c7af883b1f0608842d3801f1be21e6c3af88eb1e350f5e00f82211be21e6c3af85a7171e13dc26b42319e0616fc1eb82311f06172c2088f5e8b972aec1ff8f6e8b7f08842d3803f003e37c43cc875b1ece345c0a542319e060f5c2c2823087af007c7b98f030442169c1eb8f1a8aa70abc000452588461b1a28cc01f00c100ee01d843382823d0a01dc65d00ba2efc219803b244910ce32e87c91cc2099675b8f1a8463084c1328f5f04622e3a132c01f0426079c3cd875f007e221405e82651f0249f479282811e350996987865d1cc20936234931102e108c63d48493269105de5ef8be90c3a536c2fb9089262e3ff2068c0d10c2651542b6824502ee19642f3861103d204e4a5a824b0766003c005923d01221454118867b03ee2a940cd83268463558443d4177a8aa091412583b300161994985862d134a0c7c171855b2ae9034621981770c2618442b6809101a208c4332826508c219ec28c824d27ee4e6c2928553032246c42bb8bb71d420914a14804f21361af2292c56d0c2618443898715253a54a435e424d886609341c5838f071a1cd41938377247509362b6817701a208c4332809104ca11842fe856d02ee034411886650122099430985bf1b32149412645bf8ada05dc068823104ca184c30885bf24a21402292c7150e4217c4994824484cb15b40bb80d104621994309861108ae4c442e582650ede14942dfc6130c22304434285bf0aa51dbe796824484cb0244132936116721c122e5c56d02ee0344118866508ae024428c8bf31e011466902824481a305dc06882318cb2087e09a8e0481a307a409c84330c261844249856d0cca52d406885cb25e9034630881e9027215b433294b5041a024481281f70e261bb43778ff10462024438280d125f6087a118c23101a2273c4e685191ce110ce2b684330cb21dbc389870f0dde090c2f38fe88edf10cc32c86130c2215b412181e9204a04e497a8a270b9749142f8443382ee15b462a8e04843f14c4641419f8322067a0bbc177043e024404e883b241d05de048809d0c2618440bb86590c5618b409a8a270aa6061c0bf8185262220ec9fa8cab057d05de048809d0c2618442b68ddf1076172c267843302ee1af22e5c83b0c2215b404886131bbe02749478bb3030e00d4750855328de01a42bb90cd0ede172c193817720ed1dbe2b68b208867024404e8bb312fa184c30884cf1b46131c5138ac50dda433481284331a5114c629888fe8d0b0ddc1bf838b29a5154e51385528b9706ec0c08def02620c9a1ecc03501350e26342843e852b31b461d85dc84fb103464540098012274a108d0bf205a43d449890f0837724040dd808d04221cd438d868b04f906ee14a947103750a56108873b261e1b5a0ddc21128b645a40dd81ad0e7612fc271855d0a0109f61c6838b13662f5a10fc21107160a5410f88e9027207a4121421f852a084451e821f012204e41c7873b07220e2c36b9485113209f4762432b857a313a14ac091006a0e2498783090136020414a8d3307ee35d214ac08d052a0c24108868b081a362c15e8c9a864b0e3c39d838b240d08464b0832511c251341088cbb17aa04e45758c510ede24aa192c8e104225134a3483d8842323841c7838b04221b541954211842203cc470806c8423084436a8961129908464708035064a255c2e5952b042249044ac8f2292c32384033495791c20c944a6c13903d234a24a4c30d149923868e58309041a023447090550952125c01a945d1ab5238624984c320a9215e988894c8caf166432b8956909738e42ca867725c120f64af92d6901b02b435447bd861e1b5c35886af0cca50c410e94da8107020c2dd47b381ce0cb23bfce23057a382a3aac0e704950d2e8fe834a8e9b501c95e464f8d32132220ac72f204a25821e9c2e70a29071e6f7807f05ca366a0dbc479285d0346451931111fe071c04e898f014611043038171036e115c4e88281185e03443a687550efa274c4da885715b248e4949864f128e01bc18e899522c106de9888171114623fc220860708c6271c32c86130c2210544e681b707a64e34406877f18124d844da41b78dda25240da81b708b6149692892ac882b149420a467b87221844309865916723b747189317279239145cc925703ee0584689837325ea0dc433d837a8f3f15b49e046418bb614022f8c5f1098915b632e855b08f6176c45244df9dba137a2a9c4bb0e36187225dc5f524c511ee32e859308f618741c483c10ab64444452447b8712024478f93150da6317a1e0c5931a0e2d5456485e2871319741c8813903d2) (ReplayFast.packedGroup 6 0x534392803d1512347a345c1bb0e6a0a620ddc33903761a2c59787358612103c637468b8e6a0e341c5868b0e7615b45ba473b83761c1c39a873b07163c42383c0f32a291a2e0dd83090e0e16545ab89f70e2a15b4a2c433986720c242078d6e867331d409c838d07221a2c5ae8c97184a310c130833913151c1e38389df83760a6249ecb550db9201e4038321127a03444ef493d8722158c6294807900e24f436b49df93be13540f8857b12663c7a4efc593136f449438d49ad9f2e10e2415c4bd105526561908bf8930b196caa04961a4b24ae247ec0410b5608647df48f591ea222a3b1c04111f914463b188a482372c2c4a3405b9cea016c76b84071dbd016e5ae89311576258472e803923963b9c15e82c9059e3a747558eb501fa257c0fe8985097e14442bc857328aa046c23f8d03292606c40d9805a823703f455983e90022046c0c194b705ca4aa2288c0fd03fa46ec2108bb70a222acc08d8183067926168e58ee7057a3a744b6c0fd0072047a4b0c96105a63b9a4b0c59d28aa300a498c93107f625841f8917907ee457c1ff8edf1ade25b48e59187120a0b3c8a0496d92620fec7bd83ff1dbe0fdc8af83f122f204ec71f80df0b962e9c4618b3d009210fc09a90b292c324c41fd900c929b06c40d481b907420b9495e82a2928735446d4493192623b3c2099172926324c48a7840d22e524c6498916f12863dac8019365098625348bb495981be255e3b993da929b34e448282cf2269250e801943905a645da498c3f1080e45ca495c1bb297521b62b6949e901b203443641bd9a8a5282041c1bd01050a6e01c829a8ee706ec3b94901871a547a47bc403194516d639d85b491d706ec546447d801e11f2474c1bb220923860dd91e087a71cdc1e948df863e019a454c6bb13f907f639a81fc9133304c0b5c09102d51f4610485770ade28ec10147bb830206ec670413f871e04fa3d7c87f1d050c462ca83108d6f1cec35b43518be60d422fdc5fb1ad11dbea8c824a8edb00d46dd476b8b3a2d1a08acd8102291d5e2bc911281f706ec07d474f86b23fba37fc59516c51af637783732475192e34c87168bfb1c547a7456397361c1227bc6650ada198a268c62d08bd095e12b825b2ab23b0223dc62d01224fd2219c3e9227e0f8a19ac3271f8a0cb20b5c16b066a4c8a132c0e7064505ae21980f3066a09942fc8c170c3611ec26880670472342427b93f904b20b74075801503b205ac193830f213a49d41e98483223d05ae2fc8265066a10cc30d847b09a213dc9fc81f1089a019c27b82dd01d6076412c8483063e08e46618c4d02d60fba27bc0670472018c07980ad07622b6c187955089a317e4944837104ae2d6c948447b886603cc132894288670cd42fc8fe50c36305c132874901d229e43aa8b2127f22d6c7fa92610dde0cb4268830f26cd0da609a8744866b05646b5432f86d225b41b388f682d722a49fd416782d6290475481671e790a5e05691c084cb16646b5424f88f6466a110c56d0cc903d62cd8a2a819315b48f940c5818a1d3c3a88a50818b2a443ab8a54808f0b8419a4023808e3e0478d80231ebe3bf43d4888e808f011c6df8efd1e36008c7af82250f522e3a03bc0df0f9100ee30d84d512fa364404e40238076008a01fc47f0a25008e03b80471b7e3bf40628221004600fc78180c90865031603b80471b7e165c110820d04261cf4781402380ee011c6df930f1cc203142cb83b3001e3bf4011822100c21dac3b687af0f3643847c182650ac613dc78280f5049e0a5c197800109aa0aa227bc0770b2e08846b5426580ee011c6df80bb1e35031611080bd018a11a47b9403b80763e0c03b930f0bf900ee03b80471b7e00ec2ad407784ca36fc03b8e6109ee037ca5745cb80664e1227bcf7300ee398441d8f83080e3dfa03bc0771ee609946df8f7708163e0a03bc2651b7e3bf47bb8f8300ee43843cd875f0b963d9c7c18f811dfa161459486431e3501de13280771b7d099678d82651cc213dc0658f731f0220ec7c186431dfa26c47b38abb0d7a3dba27bcf8104ca398441d8f830c8608cc02e8221177e13dc4bb80e71afd13de11088de84cb099427b8f6e84cb3e04061808d04ca2aec7b387bb1df9099602e82211ee603a432588de844308841328e6085ab010405d42219dfa088416a8f6e844308847c186bd87f63dfa342c45711490b563428f5f04420b546df863d261e3e0433389b115763d9a342c2211f0610347bf42218ada3c6c09a8efd0cca0b541108dbe84cb0b546df809104c90b6e0488bb285ab0b5416d8f5e85ab3ddc7c182d50bfb39842098f7e85ab51542b88f771f06011c04882d5009e012c7bf83fb080e3dbc7b9806f1a46496ca1e8457286224d216acf77008e0b5216dc3a90bfa3d9c34282db1cc11a160278091118517f677e8f5f008e3e0431e8f1b0be300b42c2822715e237c22dfc5830466474c71442db881e3dfa110cf810c7a26c41108f6705b62aec41d8f6f1cc213de1fe8f7e85b73d7c56f8f6f07ea3dfa155cd5700d901de1068066808f3bf403394491ebe011c7b9820d047a3c6c78188330f321d6c3d280771b963d9c02285ab1b0a3efc7b791e51e0901dea248f5f1e3608f478188330f321e943d7820d177e4f2403b8f830ada0aac73093f91e0a098439288551ece3dbc76585b10bee)))) (q (q (ReplayFast.packedGroup 6 0x2f2e5699528978f184c3088ace977f04d427b4bbd8086393a496c10f125928de073824086070c0c51b4333874a0ccc9f78bb194562a0a5cdc2e9006200d40724361812203cc07385e4828f0d840a3448b9c52010424544a783f607e49328354893f2e640cf4265894e099478a849f00452e6609a91db0f19132e265871e923324647ba802289ff53dc27f80230576000227fc2bd1e3912e627f81a489432df47dd4265894e128425c90b0827304e4132494d8272253212bc13904ad24f609c893c930b04e44c2444b8272112a174c13905d1071e09c81c68eab04e43aa47b382721eca32bc1390cad2e1e09c90c496fb04e4760450b8272142a5bac1391da90f0609c83c089bf04e426f4b638272555a25ac13909691a2609c868894f704e453d40e78272039a482c13912092d7609c8c28962704e45894b5782724752297c1390a5d0d2e09c834a867b04e419e435582720d525aac1392a59241e09c8906810f04e404349638272258a510c13914411f3609c87cc919304e44644145827205124bdc13912f52d1e09c95008f7f04e43df434982720d224b5c13912d51db609c876c956b04e455a4b3b827239ea59cc1391d7d0c5e09c8316965f04e47394b2982723b323b5c1390ed5137609c84dc862304e41884a1f8272287a44ac13911291bfe09c86fe8bbf04e42ef43a182720e82404c139101122fe09c88be964f04e484e4b0d82724eaa10bc139042d1bd609c86f4961704e49b34af1827245b2575c1391619255609c895488bb04e422e4add8272534a56dc13920d11cb609c872c95a704e48a4445b8272116a567c13917612b2609c8e5a958b04e4a8e4ab182725482556c1392a052aae09c9536951b04e4a934a858272541a541c13929e5298e09c94e0948304e4a884a3d827242ea51cc139296928ae09c926e93fb04e47fa49f782724cea4f4c13918b1010e09c804293c304e494249df827247c23c2c1390f09270609c9278936304e478f4559827215620eac13903a9264609c8a82931b04e46f749718272491247bc139248523ce09c8f20910b04e45aa4871827247da081c13902051dbe09c91748ec704e47cc4749827221c23a1c1391aad1cfe09c8d428e7704e49364735827234b2392c13919dd1c1e09c8ce88d4b04e43a141c182720702251c09126fa128c9b1468d94ca111c46b468b82721bb45aa4533849604e403686a10d4a1c249219533177914868778fcb15ea43d2134c13904d24a1228bc51715621484556853315550a064c788a305022742321c1052589185e95f91c08bfb4204742841120e916ee9579336855704e415545078dba176464844e982b21872251c67b08c1110e98b845e87e304e4317812311a602c42dd43cfa61615b491441d78a66075a1c8c2fd0db50e3e31783a71b4a406a1c6c62d28790e2e34c81390d6648b436d80f301cd0d7638b86ed0945006e09c801a850f08341438cc686b7083403382e0867305ac04e43318272164c36785d31e3e349430b43198632455c8a583fb22a50c6647b917107ea45ea184c3191ea20cc47a2930f1ca63d3c18484131ea50c6677783311e8a0cac1848f530b820ce46d8831906ba3d2c1c58e5321c20ffc3cc8f490eb62aec1ad88f31e8d0e2e1ae8f4b1e9e3bbc19c8db1003e170418c83091ea60cc47a28df10f321d6c8fa857107f63d2455d925b147e3d1a1aec3091ea6101c7a7435b867236c477783311e8a2aec4d88f4686730cc47a29455275a15c42ce833900460cc47a2832b06123d4c7a7871f0e02104c1fd8e531e921a34715900926224f442a4433986623d1419585ca86630c247a9840d1e9d0cae78583311b620cac777433181220c247a980f315a63d42195c3091ea6162c09a80bd00ba0cc4195933707620b547a3947700b216f47a48c8d079e565c1ff83f70a2211f47298f450e1a094a198c13906123d4c7a580e914f21d241f884031e923d145c3844b13210cae05e83091ea6162c16a8f4702823cc411280911c92221401e8eff290e16f4827831f191a08ec8e286431ea10c9609a870b266e158a184c3091b623ddc7a28f0b1e9e103c1fa84011ca63d247a5802f1132020469180df21fa1e2497d856286133c2c184883b1ca6030c09a88a302d64cdc944856286133c2c7a28309150a3bba184cf450926346c22184a90bfa39fa135c26b13810b0e01c9452855b0b0415682c31dd50a6636a8e3884d73294274876284c3092c122876f29562b52109c13904d6141a0ddc62f200106d62688468835b084ca0b41898b0a306a09cc38b0722158c09c8b7d1796062463d94950576313a0c4cbcb02720b4c5be41398272062463d4139a39604e20c4cbcb1a8a0caa0a6d449048104e60c4813918a205342e083248273062409c814d0b4e0c242c1838f07162f2c0168215291906261c8838b0ac505360a683090312314c66d82990e0e2cec0d68970831306ec0c481b504c206b44ef870684c3277c59741b5861202341fc84050e0e06b46308cd718cd06b61c8838b0ada1e320c4c38d0e7e04e40f481bb17da05340d681b507220e2c63a8c4304c226344c5833106ba325c47f8d45031106ee0dd8299811a277a0ddcb570611053634581bb06720c2409c81e9071a1cfc1c8838b05320234208870706da1e3410684f70ada0d6c5fe93bf106631143cc82610f4a) (q (ReplayFast.packedGroup 6 0xf5e02281211a0a33e41fd8ced004e2d0434483d722aa061c54843d78c1e01120c4c689004e04840c48b411a0a33e457983fb09ae33b20c4c045095e0622147c04b00921eea0c4c8330d12048402281891aee2c241478baf17ea0fdc69a9155030e0b3c66c428f824235dc1d6804500560fdc69a808124d234641eb8d7116ce309c3d3875b0fce0a3a0c4c121008a103458a8bff005a06246c190cb05923302344c6890d921c944f883ad02421ff24f8c027024220762068b648e4b0eb40138b5901be2c22344c81d075a009c09080450a8a29bc5a08d0519f22e4407080d90e0200d438387252442142c38f868913e12a466658bda94df29bc02284af004201142a28541183a06243f58141103e13ec361840d19720d846b84a6f8242011463c8c1d0fde1e8c5ff822517191ff606f87fc9067009c0908b65081a2d6240ec10d075a151c2a087a9099e20ca3fecb09081a2c52364c3ad004e2d0406f8af28783020403f83c088ab00840158ad0875b01140138b4f17d60b4c5d182bd059e323c9118cd0804f009c0908d550826353a013c02708220eb440e802725d611542098bae88ab011422a82d317e911562098026875b1b2401383ad082634d21d6c81d08aa009c0228abb14de0eb42098d19008a1324a3e8a90875b151497993ad075a358c3fe8b02952327ec6b84a8d83521572537c7f70ec24fcc2098d5c93e7151c2a08a9d08f22a6240ec027082633e2364c3ff004d115602284930d9212bc22a916919f11e9e2a385450f4d1ff6a358d148d9312ac02240278242009c6828045103a1ff469089f3162a27ec6c185970d9127ee2a285410d8a4f0c9d749f38242009c682881d0ffa348402285470a8a150402083bf0fee207c27d86c50276360ca3e8bba903b0484a2180448ffb04840138d05157635041fe8d768d93048401394551a090f2609d8bba804f04840228027095e1ff41fc8d831a821b2469083c9103a359a364c121008a1ff46c184af0a8a15045b987e70fd61d6c40f8c1709f62c5436490cb19810f262a385430b62108c1e48a6908f229923fec4af03110f0661e828d19d904861e087fd024227cc1fc83f516b127ce4c08b4093db19645c943c1878204845a587fd19da276e2078d34831315142a0818893030ff467c48999132315a3fec3c10242203c3fe8b9d163e0ff45d747fd808a04841e0857d05a62f9c1fe8bf4878304842a285410bee1ff45a789db19e2166c18a80f51eee40bc9a483b3160203445f5800b001a0f045f98d530c5a08b4546845b232a26024edc40f1a9d2766a0e8c6893af15b47f247fd93ae17dc669804502b2186463b86c52a521ff24ebc5f702b2226609a85470a8a150430c861d10ae1bb422d89d908ae27b242bc5470a8615044ed882588ae27ca3fec5470a8229bc22b8a908c8f2d3c6a7840f19e1088e1118c1a87af2dcc19cd217275d06263238b7282430ce40c4854107ae0484363924d104a4c5c3fe9323139d209663481210672493436383d70a82037c22c875515c231dc5e6822d12e91ff606f84590eaa302c4fd412187ae0ce430d883b0ffa16ac412812112062e423fec3d70ffa011419c861b0a8e150441284af1067275c22c89e4904b4c942a185450a8227b463889f28ffb20ec6958cf107ea353a1ebc33903120f5c30d87fd0d8e4c5c04e928f0f191ff604e85ab8a86150442b43d786721f2463443398a8232544e74189808a062444c8bcd006a0b4c5bf418982d615040c483d713f622b414483390c364a3c4df43d7a6220ce20c4c1350a8e15044e389cf08ae13da022c5470a8635643fe8d8d008a2c6c0c48b6b1076342c63e85ab0c7a19746c485bf1a4e14941eb8b5b0672273437c93448b5735643fe8d8d03122dac10a83d7989630146ac87fd1b1a06245b58c7d1076342c0228b1b0b2208946018b8d1a4e1e6429287f1051a351a10ac16b0f91062660281891a8e011458d82151a161644612804516361ff46c68d5915be3ef42118c330022393c1eb8d88842b1ff46c6880f004601149f0418987fa35f2022c5ab1ab21ff46c68045042a36240c48d471eee342c602802d05ae312c1468c7d104a20022d5cb6b0ffa36340c48d471eee0fe468542158b6219749d29253047e31cc36d4189980a01143fe8d8d1ab23ddc6858adf066e14946198d8916d608540c487a10fda30a451a4045980a349c3fe8d8d1ab23ddc68585470a8a30bc6c485930cba4aec61980450b560f143fd87a3106631f2617cd270ffa36347bb8d0b275e1d6c3f38a350ffa36347bb8d0b185312a46be4c259a4e300c63e47fd8ffa301260bc5470a8a4dda3fec7fd1a1610346be47fd982e007c2c587fd16d64c3c6c4822d198a35649878d890a8e1d6c7148d27157630923fecc170a8e15146148d2700821ff460b875318f930a66ac8abb07fe351a60bcb1b182e2dac61484111a1530a660b8b6b1ab251246c48c291a8e2aec6938c7d28425072399c5a50a8e151410a804503ce1ccc1e24c29982e0ffc5b54c17982e30966a383fb1af9305e6ac8c0981be135a601c02d0a8e1514112804103ce1ff639983be841f151c2a2820f0ff90d36020834c97fb54c42f98d25190d0a8e151936905492fe64d9901697db26cc40547bf86021efc0354bd7895210448c44bd583a6470a3abc3790eae21ea0d7cd49035d) (ReplayFast.packedGroup 6 0x15a433483c50ff61fdc3b3881f004a009c2a2854109f603dc0d18b91170a16749878bb528aa1b2c5688b8b2366312416c822398022dda0d1c027098632148da822b1a0103de01291430057009401388171721000e2a385430a8a125c07b847108de000c01540f78a8e151440987610fe61fac1de83bf0ac2155a015c0050aca30341df40258056009407b81a3081e2eba0d1c3dd075a0f2c11180250a8e068c126843b1ae2048468c8423175a3d843268a6488770094207802a83470eb41118027049a15b40d143dd81ee00941ebc4b109522eba1e5c541139d0f1e9ed824a81ef03dc1d6c02500560fe44ed4339a62201c216fc4a9197103de1268223004e16642fb833909820b7c07b8c8109be06a421183a98aba117a07bc5450a8229fc04882230056151c2a28457262203da19cc0270bee166419c8677258e2f24284845b25c22e4a19cc223004e0eb421283390fba17dc2cc83a90e1e116a1d4c223004e17dc2cc83a8875b17dc2cc8e1f07532b4c30a43398bee088c013859908ae3bcc0c9c70f03261a92126c025005610442078d768457009c2a1854509820f2a111c0250752191a0cec59d0bee0ebc2b6819d2772195a0d1c595067105a62d9865d14c2494c2fb887d227103de494808f11c9009611180250056151c2a185450a8203dc53e8a7f14ce116446c808f123e055c0ee818a81ef009407b8b91044600ac01385470a8615142a081a319f205a448d89231242116422b83fd082633b468283dd0b325164376822a834703dc111802b0a8e150467c81a3075a093453543ad81ee33e411180250056151c2a181dd0316055c534824d88460ff467641a3a62203dc6738025162e00ac01381430a8e150c0d187230a822a1c53587c502ae112c0c588dd03b629448e4824d0b3216546828cff17b65084870424d9152144a07bc223004a009c2a385430a8a15042ce80f7049a0eb45438a6b14fe1f140ab851310fe062c1e392a4875b4c4407b424d81ee2c5c01385430a8a2aec12681dd0316055c53e93e309c1093655d80f7162e009c2ce85430a8a15041d78a8727a229fa07bc02b004e1674a2a85430a8a0ebc1d993e30926003c12683ad15a22ebc5d480f7170a19e496582a7079750bc8fc8a7c81ef151c2a180f710422e5c55d83fd17390eb60b4813b161109362a185450a82248c48f864d1241088e0128cf11a9e2e8c01584ad04462c04a248d5317d609343cc89d8849b009c40893a317e2352a111c13b174500960138223005600942a38541139e271c21184290876115c1264025804e00941cdd1cb19cd009601380250447472c6784025804e0b540128595066e1fec3d182231a0a260432e8ced067351643878885181e0e6470f842511ed0cde3d38c1718322afc579422385aa0cdc57990cb194e2f6c2c5822318ad0cde16a8c570ea62f6a012c2d519fe16949d7875b10820cdc68280250f022bca19bc2d5004e16644c08ced0bee226216fc5f70736009a115c46908c64c44212845b123d009667f93af0ff61e8c2bf8bdb004a1ccc60d8c190456428465342d5a396009a144d3af182e2c3a015c02700562c7c14491cb16810a2614482d5168a0cdc5a982df075200ac58f8b4f004e151c2a18545164a28d43f387f110222c1c2378471166a15ac0038d011c7a0f6ca1791f91696108c54d428985aa2d145ac82df05110cde013802b163e130416f85430a8a1504a2f807100320594592859107561fac40f882709f62d64361853d0dfa1a8216ac2d505bf12a45ac42d585aa1d6c3f38a3516490b560158b1f0f4e305c9d78b2b159a18245af41898cde03dc23b402b85aa2d045ac881d05be2d2c5a785f7066e0b7c5a585f70312124c01587e710224e8c5a982d516822d3c0908b4508463ef41f1801108f20f2a015c2df16962d6416a8b41005606242498b4f081a2d942fb92ab066f334c5af42df96b20b541fa8b4085ab009c2ce945528ad0a265a7854705a906265ac8b4f0a8e12b40c48b4105122d7c0908b4505ab29941fa842316950a260c48b4116b212b40a1872b0a8e06640d187230a82515c07982d514ea299446b919526c2103453b8a4b0512493a16acb4f066e0fd45a54189a846009a090c339182901162fa8734804f009c16a8121163e15f40224121804e048416a8b65031201141eb8b530cd60b7c24993f316b22044380885d0b0251f45af42dfa2d2062216ac189006e4ea40c482df05aa0eb4090804513f612645d78bbb172e0fec55d8b9c893301140c483ad02420b4c24c8abb17ce2ffc1fd8bf48933011416989fb17c10b7e16a83ad03124c3c0908d83176a35c41fd8d3b0276302458742d5875a0624987895905be124c25f82d509322c0a16fd36503110b5616a8189008a373c40d875b10224fcc36442d5875a0b7c05e8189261e04840228d8318ee161c4988abb1a3a0b545fd42df875a0624987804505be2fec167890519b90b7e3448189008a45a424982de893301143358121161e2c5424c86c527e6204442e83bb16111b2697583ad0312256498781210a8a2c0c6b38d6328d6345455d8d2f07f63572344c04507ae2fbc1678b6919a90f5e97581898d1204841eb883303121b24206872507ea3502392c03528dd1b261eb88330d12062401a81211aee0fdc307d46f1a6906261eb8189027604845d7840d1775))) (q (ReplayFast.packedGroup 6 0x33c467c842b092a0ce454c406180060e6c0134053804e19dc26092c7000600944c684db0735001e0128027000e018401a84c100a6026405d8025006a009c26080ff1742005a05dc025004e130433b92c7000602044c684db1a320fd4686409983ba4c22029c025004e130407f8053013206048c84053804a009c07f8bc9006a000c03d8f97002e27cc02984a91a3102660128027098219dc96380bb006a048403e817b0131048601384c10cee4b1c00185410382136c68c84a913c902ee07f8035261205ec0c0870d285604bc0e04061800e2e8c03080bb07ae150c2a2854114fe10c454340bb804a037c2a38419138d018605d8003172e2e8c2a3854100c229aa05dc02700062e5c5d1800708d600942a385450176299c988842317122e7457283f5026d02ee00385470a8602ec534847907ae299205dc003172e2e8c030c423173a0fd45d74007800600940038b9700c242340038ba9092e000c5cb80270a8a150422a80bb176a04842ca85b109f61b0c2f18b71041a2bd205dc00715a22ea424b80bb02822e2a05dc0270a86151443987e70f4a2044238818901e22e148d982d905c6088a030c0071752125c0018b971746009401385450a82024406f845516fe048427d86c3007a2ed44478b70807b16540b240078006009c34387290e4615142a08061042a16440d181410432165401e8a350fce1fac3f88811103e13ec366886f02b61b0c42780bd012208ac00381651a29001e00181430e56151c2a187230a8a11c42378007000a15ac05d83db18ba318c329842314d908ae04880270b2a000c68881658b6217720adc215007a28d43f388110fe2009c10c8595004a00d400185470a8615140ad8d4b1a2211c423781890b62001c078856b0cd2323c311922107b615ec68092831a55056e01382190b2a085401280350006150c2a28541146a1f9c3f587f11022207c41384fb0d86059468a85b100ae17745448e4f02b620920b2c5470a861514238846f000e03c42b5866907b6009401a80270a861504913930d02ca1bf429e860e843308540308025006a009c2a385430a8a358c24b8a350c461f9c3f8881108e211bc0c4800701e215ac64c9221244e0f6c6808a73251a34ea0d1c0610346086401280f301be354a10cc091004a00d40018027161e2c0457c859501c203642d887070bba178436a82411b8e3f7459991848347000c012802704322c3c5808af90b62015c544904915fa0fdc58a856d0345015e00880568433000c9ed804f0432344202bd35500ae004c01a817b03022ca210cc02524021e2414793da842b2fac03080030a8a15045fd8be117de16c424b821515ae008409084fb0d8631fc5ff840d17e904862a185451036207c40887eb08de15941d5406180c204845f582158006009406f8a0117c104860308025006a1dcc0908d4b092e05a64478c68824347fc01240f7911e3172030c025004e150c2a280611606125c56b8a350fce2044238818901e203dc57340618b06008401e83ab0fce20440308025004e150c2a28bef08e206240788bd301ef450c680822b236501862c18021075620e43f7403d892e0862001c5450006018407b803d05121d6c3f381211606358c43985cd045a2fba090c121007a03dc22a806105121d6c3f381690b060f5c1d54169807a01845da813b161d04860138169004900f603080030772009401385470a8a00bc09082151ac62ed433b84c1258e03fc5b6828d0f4e0efc1de8c2b007a168400b820b00fe3a6c09a8c76851b018410a8bfb01ee1d6c3f38a35095235c210ac0f7275e1d6c3f38003042a2fbc51a82198952357210ac0f7275e1d6c3f38121004e085424984c1146a2dc210ac121042a0094017945d16e1085607b93af0eb61f9c0908a35095228445d7412181ee0184258812117f603dc258812100c228d43f3813d0eb632f43d390a1185503de1268027000633d401280f715e604ec5c88169806a517a07bc24d00c233fc9d780250fea1ffc1e08d6519e1018601380f702d219dc0308d550ada083e10a8ae9041d08565778044841f195c387873480c3009c030856d041d0116574859524a601142bd420f8b2a27b40f881a390121cd4929406181ee018410781a3162901861268d05004e165401280bd0122037c63c8b150042305c02087fb0ee2018410682190e7a30b2107c24d1a0a305c3ad87e70fea1ffc012820f1a820a346238c13006a2ffc5718bba841f0094a378035079105a607b80031ace000c1078b03182e1fd43ff87fb0ece15b46a58025004e08546358c4111fa0a3461081691a5d083e2b680031a96009c2ca802505ae4aec6208bef1842083c63540f781ee093416f8cf107ee34ac01280f309ad0b7e07b81a381e648146b28024826f2ebc01384c11ab903de00180f7081a16246ae8b090042305c3ad87e70756009c00e8baf2642050416f40f7849a00945798041182e1fec3fa87710ffe0f0409b81a307b203da0d1c0270b2a02f4048873d041a14645ed4137849a000c67a8af3004e34a499080f782762e42015c01f15fd000e001802701ee124c24a849b0056472c67c40f78006009407b88130fe61e9c0d1824d19e22e4460c813b15e600bc06f8136849b009c2ce91f50049068e40987f30006009c8e593af066e33fa07bc0030a8e150c2a293a3031211c4237800501e2) (q (ReplayFast.packedGroup 6 0x6d4230867b016e4f6c12285e72ac246a2097c665026a18b4487901c822f06e402088eb251e4c442348117121e02e43c68e04822f4c440208469037223ac03540f196624f5206bc0d712824a3c191832d0d6a093c36b40d781ae1c7c281894100ce010494780f1022e0c8c196923301f607f459888b327a903c606b850300824a3c07888b3050619841ae812d0a5903c638f835900ce01049479311025e252c4f289b9114e4cd43ec87cf01e2017c9ea412f81ae2504947832d25b60d7424e812d0dad035e06b8041251e046a07dc8632465035e3e980d706e64c448e880fb09264b6415191f90b8903ee06b837323a203ec947812f0c9e26e2097d311251e010406b835906e60a448e88bc1025e03ec0e981370fb21f3c32780f0826f0e5c99a830b129d04be45088ad113e22ac65a933481f74a3c196874481e30dcc4d58359052247443738bc113c5035e38f81910b86019c020928f116600947e940418082035c06c809301be076494780f1025e1a6407d817b0e0e1c343b68a2b108e34a207dc0f1025e1a5434c80fb0082035c06c8093012a07649479391143e04dc193832d0286070445f8151272e1c340fc82fa82874a3c078812f0d3204dc196832701ae010406f809120122b2451141378082035c078812f0d3a1a6406f806d01be02448db824a825f03ec02080d701b2024c04a928f0e3e22fc09780df238e04e2097c0d70082037c03680d701f6010403c80f101be1d54090d30f099d03ee078804101ae024494784d501f620ec2678093012a037c0c3850b238e04e40b640fb8082035c06c81d9012213540788093012a037c94793110e2a2bc443386990d3a19fc9cc90cd0e1a47d407d850b0eda44a44238b2081f707649cc809115e203ec35f846c81f702444338af109aa07c436084c709b24172078c04101ae036406f81d901224a3c9888b9b0cea03c49d984d5143e048457888092306166436880fa824305ac04887d3026a4cdc3d489e681e303c402080d70126025406c871f117e187c98885c481e3076433a804101ae0364049809501be024494780f1238e070445f8151273a19fc9cb92cb05f60bdc8c2820117b2211a078c0d7012a4db40ec804101b22e6c988876501e2055c0bf851f10923ac4166880a81e31a4434b804101ae03640ec8b9b01be4a3c988818d0e2203c407dc45f10fe1cd459040f18daa0c8c5318245255e281a06bc0f103b24c4406b8ccd1b0e02ac054818b1d42472c096830481af03c47bb80f303b24c4444380d725b62672078c1d901e246a40c78887199903c6078928f06e603ec2b1931702d64ae408340fb967a010207bd2c9114903c60788ccd00824c44057845e81e303c402081d901224c44033806301b63aec438817d0ede117c2a78f0103e213541ef81590af503c6446950e81d74c44acb404183b201045d5818b03b2010407580a90de603a40328bab0ec603c437180f728ba2f043df40f7a7b2005a078c1d9008203ac05480e917561d8ca878ea122d1035e8e5818a80f3061c38f4041824203dc07d804102d6294c8f2857123ea0c62020c121012a024407b80fb285603c406b80ab015a4a3c02091cd1c9e04bc3c38091017a411484990871bfe008484c807914ba1d741069224825f024c0488cc90bfe493470c86710e6a1c5a020c121015603ec048928f00820f342de856f0aea07c48fa8cc9025e46ac52e412f81ae0912020c12101ae03dc0ec928f008250e48fa856f0eaa2034023404181220c948539093210e37fc020822d1f5901060108583008202f4135412183b21aa4076809300c6025439d9311135d03ee0ec812081ef076498880f701f6048605786a901da04bc0bf8063015e024c04a81d90d4e1cec08187ab023a0482097c0931256054c0cb41219c563abc2ba947281f74c4424240f781d602bc24240bb8e2a0dcc26a80992622114204cd3e91f5a2edc983407d8cb201842fb862d24b603d410f40618bee184c11081350c5a4b841f18e191f1e496c23f800d076e3812029c59915ed00962b68024804f18444364025804e0094a544027804e014c36889b10daa166434892e1159d014e0298026804b009c012865914c61c3c029c5990da226c430e402580a6019c0138d29147a197432c859901222ecc30e85f50049014e0488bb3004e230c32e8659048a092c51c85f514c5009e048879f0cb2027432e8bb312fa1b5c0ac86df224a09cc3de952911861454308802720762e7c5a488eb0ead009e5858046804b092c5858d28800f165447b857a8007000c012800702762b5a001c00700a6009400182c715d9000e001807d004a014c58785b1004e1654003806109621b542f1820d171d01f6012800700c212c409d8ad7111e2b82012c07d004a2faa03ec07d000e0184258802502d2354a012c025072a000a03ec003009e009401780f300d1000e001805315f2001c03084b117c204f465690cb01ee3472030c003004a009c030943919cd0186012824d19e2014c1ca8af280a704ec003c025004e001c02994391721014e0038053004a060404c802680a7001c012808d004e150c0cc8061010201f403f84830126014c28791cb19e20f046768c3d10021ed442b85ab115627e44fa874710a9018601380610133472c67880fb004901860308025006a009c2a385410eda517c17482d519ea) (ReplayFast.packedGroup 6 0x11e95686bf01662db48fc91d10cf2042403e848f0caa10bc9978ecb1096011a03ed1f90cf2042494f871116da277c35f80b310961c5403e938908421a74a1b887f19c616e4130832c823b19e408e81570551047608e8157801e2a2a08ec11d0cf216740ab887f08c6056a0abc679054e16740598a2105de5154694411d82b619e4153815706e20cec2ce84210e2200e49709233016620ac1788803023a2acc1f281c108ae07920adc679054e167433c8ea3007204fc19d859d02be19e445b815706e21084388878d02ca48cc415811d0ab611440ad416590fe386454f415f827e1c4433c902505de15ec0598b0d026a2a7a0adc5312149055e2ce9202827f00e404e41378b2a22142f04133a04a081a08bc0a317a903ae359873e81af090c125804d202102ee82f8fb305763c62001c0030ed102ce38886a4807300e4075869901334c44452407d9046474203cc4450e9e3c1c7744041808242a46db90b4808301048438407211501062018f9480774d34758403980fa00ec06b80390132010408b82430496013403c956106d22d1a03cc15b0321010601c803b008201f49478078813300e403e803b01ae0104947850302da01e63c68744807300e404c8079008201f494781330f1a4c44232919d089d00e604c871f007200c40c1817d008202cc4788f96816704dc0e04039813201e402080d7007601f494781330f1a00e4006824b239a153a01cc0990e3e01e496d804100fa4a3c099878d0076035c05980390a9d02ce0c1817d02ae241c59182f6813301f4099803b01ae026409f817d03061c4c0af8243150a265c0598add017605645c940b394564c4435f82f3038202cc31d415f827e1c4c04c813300824c442c9888515562e4c56e8b5d0d661abc2fb84690f5d055e0c1817d170e2b0c483413fa23601f404c803b01ae010409f815f02ae164c2d88e7682af057c0ab8011078d057e21e84370e4a46a20abc2430496521c734805901aa47e209fc04102663bda04cc04100fa4a3c099878d007602641b98a1281334c44099804108ca01f4947878d233a135404c41338076035c020811704862f7412541178ada3ab203ec03b01ae01f439b85030c5e18cc88d8133022e4eec42981f30bd6466417a411780fa00ec09a86390c5e010494793112a6246e40dd919d20d501f606b811700fa04fc01d811700fa04cc06b815f26220344a6e81f708ba249a099c6ef15f5045e01d80d7277a07cc96d893306e6537203ed311114a01f41b9803b01ae27043568add29ba1acc734925725ca1b7c1b994dd00824c44a3a859323b606cc0d5811702d2062a08bd311008211a40c3923d00d501f638f81f112661c7c01d80d700824c4403e8e770bb21b6203ed25300fa1f242338191279207d41e3407d88a218fa01dc07d02ae059401d8133022e035c9478503031206ac3fc82748313062c3fc935280fb0594099928f064e010403e878d06e6045c98887d323a20b9c17284e319c9055e0b28373022e1c4c0ab873716261f4c0b2807d06e604cc06b8041251e3f6c3fc878c82af05940208add262206d403e816501771c4c020928f1e2202ea03ec165007604cc020928f2622055c30986110d722b7409a862d0cb201f49fa844882db3ab433041658076045c0c8403b822e0104947816502da0dcc0c4807b031a474401d818f123246b20c7d4b1099900ee0b68373031a47440c4803b25b60594099811700824c440c784cd032e11948e881b90856139c4934197a3a209942298e5e831f01eca58418d822e1f4c0c48165022e010494793110f1a02e48ce8a02831305b40b28133022e035c020928f117e0c9c17289830fa505b638f803b808205949478117007652fc38d86ef16b62e642e1403b8082059408b931106e61c4c01d8b1302d31f2422889ea807701040b28135022e4c443e4803b08a20afa0b2c133022e035c98881570c26184406893b302b61c4c0b281350cb201f47fc416588b614020adc15701ae03449d9804112fa4a3c49994bf223628b428f8deb1822395c44193190f2246320abc0d7027f3ab42818660826704cc09f8157026a2f1c988804101ae04fc0ab815b026a0c7c08b846907de27ac1b989c082b704d4220866508a1055e09f86d701ae045c187831f12660dcc4e087d2827f035c099856d0bb2174c3698b930e7d04ce09980d6825f28ac1224117822e1c7c020812f170e4f6a097c0d7022e04bc099d03f0bb2174c3698b54825f045c38f811701ae04cc756947d01ae04cc11d81170a06060c1b9807900824a3c097867104ad04be138812e82674a3c02080d7022e01e41b985030cc204cc01c817d03060914515871716721bb43758327106e04fc3c68e1b1f1240ca099c837025f1e342a7411781ae01049479311022e04bc0c1817d0e2621c40e081370266050ca0a4133838204dc18f8153048a28ac542813309461acc59341538ada17645c98742825f035c09789331362054c4eb824482a7035c0a9812f00824a3c98893db1742034440386bd08d211447ed8dd882a7010440780d7025e050c1228a01251e4f6c4788137223624cc19381bf186a3b4c5b688c10989050e2b694a6826f012c9ed412f81ae04bc020928f26224694193904d03f6446c87b84d508d211447ac412f81ae08ec4db4117901e01040dc80d7262223ac08b856d025e))))) (q (q (q (ReplayFast.packedGroup 6 0x24447f827d02cd04de0958137031104ae0c6812b026e05a47198dc701c24c942d680f3017a117c31c818f041a039c7d190671cb237d20c7c20709ba002c9f795350b8504ae09b8737072204dc0b480911c66371c99280f306c21794895820d031e46e40f98dc7264a16b439b812a831f02f43b290671bea2f44832418d826e4c9439b80f3012238bc0c683610bca33cc120418d81e604dc0b493250b5a0244a9880e714c2117c50784250c72077c2b1827a826f4c9409b863108bd05b603881d9173504de2d680f301221cc409b8e390b2a15ec33c8d250a7e0a648958169264a05b46918533026a2e945cf8bf882db15ec33b853f1c5e32042e24169a64a02440b682991fee117c318816882db03cc0488ff71c6e1cdc0b6418981e628da0c1c4cf139105b607386da82d316b439b8e370a0e4bca0b3c9cf039627420adc27b0bf63e42094c15b0122117c0949311174d04a6012805726fa056c22f8627003e02440b38245025226920b3c057004a50f20adc057004a0e32094d3110251015e02b8091176632540b3815b0b9e1754987882905561bc422f806d0e5e2cbc736843f013606e401a8969130e17120adc15b02cf32542684165806e4c3c9b686de82bf13144b8907680a301448b1415d80a20804050843e82af1d445ea4131874a0cb202bc09102ae23b40ae865b0122055c4ab815f003e04c436a80570b9e175439f818102f6061c98883a513d210ac0e0864923da410c598836d098a14b41af8e0280af1ac402b415fa61e47d48e5856f0dae015e02b815482af009427e809102ae4c4422b88d082af00940af8091036a21d4a1e930f02ae261c098cd29026201643978b0a82bf057c048897c82bf4d9404882db02ba007c2e785d50cb60c4441481550d4a2cec37885590a5a12e20aec2db2092056e012866082af00bc8b541558e5e1acc5ab413faae2096a098c5d5003e34a436d89e1206104ae2808cc30bde24d2024c049087d045e50d811711b9048e21e81b909c904761c0819e81431a9437885de803f176c452801f0bae15b40489311013a153ca24923d01423e2c2098e4d020b04ec6ca40a19c0e04ec78c401f803e175c91e80a125e6473400c930f0bb622942ed856d0ba20834988936111fe19147ea816707023ab4023812b1fb102862ed823b114a4d8404888a50aba06ac0918704803f007c05085db0bae01f4082893680fb024409f401f803e08ec11f85db0bae17440aa813500fa2294956936127f50416048809911d9007e2ed809102ae041400f8957023a12cc267815f0ec904760488105003e255c2eb85db023a04c47f1411d8122041400f89570ada212409e8972803f007c694410582ae028408e8d29020a056a08ec56d0bb608f408e415b8966133c0ae411d914a4ab40f7811c82af02440ad81051a52255c050815b020a34a401885db026a15b4048816502ba3be49e5815682cb12a42578bd71dc5056e0ad84cf0f5205760ae815f812215749b0801f0356048c3c8415d8bb61d920adc0a10bae176c048809d026300e449b40a18bb615b40488301014204c49068157914a4d8438241318bb615b40988c3f114901f60de807d119104ae31e86fd144e17a4095401f8bb6175c953823d020a08342b68acb02ae056c0a0801f02763cca00fc01f0b16079c3d087ed003a103479e415b82b6531c5c7910682b7056c1638f5c82b72e3c16384a91ef9055e0ab8e21058e36f20abc1571c3a103470b415782ae0b1c6dc4157827a36ca098c5db0bae4a9c2b68131023a117a098d32f0bb6254208ed23923722572082c131025a04142ed85d7254e15b408e895c8263047408285db0bae4a9c2b689d328064ab461f93110c9a48f424187e2823b176c1894105820a02449aa8015244e04162ed85d7254e174408293110c8104160bd8181006a0244082811d1af604c4594411da112099ca434105830205ec5158b6d020a18bc4794105806a2db41058b33219e005a050c56d0ba216542a78107026a23dc519403d808e4a2401e856f0b2a1a5c34e8327234a0cb405082e705ca018c032810502ba07843b2410580ca02bca158ce3053a216c554403d807a078445280a98d32565a050d1a51f8500f602380910cf2047401e870f02d6028455a910d1d7100f633c804701521e0c50f82e50dde07041a3803d1db6019a01ec0472b2600e405483a10f060b940e08d87244e19e450f81610dde20bc082804725120244919832d0d46091401e8b6d12a902a60d98105008e055c95e815b23a202bc05481b32599056e33c81b3008e055c95e82a9001e00e40dc8ab082af02a433c811d008e3bc438e41058cf2041408ec297015a20ba082c047251219e4082811d1a1e0c9c4bd8b7d0da2084a08ec10505ca2df417382130a5d0416023894d0072041401b8ab0820b00e40238679020a0b8c16192890122047434c86d511be0c7c481835b1b0e0cac4a292bd122d0476023882b033e47e42ae8a5e814321fc057834a80fb0b9c1778240808f1c4438a80470c9601f408e93252b2d01f63888715008e192c0ab92330cf21a5c97092af00fa04248e8883d0142123a03ec7110e2a011c325803900e201f20abc7110e2a011c32592370cf21a5c153800f076e46d403e4047808e19e438a81570d4638f42cf811c82af011c91b91b50d3a167403ec8791391) (q (ReplayFast.packedGroup 6 0x21c1cf855d041a015c033805305c2021c36980bf0162025c04180030daa0e7c06382ab1452083403382e1016a06e405780ab1c9e03da063c20d00ce0b845a685ad1fee031c216812b08cd031e106806705c21b5481488811c66031c62d866d057a37147c38f9b1f6630742f687e70fda1e4c3cb81ed1f523cac46240c7a46e46ec4a18de6817f014c106806705c2015c0638a29017e0aaa04bc053041a019c1708057010e0e7c04b80c7017e0d2a063c053018d02fe32d855f017d031e106806705c2021c00186d52052024406340bf85c2196c23d8c38812f014c106806705c2015c04380030daa0e7c04b80bf169a04ac3ac80b4818f019c598932a817f015c029820d00ce0b84043839f0696000c36a8097041a019c1cf80b501ca2414106806705c22d343ac87d2816b083403380f081632dd47b88adc812f014c02b80870abe0e7c1068067187203b42284087841a2502029c20d00ce01b4106805700060e7c029836f012e02c40d980bf010e1f4a058c20d00ae0e7c25a8bb1010e449204bca291bd22ec2043c20d00ae0e7c0298371021a0dbc03380030daa021c5d886f91222157488e40878da21b541b8836f073e08340338003068a058435294e91222157428b405380ae0e7c1068003022a031c01c80d90fa6043410686d500ce00e402b839f022a46fc0019257010e06cc0dc80b5015a53e40588bb10aea1bec1b189110316014c00b8481012d014e36a820d00ce00dc02986f504fa1532043c6d10daa46fc092800b0022004c5159419010e157477a85c4824b08243e885750bd50366106800300ae0e7c0638039237e05f45d88a2b0b6a290410486fb01b20d8ca08926703a903661068057073e000c063817d176212d489240c7822a0dfc0b180c70fa60ed403892b7208223ba063c6d101661a4434b92ae817f0ed42418a831f761f4202bc003041a0e9497d81ab00ae02fc1ad80c7076a120c104914d0fa1031e2e18bc300f102fe02b83a325f6000c36a820d017e08340338c312052170c9eb8089859e0ae202bc3a5034e4a4c02b834f1b4248dc6a889ae80af083400183a300ae031c36a92fb0112053c06c40898006015c04483a30daa4bec0928b7b029f120c2e141258746015c1d281a9034e1cc41a99237172a08340338003018e30c436a86d3252606ec128919b1fee48dc106806720521b0c44090c3024a0a9c51285c4824b19a415080170032163416787031f6502261d186d525f6022206cc0670556234c77840c787461b5497d80bfa56e02261da85c280af0e940d3820d06b6015c10282030aea004400982591b41015e106835b074a069c97d929300ce000c12880890412004c6d08d9f0a2a10d49458056811308341ad92fb2526019c00186b10b6e409491f86ef00af44744884003841a019c001805706b602fc09a80c712ce46fc55e8089074a069c0d581df183e4c5c92b8603203e03642bd85390d0103661ad820d237e04d435883490d0102268df8135073e036492b8205148210542ba81b3011103664b3837101b24c5c086c20514820facac540d98c064d0c1a18bb0818f04d402b86b513de0c743938a59246602cc93d8b1c817f000c02b862d0cca19841ad820d017e15d481285bd17be28e456086ed035902fe02b80030c5a19841ad820d017e0c742468aa5040902fe02b820d00ce1f92003c6cf161a001a02bc0bf0006083403380c703b6078c06c8469036a17542e78057063a2bac3a186f1223a04348df85a8821b083480392c10b51015e06c80bf018e078c23485cf0baa06d4001820d00ce043402b8d292582081c35a801102b9015e1d185cf0baa000c1068067071e015c98b410d8b9e175410680670f8246fc1c7904e81b3031c0f180bf0006083403380d90192114411740d9817e000c106831d01b1031e05f8003041a0e9c06380d9943a032414340c7874e0e9492a80bf00060834033813516620aac1188a29018e307c98b95590941031e36a85d50252069467e850d247a104420988bc817f000c1068067015e44ac0ef80ed01ca0e9409587431d8602446444003837a036459f8003037a036491c845f1d79015e9808196800703640de84fd041a0c7436980030f861d0c34789dd0c0204fa001c6d50da60c7417e80d90baa02440de84fd041a019c09a8ebd00ae2cc415589dd0de227040dd81a50a1a0434001889d1136227c0f582931bb9000e13c80c7017e262c4c48993070a04940a7800283770fc490640d9841a019c06c912b247206ec0e540d9837e083409a80d910c2118a06cc1bf041a118c0ee839f063a04d40338ac701b207943528ec3040629040bf825483cb1cbc20a904100160cca0eed293074a077c23341bf863a083403381f310d61b5461c92c10e7a498429c8b311ba106f61068067037a06fc0ee81e503e7157c27541e590d630e42c9908283bb44ac91c81cba33a08ba0dfcbbf037b4d8422f41bba25648e423341ad934e259a0d1c01f00d906660488c5e832f3eec155411983b24e64386819102323f820c7c01f0ccd0636847881521090626319863726264cf42cc8bc482cf05ac99b4137803e0912095c135031a4c942d6873701e60244095845f085204dc5308167007202540498d492832381c81381ad1f65059e992818d025604dc04885ad14c2348c0b484410c4203cc2e089471102) (ReplayFast.packedGroup 6 0x154007801501f2530c457813523b603ae13480be80ab165401f801f041a01548f681b9035206c42d985dd284a046c4578135062201cc07588f28237450c14d9221244e130447086991f6226cc29040eb80ee22bc4c1870d02e901d627f9221234100fe033803e80e716541348693147500fe8f6806c803315d42b880be801b003400c859728aa068a006c019007e48e400c859728aa01cc39e87c1001901ce01f93250b2e0ecc00c8075075e174c648857901d601cc00584630236266c36d814f246605545198fe70415046e2318597003201d41d785d3192215e4075923d261e1a6437f8735262e1bdc1bc878d033d03ae2cb81691e9901ce00c814c801b00642cb83af00ea00fc98884930766003c0068ff71546492c39e92510db650b49f1855d1c6a0cbc0d381a903562c1421f91b3060e0fa41bd8210807f01d400c859707660034234845f025600fc551924b0e7a436c92883e9075e5154a088284807f01d423494270ba6117c057812b003201cc2cb9455261e03ac98b8d87199a1bfc1d9800d075e00fc658911d07020b12075c9af00ea11a42cb83af247a4c3c1c58469284e158c08e9395032101d60b08019828a165c05f85ad254e006480580eb0aee1a7c1b082810b2e48f41d9800f01d6051405f85770b5a16bc34f807502361f4a03ac019028a165c07580bf0aee16b4953900b0d3e0d84234923d25261e342e14019828a03ac4c2801f0b2e48f40b18597028a02fc44283b3001e07f400f80910b624a9c0398019001a515491e930f00063eec5988dc51c0e36ac6ca8e091bb637ec6f98ded1b8201d20a2c5970766003ca2a923d0daa051400f865b00060aac0ae81638006170a0a2c6d501d601cc2cb9455247a420c0b180e7064211a4231931127920e040a285c282c7165c36a83b3001e515491e8ff700060aac2e180030daa05760fe87d2828b000c073899481d7165c1d9800b028a16c4824946501d602fa0a2c597028a4f8c36a80bf0aea137c956414580e6165c1d9800d02c6057405f857702c6165c1d9800d00e6057405f83610d1622942ba83e9028a007c2319123052905162cb83b3001a01cc0b1815d017e16bc1b092a70d162294352871f0aea1bbc30b800f03fa51542f2832900062cc48ca8f93155e32a40d4814482bb1d0c0ae8b6f0dd60fa20b1c0730a05057657590df264a032e2ae92a508c501ce0b181790b2e0ecc0ae8ae9075e1974065800f00e605844cd942d1b2e00e4442925129b617dc15390df26c21c6c2ae81a715a905e62cb83b302ba2ba400585b128ca02fc359873f00e5058e0a186d31362334a0b0c59728aa22420aec65d09a9053e23186db262e1ad4808413fa90e09a4844413380ce08e473c8e8928923a4c7338d3d1d2e0b4c3628e4d0b922104975875b0a963a3a092c13306b5046e352833f13210456977832c821b0b242a940f18072186a076c1f10b3612ec352809d26c215740d381ab01da03c438d849f24761daa078c71515aa443444a40ed813a166c1db92f7001e127c1e98ad481b311cc27d40c78b26092a05fc5e3003e177202bc62f00ae02fc3a185cf003e031c8c786010da6277409f40c78c5e015c04880bf0da62774575801f063a019c0018b6313662cc46fb40bf80ae025e00f819880af18bc97e8057018e025c05f85750ae215e42fc92cf1c1e463c0d59425070201c43ed89030611025e317866525fa036407687b101e20874190809681e303b406c92fd0c5e1b7c92a88f703563faa076c0c70c5e024402b808681b34bf4317805717bd031e31780d925fa1994436821d00ae54a40638bdf0a7d0366988862f0cca4bf42fc8442818f4bf43178665017e15d42b885790bf2383c98b81ab075102fe02b866510da08745e540b58146034c98d938c806700cc2824077817e394479e80c7017e394479e80d91dda02fc7288f09016a3cfca0e87990eb63cf48ef800d07fa01dc79b40b5817e394479e80b51e7203b47a0865d01e20ff418a8f3681e302fc72880c71e7903b605f8e5108263cf206cc4131e81032e10786950a4d01de03b8daf016a3ce455d8bf3147e3cd2063c40f1e6502fe05f8f331e7a02d479c80c707ea3cdc29286c70bee3cd420b80cb19a63cfa065c0771b5e02d479c8f0914e208cc2df848b0c7a02f43e440c79e7a02fc799840d1e8102fe79e80bf1e6e20ec1fd8f40817f02fca858e2a817f4c3c79f8f3d287220ec0118f410e021b7c3628b6f152d02d60638f33017e166c05a40bf817e3d0205ac0b51ca2031c8fa8f32816b02d46d78077019502d677680b51e7e031c79980d90b1e162c0118f41033a0fcc79b40d99e12089405a8f3f018e3ccc1a683f31e6a3cdc3c280cb88163d0205ac0c71e6611042e080b51e11031e2008f3c80ef3c2409a800300ee164c079823d003e35ac138828080ef3c247bb8f331e7e01dc79c80c70122328203bcf3f00ee024431e8f0900063ddc7998eed048617c40268f3515be3cdc1fc88c31ca101de7bb8f3300ee39442078f3c818f10141f68e5109ae3cda05ac0b51e823ce405fc4071e7902d679f8f39019608cc02e8dc30496224a055c0710045000e4a380ab26c202ac00188a48157046c0488374812f19848c785f90a7e54a2043c9d511fe26d40bc88a28107020c048817126f5020e30d91d880af2f1c5bc405380ae))) (q (ReplayFast.packedGroup 6 0x4712056c30f0c6218d429f40ab8c5e18ac3168f291c3101862fb861d00c2186204cc6a525461bfc36d4095803e0cb2039c09911fe274c4ea8fc7000613e40878173139e13c44e68101139645f432680aa80cb000c41a870b0077097c001820d026a02f40b3841f076202b499b80730072019404a823b2142039c01e83270726077c91a848720260a2c95c87b904a61e6c4248d37007502560328073007204d41d881e90006107c8958e0d0c1501960018073264a0192039c073012a33dc452409580e6229402a80730236000c09a83b103ea07a499b841f012207849408419142a274c4e889d50c1623a44e3918b06b21f6c3e586ab07aa2732039d325012a000c09a83b103ee4cdc02a807312c6039a039c055012a000c09a83b103ea4cdc0568073142a092c47089e1024101ce03980e100aa06a40018135266e059c125800d01ee51dc083407380aa076403980e929ea038a04ac0ad02da272409a83b1266e059c08e809511fe044408181e1083228549b291e51091040e09388ff022202447be84f501dd02560018135015a333404a810326da039c0b2410383b202b41d881f5199a1c3408189c902ce02440d7411d8006509c8508f9f022601da08dc1350006107c4cf4101803e2cfa07fd383284e0c74029894681d70244220935109d5039621c9393087902c6001802a8093165405f40418612233c16382b11f7100c60278048805700ac7898041006242ac69e802b1e2602c4072813d00ce08fc83540e5805603947d69087228a02c4850835b171d02c60158f13008304ec6ff403180564394789402b8162203c07593e90056429c07590ab0d8a42a4058804100623eb42c280ff097e428c852866b0776219442f87a30ebe43846498e8d212604046ff804f0586488c08c85ca820300ac85380eb21561b1401890a9016203fc85284bf214619ac1dd88650f46301c7d640ff92da02c2075d1cb016300ac02080311f5a2e3c8434041841a019c7e040318062421c25490a4806300c485584ab214900c6249884480570104851802b092a4292015c031219602c40188fad28fa421c2c88041214637fc51a87ef0f4603ac83d82b520b62d84015902081d71f9c40886d50b2a040482d847501d6424a018d06b006205046ff4031a0d602c42ca804121463eb401882af0582416c83d80fd0cf246d44218f5505b247e45a88673204228143ca909281630104a3e84c513910106058811d008102c607f856d02364c849f490150d0646ec1e980b1063e2aaa08ec4bf0259046e8358fad19f6042e2b6803e81cb03947894109a5561b1461b4101808e2472075c5b1017d039683582c71f59038e6da8d5e81bb124c78692d30939036e58893b72555030e2c980be815301c448a8076813f01d4706405580aa4c942cf80f303fd015602a859e80eb00e48c0405580aa019c19090a100ea04d41d8856280eb0244992844d008a019c8548ccf00cb26bc1c5959680ab237c033832121420bf4992844108be4f2402a890b0122268447d89be80ab00e499280670642011405484ca808b4c94048861b00723ddc0b584d500ce011402a806501b6038c4fb88a50642237c34c838b0eb221ec1bb87131202403c9e74065812207c430d8f7702d61354033806300ca01d404f874d089a3d641cc806a813f019c7bb8075013e2eac0b580450122186c01c806515aa514c390409fa95a4dc4487806a80eb015402280910c3600e40338065013e0374558807511be0e2ca6c40758122186c01c806700ca037455894f500aa01147bb8ec9064e1c849444055808a019c079824300aa2292039c0910899015604881f10c3605ac033806301e6015434c88970415011604881f102d6019c03180f3008a090c3b280550416062499b40558d6a2bc44cb40458eca05ac8508caf0122135430d80450072237c02a82a500e61b44578407386ee01c443d40558122186c01c80711eee05ac26a806700c6019432186ef0aaa1c5404f94070d4e45940848d030202220c3a0872d13ce4072022c06703be50943b2403f841e296c348852680274fd47208450800f00fc0038013256e08348ae8044807f00fc02a859500264adc2d9820b001e02fc1db86cf0d2609a425e853f00e626c458692af0366181408586f71785015600791cd22ba2b2c00992b7041a001c03b82d3171e4422022c077159604ec5c78e16800f001c03b80450b2e0152022c007092601dc00783b700a9001e2498077007e001c0e281511205001e249800f12b616542d9801304164abc03a92b7003e16542d980bf008a001c08340758026165424985b30416003c01f8075255e030c05f813f1e761cd44b486f1062d030e2ca83b680eb01d401f800f038a069c0a8896a80eb004c2d9820b00ea039406185950b66004c105915d007e361c0e280eb0b75030e03b80c3220612dc88040c3815a030c08140e58926003c4ad40c383b22e0a03ac493001e256c03b80559c5a042427f403f807e01548f681a905da16cc0dc83a1054e19f42b98783003e1b6c2ee4055807e06a403a8595003e16cc0dc91ed047a01542ee942501ca0cc406188af01f20a6c4ae40c3826a27845cc4075a3da00fc11e805527be01d40d481b901ca228a03ac075118e030c74c82bd1cd501d63bf8dc880ab47b402a84ff01f201d202ad1ed037206a40d885b30b2a) (q (ReplayFast.packedGroup 6 0x18649888d6b00d60274949855b08c604fc51893170f1a05c4742406b8ab64c9407586190bee4c446b5809d08c64c5c3c6806b26923c02035c6190bee186c03580eb26220ddc32a8d6b25d22e4c26a80890136054c91680ed02bd026e1bb89b10bee02245558327221a1afc175917f15aa12440d9838901362d5a07cc78d1d0a41d4207907c81d74d8441a808881bf03443b24089811204ac06f40898112489407580df01f21a649b0865081f30224912800301be4c449a48071164e1b441c340eb8c3602262b680df0ab61964044894681bf03e406f846901d602c207cc0eb000603e4015408980ce000c1ad808900a503e608c80f900a7014c19440f980ce093c08c811f01d6000c07c808985d60b8c4d884e9147a2b74044826c823f093c1ad811981d6000c07c824f02b204643088acf09e504660ac861d136233aca0b40f98cb200aa079c04f16ad03ae55380df08a21104316822081cb28c437787da81bf037c033809101d2039407540df81e2024406f40eb846203fc0b5844105fa181c657835b12ee000c4a281cf127d03960338d871c5e05ac0f883650f9a413c0f080f681bf466c0f8940d00ce03fc065820720822c9c19a40cb86b6251a05ec6eb0dd21c24a5e40a1954e00aa04dc04f0489022e03280bc807f007c01f406b8e2a18742f98715163245f2030c0df222d00be07984a5219600bc09a85ad00c2512455f815a805f0184017944901e648e455f92051a9a022c03584630f1a3e42045c0f3005e48e455f93c90f1a0184a248cbe80d7402c13893c929950186017855b005e4894079823f00c2050c30d859303e21cfc639924d019501862c985ad17fa31b2017c06101e600bc04d80f324090186072815100ce00ac03585d90ba60184a248ed101e6481409a851101410186033806b0bb20544a24806080d70544a24835701150186030806a811705440728067005608fc11e80f328923b440458d791d4e239c0f78a0a81173b440798085011609bc05e40e581e6114206fc27d031901a60348be2812b1b4c4ee40938ada024c00f80030122027404a80dd801a153a04ac0910126027400f8003012a4bcc70240958ada04f404a80910126027400f80031c09025600f800328fa058a049c039003e000c048856d2196024c36a8b311c0e37dc7598e0881274bec04a4081a24e1b7c4bc407f8b5e030a011d1f916da136487b8c111f3a474440c400189fe0004164802280f703fc8954069832a4d02031c7490dde3044315893a80a31f1c2d785ad0165005e7e88233044e375a009c1810aba05a4034818102f628ac03d8013006a0bf40498ea1002e0ba4a2e807f00c60c9c6a894d700721104028820b1176109c2b7857706c624e48c980dd0a35018e0c0817b00d228ac04980351d42018c18f808080ff06040bd80691456024c01a8ea102d2004c094807e812705a403180690476060411c807b00262634511846902520c9a03fc081064d01a603d817b030200d403f876300d101fe03193cd00c604dc122807f002601ec234407fa61e00e430d803500f6026c01c803500f651bc0c3807f029a2cb45f64081a8ba189203dc063002605ec0c0803501262ab406f80e7007203e430f91c7002e107451582450daa4c3419393611009018e009817b006a018c03d8aad238e551c4a3805380a60c8a03dc3d900c7004c0318181030e04c2031c093262204a42344013830e05ec0c08035268e047c9cc81690102004c03180eb065a0c8c0728161038201ec8e340eb8102047c0bd818101d60464075812f01020604511898c81d7018c0c38181023e4e640bd80ea825f018c009808102d2061c0c0811f273205ec193812f00f61dba097c169023e0c9c0318013010204bc03dc0e500f601fc0bc412f823e02040bd8181023304bc7504063830e047c9a3817b006a046404989fd0c3e26ba009d3470026019c0be811f010205a4009832d01ca4d1c2284013810205a40c38181023e4e649a3817b006a018c00980eba40a1dba009c035030205ec0c39347023e05a40408063025e004c75040e5804a392c32f86930d364b82031d399023250ac0318043108e03945534081a68e0604865817501d602048658175268e007c2284081a19605d408f934702fa0204009876c82fb06040754081806a06040bd8187023e4e640b483230102432c0ba934702fa4672040c9ad1f2e02048e381c082fb432c0ba934707b201ec040884d154d05d6058811f005605f409a817482fb05a49a395510daa039c00f870b005505d60bd81810eda4ed45de411f82ea00d4a2e811f1aa24d1c2e24175806a51740ba4179973200aa0bad34712a605a60c392fa82cf00940948666821f043c0364165800604d4885807282c701e448e85c282c34bb47cb827702210576228802a82ab019477d878c811302248d3415181e611a20a7c6b1127905360c081c6828b1cbc35b41418ade3d8a09fc5f906a1008e15982cb1dd500060118001056213fa02dcee500b6327209ec7190cc61a54521412d88d200aa095d3610659049e0cd883682430de401c8376823b03fc19340db8b06036a08dc01f01a21982078c09101e10446233919d005504369ef810d15023ed2087c01f0495012611d80e70daa012419387c7007a50a2083c0e30e15040e00f846281c700ec2b140e1a472229205ec8b110a2) (ReplayFast.packedGroup 6 0x1afc02085e70079011673480448083002c02785b90ada27fc025804101da47e49048d7b0d0601642bd85f7109a06cc9c082a880b3002c2b68bf7158602442cc80c727b60b42027c041012201142de8e69265e521c844862d017217e422e84e9109a17e40058be90c3a25841be80c680830164035804f00ca15b4048800b1ef201cc02285bd1cd24cbc0208bb92436434c07a93db1baa1d92039c14515b901ae2b6804880cb15b4005806500b201ac734824880d751cc73180f280cb016432c806515ba00f2032c6bb14f613a42fc800b0ada1afc844824280b3019c0504045801615b412140418ada4cbc31684d915ba016400586dd0122092c90280d5001645f401fc0090e8900f64d884e8804700fc1254001801600f440780010046010438a861a807b3ddc005810e80770104011c2ad00ee0b3415b8fb680130024071807b00130024011800280131c2c0048002804700242b1801f0c5e008c01c811b0cc201f447f89c90016009c32281710a6e3aa2011c56300ae01ca004c009004640ec56c8a091146273c47f8a4513a9008e004801f00f22cfa004c03b007a00244e7929306e20dbc4e988ff13aa05cc9568ab9036e2732004c03d004626a400488ff1146274c060899e801300e4004403d80762b644e740238076266418d9239004500ee4169425035606a401d8551026a0a0413a932f01ed00ee09a828100d64c5c9b08065114a144404c402393462a3a00dc0d1007a00ec022801b004600e44344023804602bc99289e4804700f400d84cf015202b4aca803b0046006ca7a85fd015a53d401d804500f6008c00d83770dde40f4056807b264a074401e80a900760154220809101ce04e43d9811504e618842e08f6513a102be01e80a900760114011801b088244dc38f89c91df2133c910854e807b02a401d80450882167c34c80d1007a44dc4e4403d81a201142cf80390d3201c4054807b0046006c99280af2b2a02f4184803d0da20ddc0598849017e1f52068c30d015102fe7c2900e817b01c403b80af822624b2056c039008902a603d89b4807701ec04889d1264a00ec4848045007223e405484ef1376000c27c84f513860e2c4f340a9861a4d5a04dc01329e9011603d80e300f63e7c022802320e202444e8804500f6006c992844101de026c832404585fa01ec9928a168047024400580a9015a008ca138aab0341008e005821b015202b401f85930046006c04884cf098a050c26a81f1249a0e2c05e8b37008a39da054c00b00aa092c056402380160154056824b29be02b4011800b007e44ac99294331291008e992845f02d6002c057931702da01dc078800b2256181c99284410122074401180a9121a09fc1ce40ad80aa0286005806c813718342068739138902267d990bd05a63c6200dc00d264a117c04482fd01fe026c05f943927c6508c0568a630dc21a64343932508be02bc02a8a0f199a38bc3ed81c3172a4c94050801a817f026c04480ff001a0154073919e814329342a490fb264a1104048860d03ae2a3a04dc08901fe01543d9809b27c64c946d6409b823a022200bc0171c85022600680551641020e125897880f3002c0704051888e4e9a024c00b049500a636a8595017e4a9c028807900161f1c014804901264f240419361264a1c74006809d01ca03e2041c0510daa165405f92a70b6200a428088a912be2abc0d483a5064d012601486d50032165405f87c70b6215dc295868b086500a636a805101060224014804902aa0442024c0890daa165405f8b430f8e0144005813c8053432c04880ff005229e4024408988be020e36a9361264a156c081832c80a31b542ca8051017d01e636a8595017e00e43e340318cba196c00f80fb00ae2bac12e92c11a51009617e8c5e804701c44978076803729343a585488017009441d802300722fa45ef801b004a166c97084bb010602247bb813700160d52012c025004600e45f48bdf00f200c40448039041a3f1c4ea90911f6a2e3c29a90b6804b022400d8031004600e45f48bdf01060244012831f00f2002c105813727b623c442c4031804600e404180890062006a041c0230072006c041920d0bf213a41e740838136022400d801f012208e40418057024d026e98b85f9004600e427480838112006c317801f0cc9012e2fc93a105ba2132018c0730642158a005c011001600c45f9804b23be008c01c801b02ca4072025c031167a008a018c089003600c409b81f503f2008c01c8bdf0c5a05dc10e8ab68063008c988801b0112013c02580230072007c5ef8be900f200c45fb879f126900c627485f7006101e69f68adb148d00c632c803108bd01ae0fb93c88047006c03586130c22022406880790cb2064c075801f2a520c9c0118aa880f301c4048809d09ee18b409a802b02e21a340898e4c80d7022403c801b064201cc00d809100d61964044807906422b1404e81711f8e3a5a03cc01b0122021a035c01b00d613dc5df862d014101ae00d84f7026a157c3ed83810105011632a934506ed006e035801b01d61c2c0ae801b00d611a200dc089013616640b5801b00d6117c98b80ff0c362bc45c9803d0da20c9c2538de48037022402280e701d203fc0b580f100361c5401e832529ea01e2074c05501d103b62bb81fb028101ae03581590ab501ae992806a8137022402a80e680d7)))) (q (q (ReplayFast.packedGroup 6 0x14438a803a800f008c00382a70cfa15dc8d980010016006c91c86db0186003c121835b12f20dd481c400f8046001c1538577001619f48d986db01862c84005804d008200fa003c0370046002c00380431281001e07e800b0036003c8ef8025246e042c0038a25110601f2021c05f009100de02f800b1a51009600592388047002c4a0800b00360094011824a804b009402682ef00160004020800915e21d12012c00b03de006c011879d0dca091c11a84888047002c01186b502161b6a011c00b018601fc2d98a8d05f1007e005802300d9006e000844d00360112009c00b0026007c0808002803f007c0838012803f004c0058003064204049b080628027004c01880650882059c31e8025003e0ca2018c0552622013a009c055002600c40148f0d030500c6987803700aa05fc009818500160f448fa9439099215bc0218069009e059ca1880730c5a00c45c04069a6220152021c0430706136426d847d1651013e027808e8067013c0194063809e022a02fc04f11e10166027946e80af013c5984055813a013e9928091089a01ea023c0550b95010602a93da803f009c4e84019808200641d19255008e06a44a08001003e092c03594311da50106000801900520104330862b0c52289c55c4041803200a40008b78803301c404b9361003e000438b9111222a110400c8328807b000489e8124806326341e891f500e613242b790431cd9009600c9361004e01ec0258031003201bc22b8009000225944668a49039a017c05280d30ef21dd43d687b7004a00f4020800d1c0e37e420883f71b2a02d46fe8a0d24e2496c1f08d78808301ec01880190096009c22b8a4912ca233402f80a50012073406987790f5a1dd43db802506b600f617e802712ca002400081e9014e08dc50685c125f9009603d8031119a0024013896500be01bc6b9401980f600640138024803300c44da8041007a009c93d850103b600045b692fb06de492497e862f1f9a006412b4041807a076c1d3403d804e01ec598803d114a0c74013807b00de00246fa403d80f600c448988cd004e2594004805f019e00c44898a510eee1dec3c58831179e13e452b8a550d6a018c20d8a4d09ea293c0b78a4a8063009c004807b072600f402082fd00ae2224018897511ba248c02f80590ef61f7c1b3839680630e4c03d80571112010417e80270012012c22b803100d2013c3bd87df0fb60e5a027c00900f6013c47a922b123501a6018804b08ae0e4c03d80571112010417e8027001201a435a807500c60e5c3f0877d009f013c00480ce80c700040314075872601ec44480270012000447a891b24561dec3ef839700c70d640318a3080d3009c03b80408063012c22b839300f6015c4448041004e222c46a8069065a0bf4004803106ce0e5c3ec87b700e901a622b88d51116009c00488e317c614ec3f087d900d21e3c3db88db00ee1ad40a388cb247e196c03a407787260cb202bc027007a4c444ba807b11ba017c02082fd072600241968039152643440518057143501d601388930012000497e835b21ce22e202cc009019e248a027c009009e017c4b7404180f6009c62f403d80b2012c020800900ea1ce402c8027000200f401c80770c5e140c4de9593008e14a441f40778d4a1bb47e7403d80ea01642a886bf019a00f203ac393004e22d202cc9d50726009c00488b515410106000803116f100f601c803c804f0004013804126220282020c07500b2110404380a907261914000809100120e041bb817100820314056873910ee011c1a08fce808302a41c9809102e2021c322801f000225fc0204075815201dc03a808d010e02a404888a313a6263c3a88099184501de1c9809e80eb02a41c980b100ea02a404888a303a6021c1c986450012274c5f287d90f6e263c051801f041a18f403b80790b0a02bc60d879b0ebe171c93e85a304c502c605483931c1a02bc0488170815f002474240418012228c4e9804102ad02b60048116815326d49b080a18122007c000887480e3000433080390002024400489bd00e205c404e89031c99021e00f80010122021c43a4099803e110403240878002007c04385670141021e04c80868143007c0009578810f024498880868133007c0008091284a078c43a408f88a204b200dc01b08d101a60e4814900d20dac1ff8f0e80fb0c0c17f8a2e80f7006c022407980123e9203bc00920fd01ce553845f009501ae0008027003e44f406b404b80960196000866680b300040c740518002186a027c08f00a100f6492891f09da248a013c01f25f900060008441007a002c2b68bf70dba013c316921b004d013e0278aa70001013e9ad8000804f048c2804001809e011400080910016009c22b80df18bd0006027862d007a016421f80b71fce011432e80910016000436e92a3029e1ad4105824318bd0006022800b009e18b401e8059087e06ac92a8fe708ae1974048863d158a0194035800112be1402035c5630c8a419483790731bea40e496a87e880cb002c02780b701224f6c01f40598bee13a4022404f808a016403380590122129402c80090ada002c12181591eee013a02cc0450142002c32e824a809f196478085f725be3d845f98a390c3a28b400885e72ac1012e00f80b0808b002401540418146029450c403d8122002c62f800b009e16e4316804503de) (q (ReplayFast.packedGroup 4 0x3c6400780bb2142409c033820d0016011c84b808900be2fc48d990af05b21e52005cf19211e12c40054011805e42e2007d071058e3eca005c067041a2e3c7d94003a11e3ecc2c880031e3200743f787a31f661644010805d03ce0b4c7ef8229217a00a483840038a9e018401a80588003008c01380030016004c00080571c0e37f41ff8d948017002c00780968017006c005400f8016006c008800f0d0a002a008c00f001a002c3168013004e00040018aeb0e86173c2ea86f10a461472007c0c90017009c0cc80270016003c05580ca8017002c008865b00964d1c5534011804e0004009800301ba13da005c02723ca0054196832300161ad458683e70022021498c8207003200f44a34019804a04840494015802a009c8f2801f015638640428483006e0d6c00c8052806f009c4a340198032009c001802901261f4c1bf839f0679007e00c8027001e024c1bf809522b20ca200ac02700060f8c8b383e51fda005424180370032085c00f83d30fa500de01381148027004c011c02700cd004e087801300450096013832d0646175404a829f25c1008e087809300ca006c0878013025201cc94980270659007e5318a94803700043eb400f80021982005c00109f9001e007800700160024086400f80a200e400783b50082007a007c0070016) (ReplayFast.packedGroup 3 0x425a002c0010006381c008908f289242e400790bd0d8a002c2d28013092612fc857866b000a1544027400589a6036427d800526d6206a009c011211e000c9d68e06801f0044007908e8023004485e8fb30006381c005806728c2083457a90ae80233ecc01680031c0e12bc0099027002241c403390cb041a42e42d38108802300040099027095e3ecc01680030022381a009cfb30006381c85082c920e1004606d8010801f472c0054003801e017400b800b0006472c009809b04960202009c00b0006472c85e800f1f6642e474a90b507fa102484f802b1576425c362814a801f000ca3e800b9e32002c09d8e068017))) (q (ReplayFast.packedGroup 2 0x181c02d800f0266365486b814b1ccd000e303840b082600ac7d792ff21662aec00892b105a63c5c00186c5097e4eb47eb4011a3961674a2a8f8a80030004018400f80661b7c81c8abd0105000e001841308164bfc85690b300562aec1e190948017001c00140058002013a001c0031c0e00448478005008e) (q (ReplayFast.packedGroup 1 0x14003931100aa00242a7800b00020034015840b080e4c3c74840018002000c00791cb0b3a3934a2a8104801f000c748840700560fec7458abb1d12) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36918 : (runProg 6 (evenMask 217) (s36918,get4 s36918 0) p36918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h110 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u12 := (R (R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86) u100 100)
  have u26 := (R (R (R (R (R Z5330 u22 22) u36 36) u86 86) u90 90) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have good : Claims4 f s36918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R (R Z7268 u82 82) u110 110),(R u1 Z3 1)⟩,⟨Z963,(R (R Z5415 u22 22) u86 86),Z963,Z963⟩,⟨(R u38 Z1935 38),(R Z6228 u82 82),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2744 113),(R Z6800 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R Z7520 u88 88),(R u65 Z227 65)⟩,⟨Z1192,(R (R Z5776 u36 36) u100 100),Z1192,Z1192⟩,⟨Z2116,Z6406,Z2116,Z2116⟩,⟨(R u113 Z2956 113),(R Z6946 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5080 u22 22) u86 86),Z7646,(R u65 Z446 65)⟩,⟨(R u26 Z1398 26),Z6003,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2303,Z6560,Z2303,Z2303⟩,⟨Z3194,Z7066,Z3194,Z3194⟩⟩,⟨⟨Z708,Z5299,Z7832,Z708⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6116 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2543 49),Z6702,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,Z7171,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,(R Z7313 u88 88),(R u1 Z39 1)⟩,⟨Z980,Z5495,Z980,Z980⟩,⟨Z2002,Z6271,Z2002,Z2002⟩,⟨Z2806,Z6827,Z2806,Z2806⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4788 u22 22) u86 86),(R Z7545 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1280,Z5826,Z1280,Z1280⟩,⟨Z2143,Z6448,Z2143,Z2143⟩,⟨(R Z3014 u90 90),Z6971,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5152 u36 36) u100 100),(R Z7683 u110 110),(R Z510 u90 90)⟩,⟨Z1438,Z6032,Z1438,Z1438⟩,⟨Z2355,Z6595,Z2355,Z2355⟩,⟨(R u63 Z3234 63),Z7097,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5348 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1653 u88 88),Z6142,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6729,Z2594,Z2594⟩,⟨Z3495,(R (R Z7202 u82 82) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,Z7395,(R u1 Z92 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5650,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2030,Z6327,Z2030,Z2030⟩,⟨Z2871,(R Z6880 u110 110),Z2871,Z2871⟩⟩,⟨⟨Z359,Z4811,Z7571,Z359⟩,⟨(R u26 Z1299 26),Z5860,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2172,Z6487,Z2172,Z2172⟩,⟨Z3068,(R Z6997 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z5195 u22 22) u86 86),(R Z7727 u110 110),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1481,Z6063,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6623,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3262 127),Z7116,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5370 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6168,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2647,(R Z6748 u82 82),Z2647,Z2647⟩,⟨Z3563,(R Z7220 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3847,(R Z7500 u88 88),(R Z164 u36 36)⟩,⟨Z1130,Z5747,Z1130,Z1130⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6370 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z2907 u88 88) u128 128),Z6900,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z394,(R (R Z4866 u36 36) u100 100),Z7616,Z394⟩,⟨Z1366,(R Z5975 u88 88),Z1366,Z1366⟩,⟨(R Z2237 u108 108),Z6530,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3124,(R Z7032 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5237 u36 36) u100 100),(R Z7764 u110 110),(R u79 Z660 79)⟩,⟨(R u26 Z1506 26),Z6092,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2509 49),Z6662,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z7137,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5395 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1917,(R Z6199 u82 82),Z1917,Z1917⟩,⟨(R Z2696 u100 100),Z6769,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3618,(R Z7241 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3684,(R Z7276 u82 82),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z967 u81 81),Z5440,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z1939 38),(R Z6240 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2755,(R Z6805 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z238 65),Z4757,(R Z7525 u88 88),(R u65 Z238 65)⟩,⟨Z1202,(R (R Z5780 u36 36) u100 100),Z1202,Z1202⟩,⟨(R Z2130 u97 97),Z6414,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u26 Z2978 26),(R Z6950 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5086 u22 22) u86 86),Z7651,(R u65 Z452 65)⟩,⟨(R u12 Z1404 12),(R Z6015 u110 110),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2338,Z6566,Z2338,Z2338⟩,⟨Z3200,(R Z7083 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z718,(R (R Z5314 u22 22) u86 86),(R Z7851 u110 110),Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6122,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6707,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R Z7176 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7319 u88 88),(R u1 Z43 1)⟩,⟨Z984,Z5504,Z984,Z984⟩,⟨Z2009,(R Z6280 u110 110),Z2009,Z2009⟩,⟨(R u127 Z2834 127),Z6838,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4793 u22 22) u86 86),(R Z7550 u88 88),(R u79 Z328 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5839,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u44 Z2147 44),Z6456,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3025 63),(R Z6978 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5166,Z7689,(R u79 Z550 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6038,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2359 38),Z6600,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3242 63),(R Z7103 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,Z6147,Z1712,Z1712⟩,⟨(R u49 Z2608 49),Z6733,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3505,(R (R Z7206 u82 82) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,Z7431,(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),(R (R Z5709 u36 36) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2038,Z6346,Z2038,Z2038⟩,⟨Z2877,(R Z6884 u82 82),Z2877,Z2877⟩⟩,⟨⟨Z369,Z4836,Z7578,Z369⟩,⟨(R u26 Z1303 26),Z5883,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6494,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u44 Z3087 44),Z7006,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5200 u22 22) u86 86),Z7732,(R u15 Z622 15)⟩,⟨Z1491,Z6070,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6628,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),Z7120,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z5375 u22 22) u36 36) u86 86) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6176 u82 82),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R Z2671 u36 36),(R Z6752 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3577,(R Z7226 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3858,(R Z7504 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1168,(R (R Z5763 u36 36) u100 100),Z1168,Z1168⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6375 u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2912,(R Z6904 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R Z402 u88 88),Z4891,(R Z7629 u110 110),(R Z402 u88 88)⟩,⟨Z1375,Z5980,Z1375,Z1375⟩,⟨(R u44 Z2245 44),Z6536,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3151 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,Z5265,Z7780,Z689⟩,⟨(R u26 Z1513 26),Z6098,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2515 49),Z6668,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3345,(R Z7148 u110 110),Z3345,Z3345⟩⟩,⟨⟨Z917,(R (R Z5401 u22 22) u86 86),Z917,Z917⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6204 u82 82),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2700,Z6777,Z2700,Z2700⟩,⟨Z3633,(R Z7247 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R (R Z7289 u82 82) u110 110),(R u65 Z24 65)⟩,⟨Z972,Z5457,Z972,Z972⟩,⟨(R u38 Z1943 38),Z6248,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2781,Z6815,Z2781,Z2781⟩⟩,⟨⟨(R Z268 u22 22),Z4773,(R Z7530 u88 88),(R Z268 u22 22)⟩,⟨Z1235,(R (R Z5784 u36 36) u100 100),Z1235,Z1235⟩,⟨(R Z2135 u97 97),Z6426,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2992,(R (R Z6955 u88 88) u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z472 12),Z5137,Z7664,(R u12 Z472 12)⟩,⟨(R u26 (R u12 Z1408 12) 26),Z6020,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨(R Z2344 u110 110),Z6575,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3210,(R Z7087 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5320 u22 22) u86 86),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6131,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6713,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R Z7181 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R Z7339 u110 110),(R u65 Z63 65)⟩,⟨Z988,Z5605,Z988,Z988⟩,⟨Z2016,Z6290,Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6846,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4797 u22 22) u86 86),(R Z7556 u88 88),(R u79 Z340 79)⟩,⟨(R u26 Z1291 26),Z5849,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u44 Z2151 44),Z6462,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3049 127),Z6982,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5176,Z7703,(R u79 Z557 79)⟩,⟨Z1452,(R Z6048 u88 88),Z1452,Z1452⟩,⟨(R u38 Z2363 38),Z6608,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3254 127),Z7107,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5361 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6156 u110 110),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2623 113),Z6737,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3519,(R (R Z7212 u82 82) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,Z7472,(R u65 Z126 65)⟩,⟨Z1063,(R (R Z5713 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u38 Z2046 38),(R Z6354 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2883,Z6889,Z2883,Z2883⟩⟩,⟨⟨Z377,Z4855,Z7587,Z377⟩,⟨(R u26 Z1307 26),Z5959,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2189,Z6507,Z2189,Z2189⟩,⟨Z3101,Z7014,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5205 u22 22) u86 86),Z7746,(R u79 Z645 79)⟩,⟨Z1495,Z6076,Z1495,Z1495⟩,⟨Z2454,(R Z6640 u110 110),Z2454,Z2454⟩,⟨(R u63 Z3271 63),Z7125,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1817 u97 97),(R Z6182 u82 82),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2680,(R Z6757 u82 82),Z2680,Z2680⟩,⟨Z3591,(R Z7230 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3866,(R Z7510 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R (R Z5768 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2105 u33 33),(R (R Z6387 u88 88) u110 110),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2935,(R Z6909 u82 82),Z2935,Z2935⟩⟩,⟨⟨Z406,(R (R Z5057 u22 22) u86 86),Z7634,Z406⟩,⟨Z1383,Z5990,Z1383,Z1383⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6543,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u127 Z3162 127),(R Z7043 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,(R (R Z5270 u36 36) u100 100),Z7801,Z693⟩,⟨Z1530,(R Z6103 u82 82),Z1530,Z1530⟩,⟨(R u113 Z2526 113),(R Z6691 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,Z7156,Z3359,Z3359⟩⟩,⟨⟨(R Z941 u17 17),(R (R Z5407 u22 22) u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u38 Z1927 38),(R Z6212 u82 82),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2719 49),Z6792,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R Z7254 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3706,(R Z7307 u88 88),Z35⟩,⟨Z976,(R (R Z5465 u36 36) u100 100),Z976,Z976⟩,⟨Z1978,Z6255,Z1978,Z1978⟩,⟨(R (R Z2802 u86 86) u102 102),Z6821,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z4782,(R Z7539 u88 88),(R Z295 u102 102)⟩,⟨(R u26 Z1242 26),Z5819,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u44 Z2139 44),Z6439,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3003,Z6959,Z3003,Z3003⟩⟩,⟨⟨Z503,Z5147,Z7671,Z503⟩,⟨(R u12 Z1414 12),Z6026,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u38 Z2350 38),(R Z6587 u110 110),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3225 u128 128),(R Z7093 u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5325 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1629,Z6136,Z1629,Z1629⟩,⟨(R u113 Z2572 113),Z6719,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,(R Z7187 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,Z7360,(R u65 Z70 65)⟩,⟨Z1004,(R (R Z5613 u36 36) u100 100),Z1004,Z1004⟩,⟨Z2025,Z6302,Z2025,Z2025⟩,⟨(R u127 Z2852 127),Z6867,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4803 u36 36) u100 100),(R Z7564 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1295 26),Z5856,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2155,(R Z6479 u110 110),Z2155,Z2155⟩,⟨(R u127 Z3057 127),Z6991,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u12 Z579 12),Z5183,Z7711,(R u12 Z579 12)⟩,⟨Z1470,Z6054,Z1470,Z1470⟩,⟨Z2367,Z6618,Z2367,Z2367⟩,⟨(R u127 Z3258 127),Z7111,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5366 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z6162,Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6744 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3546,(R Z7216 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R Z7493 u88 88),(R u65 Z130 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5735,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2065,(R Z6364 u88 88),Z2065,Z2065⟩,⟨Z2888,Z6893,Z2888,Z2888⟩⟩,⟨⟨Z383,(R (R Z4862 u36 36) u100 100),Z7604,Z383⟩,⟨Z1341,(R Z5964 u82 82),Z1341,Z1341⟩,⟨Z2229,(R Z6519 u110 110),Z2229,Z2229⟩,⟨(R Z3119 u128 128),Z7020,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u79 Z656 79),Z5218,(R Z7755 u110 110),(R u79 Z656 79)⟩,⟨Z1500,(R Z6087 u110 110),Z1500,Z1500⟩,⟨Z2478,Z6651,Z2478,Z2478⟩,⟨Z3317,Z7131,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5391 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1879 38),(R Z6194 u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2688,(R Z6763 u82 82),Z2688,Z2688⟩,⟨Z3614,(R Z7236 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3875,(R Z7514 u88 88),(R u1 Z213 1)⟩,⟨Z1188,(R (R Z5772 u36 36) u100 100),Z1188,Z1188⟩,⟨Z2110,(R Z6395 u88 88),Z2110,Z2110⟩,⟨(R u113 Z2947 113),(R Z6918 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5073 u22 22) u86 86),Z7642,(R u65 Z434 65)⟩,⟨Z1392,Z5995,Z1392,Z1392⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6555 u110 110),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u127 Z3166 127),(R Z7050 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,(R (R Z5275 u36 36) u100 100),(R Z7827 u110 110),Z697⟩,⟨(R (R Z1548 u86 86) u90 90),Z6108,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),(R Z6696 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,Z7162,Z3394,Z3394⟩⟩,⟨⟨Z951,(R (R Z5411 u22 22) u86 86),Z951,Z951⟩,⟨(R u38 Z1931 38),(R Z6222 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2733 113),(R Z6796 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3649,(R Z7262 u82 82),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R Z7269 u82 82),(R u1 Z5 1)⟩,⟨(R Z964 u81 81),(R (R Z5416 u22 22) u86 86),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z1936 38),(R Z6230 u82 82),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2745 113),(R (R Z6802 u88 88) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R Z7521 u88 88),(R u65 Z232 65)⟩,⟨Z1199,(R (R Z5777 u36 36) u100 100),Z1199,Z1199⟩,⟨Z2121,Z6410,Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R Z6947 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5081 u22 22) u86 86),(R Z7648 u110 110),(R u65 Z447 65)⟩,⟨(R u12 Z1400 12),Z6007,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2304,Z6562,Z2304,Z2304⟩,⟨Z3195,Z7067,Z3195,Z3195⟩⟩,⟨⟨Z709,Z5304,(R Z7839 u110 110),Z709⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6118,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z6703,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,Z7172,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R Z7316 u88 88) u110 110),(R u1 Z40 1)⟩,⟨Z981,Z5496,Z981,Z981⟩,⟨Z2004,Z6272,Z2004,Z2004⟩,⟨(R u63 Z2814 63),Z6828,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100),(R Z7546 u88 88),(R u15 Z308 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5833,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2144,Z6450,Z2144,Z2144⟩,⟨(R Z3015 u90 90),Z6972,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5153 u36 36) u100 100),(R Z7684 u110 110),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6034 u82 82),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u38 Z2356 38),Z6596,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3235 63),Z7098,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5349 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6143,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2595 49),Z6730,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3496,(R (R Z7203 u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,Z7397,(R u1 Z101 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5662,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z2032 38),Z6338,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2872,Z6881,Z2872,Z2872⟩⟩,⟨⟨Z365,Z4827,Z7575,Z365⟩,⟨(R u26 Z1300 26),Z5864,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2182,Z6488,Z2182,Z2182⟩,⟨Z3071,Z6998,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z5196 u22 22) u86 86),(R Z7728 u110 110),(R u12 Z586 12)⟩,⟨Z1482,Z6064,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6624,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R u127 Z3263 127) u128 128),Z7117,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z758,(R (R Z5371 u22 22) u86 86),Z758,Z758⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6170 u82 82),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2665,(R Z6749 u82 82),Z2665,Z2665⟩,⟨Z3572,(R (R Z7223 u82 82) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z173,Z3848,(R Z7501 u88 88),Z173⟩,⟨Z1154,Z5748,Z1154,Z1154⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6371 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6901 u82 82),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z397,(R (R Z4867 u36 36) u100 100),Z7617,Z397⟩,⟨Z1369,(R Z5976 u88 88),Z1369,Z1369⟩,⟨(R Z2238 u108 108),Z6532,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7033 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,Z5245,(R Z7765 u110 110),Z669⟩,⟨(R u26 Z1507 26),Z6094,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2510 49),Z6663,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z7142,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5398 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6200 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2697 u100 100),Z6772,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3619,(R (R Z7244 u82 82) u110 110),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R Z7277 u82 82),(R u65 Z19 65)⟩,⟨(R Z969 u81 81),Z5441,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1940 38),Z6242,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2756 38),Z6806,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4758 u36 36) u100 100),(R (R Z7527 u88 88) u110 110),(R u65 Z239 65)⟩,⟨(R Z1203 u22 22),(R (R Z5781 u36 36) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2131 u97 97),Z6416,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u26 Z2981 26),(R Z6951 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z455,(R (R Z5087 u22 22) u86 86),Z7653,Z455⟩,⟨(R u26 Z1405 26),(R Z6016 u110 110),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2341,Z6567,Z2341,Z2341⟩,⟨Z3201,(R Z7084 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z5315 u22 22) u86 86),Z7852,(R Z719 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6123,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6710,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R Z7177 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7331,(R u1 Z44 1)⟩,⟨Z985,Z5591,Z985,Z985⟩,⟨Z2010,Z6283,Z2010,Z2010⟩,⟨(R u127 Z2837 127),Z6841,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4794 u22 22) u86 86),(R Z7551 u88 88),(R u79 Z331 79)⟩,⟨(R Z1287 u81 81),Z5843,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2148 44),Z6458,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3031 63),Z6979,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5173,(R Z7693 u110 110),(R u79 Z551 79)⟩,⟨(R Z1445 u76 76),Z6039,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2360,Z6603,Z2360,Z2360⟩,⟨(R u63 Z3244 63),Z7104,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5356 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6148,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2610 49),(R Z6734 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,(R (R Z7207 u82 82) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,Z7432,(R u65 Z116 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5710 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2040,Z6347,Z2040,Z2040⟩,⟨Z2878,Z6886,Z2878,Z2878⟩⟩,⟨⟨Z372,(R (R Z4839 u36 36) u100 100),Z7580,Z372⟩,⟨(R u26 Z1304 26),Z5890,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2186 u108 108),Z6495,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u44 Z3091 44),Z7009,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5201 u22 22) u86 86),Z7741,(R u15 Z630 15)⟩,⟨Z1492,Z6071,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6631,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z7121,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6178 u82 82) u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2672 u36 36),(R Z6753 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3578,(R Z7227 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3860,(R Z7505 u88 88),(R Z190 u100 100)⟩,⟨Z1171,(R (R Z5764 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2083,(R Z6379 u88 88),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z6905 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z403 u88 88),Z4892,Z7631,(R Z403 u88 88)⟩,⟨Z1376,Z5982,Z1376,Z1376⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6538,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u127 Z3152 127),(R Z7040 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,Z5266,Z7794,Z690⟩,⟨Z1516,Z6099,Z1516,Z1516⟩,⟨(R u49 Z2518 49),Z6670,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,Z7149,Z3351,Z3351⟩⟩,⟨⟨Z922,(R (R Z5402 u22 22) u86 86),Z922,Z922⟩,⟨(R Z1923 u97 97),(R Z6207 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2706 49),Z6778,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,(R Z7249 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,(R Z7290 u82 82),(R u65 Z25 65)⟩,⟨Z973,Z5458,Z973,Z973⟩,⟨(R u38 Z1944 38),Z6250,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2790,Z6816,Z2790,Z2790⟩⟩,⟨⟨Z275,(R (R Z4774 u36 36) u100 100),(R Z7532 u88 88),Z275⟩,⟨(R u26 Z1236 26),(R (R Z5785 u36 36) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2136,(R Z6434 u110 110),Z2136,Z2136⟩,⟨Z2994,(R Z6956 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5138 u36 36) u100 100),Z7665,(R u26 (R u12 Z475 12) 26)⟩,⟨(R u26 (R u12 Z1410 12) 26),Z6022,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨(R Z2345 u110 110),Z6576,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3212,(R Z7088 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z5322 u22 22) u86 86),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1606,Z6132,Z1606,Z1606⟩,⟨(R u113 Z2568 113),(R Z6714 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3460,(R (R Z7184 u82 82) u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,Z7340,(R u65 Z65 65)⟩,⟨Z989,Z5606,Z989,Z989⟩,⟨Z2019,Z6291,Z2019,Z2019⟩,⟨(R u127 Z2847 127),Z6847,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4798 u22 22) u86 86),(R (R Z7561 u88 88) u110 110),(R u79 Z341 79)⟩,⟨(R u26 Z1292 26),Z5853,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u44 Z2152 44),Z6468,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3050 127),Z6984,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z562 u76 76),Z5177,(R Z7708 u110 110),(R Z562 u76 76)⟩,⟨Z1456,Z6050,Z1456,Z1456⟩,⟨Z2364,(R Z6614 u110 110),Z2364,Z2364⟩,⟨(R u127 Z3255 127),Z7108,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5362 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6158,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2624 113),Z6738,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R (R Z7213 u82 82) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R Z7489 u88 88),(R u65 Z127 65)⟩,⟨Z1064,(R (R Z5714 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2050,(R Z6358 u88 88),Z2050,Z2050⟩,⟨Z2884,Z6890,Z2884,Z2884⟩⟩,⟨⟨Z378,Z4856,(R Z7593 u110 110),Z378⟩,⟨(R u26 Z1308 26),Z5960,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u44 Z2191 44),Z6510,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3106,Z7015,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5206 u22 22) u86 86),(R Z7750 u110 110),(R u79 Z646 79)⟩,⟨Z1496,Z6079,Z1496,Z1496⟩,⟨(R u44 Z2465 44),Z6643,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3272 63),Z7126,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z6183 u82 82),Z1871,Z1871⟩,⟨Z2682,(R (R Z6760 u82 82) u110 110),Z2682,Z2682⟩,⟨Z3593,(R Z7231 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z194,Z3868,(R Z7511 u88 88),Z194⟩,⟨(R Z1179 u88 88),(R (R Z5769 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2107 u33 33),(R (R Z6388 u88 88) u110 110),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2940 113),(R Z6910 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z5062,Z7636,(R u1 Z414 1)⟩,⟨Z1387,Z5991,Z1387,Z1387⟩,⟨(R u44 Z2254 44),Z6544,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3163 127),(R Z7044 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,(R (R Z5271 u36 36) u100 100),(R Z7812 u110 110),Z694⟩,⟨Z1536,(R Z6104 u82 82),Z1536,Z1536⟩,⟨(R u113 Z2527 113),(R Z6692 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,Z7157,Z3372,Z3372⟩⟩,⟨⟨Z948,(R (R Z5408 u22 22) u86 86),Z948,Z948⟩,⟨(R u38 Z1928 38),(R (R Z6218 u82 82) u110 110),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2727 113),(R Z6793 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3644,(R Z7255 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3725,(R Z7308 u88 88),(R u1 Z36 1)⟩,⟨Z977,(R (R Z5469 u36 36) u100 100),Z977,Z977⟩,⟨Z1989,Z6256,Z1989,Z1989⟩,⟨(R (R Z2803 u86 86) u102 102),Z6822,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4784 u22 22) u86 86),(R (R Z7542 u88 88) u110 110),(R (R Z296 u86 86) u102 102)⟩,⟨Z1248,Z5823,Z1248,Z1248⟩,⟨(R u44 Z2140 44),Z6442,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3005,Z6960,Z3005,Z3005⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5149 u36 36) u100 100),Z7672,(R (R Z506 u76 76) u90 90)⟩,⟨Z1425,Z6027,Z1425,Z1425⟩,⟨Z2351,(R Z6588 u110 110),Z2351,Z2351⟩,⟨(R (R Z3226 u110 110) u128 128),(R Z7094 u88 88),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5326 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1630,Z6138,Z1630,Z1630⟩,⟨(R u113 Z2573 113),Z6721,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,(R (R Z7188 u82 82) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3767,Z7374,(R Z87 u82 82)⟩,⟨Z1005,(R (R Z5614 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2027,Z6310,Z2027,Z2027⟩,⟨Z2855,Z6868,Z2855,Z2855⟩⟩,⟨⟨Z349,Z4807,(R Z7565 u88 88),Z349⟩,⟨(R u26 Z1296 26),Z5857,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2156,Z6482,Z2156,Z2156⟩,⟨(R u127 Z3061 127),Z6993,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5186,Z7715,(R u44 (R u12 Z580 12) 44)⟩,⟨Z1478,Z6058,Z1478,Z1478⟩,⟨(R u38 Z2368 38),Z6619,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3259 127),Z7112,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5367 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,Z6163,Z1783,Z1783⟩,⟨(R u113 Z2635 113),Z6745,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3547,(R Z7217 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3841,(R Z7494 u88 88),Z139⟩,⟨(R (R Z1074 u81 81) u86 86),Z5739,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2066,(R Z6366 u88 88),Z2066,Z2066⟩,⟨Z2891,Z6895,Z2891,Z2891⟩⟩,⟨⟨Z386,(R (R Z4863 u36 36) u100 100),(R Z7608 u110 110),Z386⟩,⟨Z1343,Z5968,Z1343,Z1343⟩,⟨Z2230,Z6522,Z2230,Z2230⟩,⟨(R (R Z3120 u108 108) u128 128),Z7021,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z657 79),Z5219,Z7757,(R u79 Z657 79)⟩,⟨(R u26 Z1501 26),(R Z6088 u110 110),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6658 u110 110),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3318,(R Z7133 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5392 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1897 u33 33),(R Z6195 u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2691,(R Z6765 u88 88),Z2691,Z2691⟩,⟨Z3615,(R Z7237 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3878,(R Z7515 u88 88),(R u65 Z221 65)⟩,⟨Z1189,(R (R Z5773 u36 36) u100 100),Z1189,Z1189⟩,⟨Z2112,(R Z6398 u88 88),Z2112,Z2112⟩,⟨(R u113 Z2952 113),Z6929,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5076 u22 22) u86 86),Z7643,(R u65 Z437 65)⟩,⟨Z1393,Z5996,Z1393,Z1393⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6556 u110 110),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3175,(R Z7051 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z702,Z5292,(R Z7828 u110 110),Z702⟩,⟨(R Z1549 u90 90),Z6112,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6698 u110 110),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3395,(R Z7167 u110 110),Z3395,Z3395⟩⟩,⟨⟨Z952,(R (R Z5412 u22 22) u86 86),Z952,Z952⟩,⟨(R u38 Z1932 38),(R Z6223 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2738 113),(R Z6797 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,(R Z7263 u82 82),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R Z7270 u82 82),(R u1 Z9 1)⟩,⟨(R Z965 u81 81),(R (R Z5417 u22 22) u86 86),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z1937 38),(R Z6231 u82 82),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2750,(R Z6803 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R Z7523 u88 88),(R u65 Z233 65)⟩,⟨Z1200,(R (R Z5778 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2125,Z6411,Z2125,Z2125⟩,⟨Z2961,(R Z6948 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5084 u22 22) u86 86),Z7649,(R u65 Z449 65)⟩,⟨Z1401,Z6008,Z1401,Z1401⟩,⟨Z2315,Z6563,Z2315,Z2315⟩,⟨Z3196,Z7081,Z3196,Z3196⟩⟩,⟨⟨Z711,Z5307,(R Z7849 u110 110),Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6119,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6704,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,(R Z7173 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z7317 u88 88),(R u1 Z41 1)⟩,⟨Z982,Z5497,Z982,Z982⟩,⟨Z2006,(R Z6278 u110 110),Z2006,Z2006⟩,⟨(R u63 Z2815 63),Z6832,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4791 u22 22) u86 86),(R (R Z7548 u88 88) u110 110),(R u15 Z309 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5835,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2145,Z6454,Z2145,Z2145⟩,⟨(R Z3016 u90 90),Z6974,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5155 u36 36) u100 100),Z7685,(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1442 u90 90),(R Z6035 u82 82),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u38 Z2357 38),Z6598,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3237 63),Z7099,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5350 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6144,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2597 49),(R Z6731 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R (R Z7204 u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,(R Z7404 u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5670 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z2033 38),Z6342,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2874,Z6882,Z2874,Z2874⟩⟩,⟨⟨Z366,(R (R Z4828 u36 36) u100 100),Z7576,Z366⟩,⟨(R u26 Z1301 26),Z5865,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6490,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u44 Z3085 44),Z6999,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z618,(R (R Z5197 u22 22) u86 86),(R Z7729 u110 110),Z618⟩,⟨Z1483,Z6067,Z1483,Z1483⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6626,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z7118,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5372 u22 22) u86 86),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1791 u33 33),(R Z6172 u82 82),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2668 u36 36),(R (R Z6750 u82 82) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3574,(R Z7224 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z179,Z3849,(R Z7502 u88 88),Z179⟩,⟨Z1155,(R (R Z5761 u36 36) u100 100),Z1155,Z1155⟩,⟨(R Z2080 u102 102),(R Z6372 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6902 u82 82),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R Z400 u88 88),Z4877,(R Z7619 u110 110),(R Z400 u88 88)⟩,⟨Z1370,Z5978,Z1370,Z1370⟩,⟨(R Z2240 u108 108),Z6534,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),Z7034,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,(R (R Z5258 u36 36) u100 100),Z7766,Z671⟩,⟨Z1510,Z6095,Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6664,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,Z7143,Z3327,Z3327⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5399 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6202 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2698 u100 100),(R Z6775 u110 110),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3620,(R Z7245 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R (R Z7287 u82 82) u110 110),(R u65 Z20 65)⟩,⟨Z970,(R (R Z5454 u36 36) u100 100),Z970,Z970⟩,⟨(R u38 Z1941 38),Z6244,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2767 38),Z6811,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z247,(R (R Z4768 u22 22) u86 86),(R Z7528 u88 88),Z247⟩,⟨(R Z1204 u22 22),(R (R Z5782 u36 36) u100 100),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R Z2133 u97 97),Z6418,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u26 Z2984 26),(R Z6952 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z459,Z5095,Z7659,Z459⟩,⟨(R u26 (R u12 Z1406 12) 26),Z6018,(R u26 (R u12 Z1406 12) 26),(R u26 (R u12 Z1406 12) 26)⟩,⟨(R Z2342 u110 110),Z6571,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3203,(R Z7085 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5316 u22 22) u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6126,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6711,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,(R Z7178 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7332,(R u1 Z45 1)⟩,⟨Z986,(R (R Z5598 u36 36) u100 100),Z986,Z986⟩,⟨Z2013,Z6287,Z2013,Z2013⟩,⟨(R u127 Z2840 127),Z6842,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4795 u22 22) u86 86),(R (R Z7553 u88 88) u110 110),(R u79 Z334 79)⟩,⟨(R u26 Z1289 26),Z5846,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u44 Z2149 44),Z6459,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3037 63),Z6980,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5174,Z7695,(R u79 Z555 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6040,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2361,Z6604,Z2361,Z2361⟩,⟨(R u63 Z3247 63),Z7105,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5359 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1758,(R Z6154 u110 110),Z1758,Z1758⟩,⟨(R u113 Z2621 113),Z6735,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3510,(R (R Z7208 u82 82) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,Z7465,(R u65 Z117 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5711 u36 36) u100 100),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u38 Z2044 38),Z6348,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2880,(R Z6887 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z375,(R (R Z4849 u36 36) u100 100),Z7581,Z375⟩,⟨(R u26 Z1305 26),Z5955,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2187 u110 110),Z6496,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3093,(R Z7012 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5203 u22 22) u86 86),(R Z7744 u110 110),(R u15 Z632 15)⟩,⟨Z1493,Z6072,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6632,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z7122,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z6179 u82 82) u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2673 u36 36),(R Z6754 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3579,(R Z7228 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3861,(R (R Z7508 u88 88) u110 110),(R (R Z191 u76 76) u100 100)⟩,⟨Z1174,(R (R Z5765 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2096,(R Z6380 u88 88),Z2096,Z2096⟩,⟨(R u49 Z2921 49),(R Z6906 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z404 u88 88),Z4898,Z7632,(R Z404 u88 88)⟩,⟨Z1381,Z5983,Z1381,Z1381⟩,⟨(R u44 Z2248 44),Z6539,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3153 127),(R Z7041 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,Z5267,(R Z7799 u110 110),Z691⟩,⟨(R u26 Z1519 26),Z6100,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6672,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3352,Z7150,Z3352,Z3352⟩⟩,⟨⟨Z926,(R (R Z5404 u22 22) u86 86),Z926,Z926⟩,⟨(R u38 Z1925 38),(R Z6210 u82 82),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2707 49),(R Z6779 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,(R Z7250 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R Z7291 u82 82),(R u65 Z28 65)⟩,⟨Z974,Z5460,Z974,Z974⟩,⟨(R u38 Z1948 38),Z6252,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2800 u102 102),Z6817,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z284,Z4780,(R (R Z7535 u88 88) u110 110),Z284⟩,⟨(R u26 Z1239 26),(R (R Z5786 u36 36) u100 100),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u44 Z2137 44),(R Z6436 u110 110),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2997,(R Z6957 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u26 Z478 26),Z5141,(R Z7669 u110 110),(R u26 Z478 26)⟩,⟨(R u12 Z1411 12),Z6023,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2347,Z6579,Z2347,Z2347⟩,⟨Z3221,(R Z7089 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5323 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1617,Z6134,Z1617,Z1617⟩,⟨(R u113 Z2569 113),(R Z6717 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,(R Z7185 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,Z7351,(R u65 Z66 65)⟩,⟨Z990,Z5607,Z990,Z990⟩,⟨Z2022,Z6292,Z2022,Z2022⟩,⟨(R u127 Z2849 127),Z6854,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4800,(R (R Z7562 u88 88) u110 110),(R u79 Z343 79)⟩,⟨(R u26 Z1293 26),Z5854,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2153,Z6472,Z2153,Z2153⟩,⟨(R u127 Z3051 127),Z6989,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5178,Z7709,(R u44 (R u12 Z574 12) 44)⟩,⟨Z1464,Z6051,Z1464,Z1464⟩,⟨(R u38 Z2365 38),(R Z6615 u110 110),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3256 127),Z7109,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6159,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2632 113),Z6741,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R (R Z7214 u82 82) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R Z7490 u88 88),(R u65 Z128 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5715 u36 36) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2055 u36 36),(R Z6362 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2885,Z6891,Z2885,Z2885⟩⟩,⟨⟨Z379,(R (R Z4860 u36 36) u100 100),Z7596,Z379⟩,⟨(R u26 Z1310 26),(R Z5962 u82 82),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u44 Z2197 44),Z6511,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3112,(R Z7018 u110 110),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5207 u22 22) u86 86),Z7751,(R u79 Z647 79)⟩,⟨Z1497,Z6080,Z1497,Z1497⟩,⟨(R u44 Z2466 44),Z6647,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3273 63),Z7127,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1873 38),(R Z6186 u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2684,(R Z6761 u82 82),Z2684,Z2684⟩,⟨Z3596,(R (R Z7234 u82 82) u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3873,(R Z7512 u88 88),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),(R (R Z5770 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2108 u33 33),(R Z6390 u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2943 113),(R Z6914 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5063 u36 36) u100 100),Z7637,(R u1 Z415 1)⟩,⟨Z1389,Z5992,Z1389,Z1389⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6547,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u127 Z3164 127),(R Z7045 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R (R Z5273 u36 36) u100 100),(R Z7813 u110 110),Z695⟩,⟨Z1542,Z6106,Z1542,Z1542⟩,⟨(R u113 Z2530 113),(R Z6694 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z7159 u110 110),Z3392,Z3392⟩⟩,⟨⟨Z949,(R (R Z5409 u22 22) u86 86),Z949,Z949⟩,⟨(R u38 Z1929 38),(R (R Z6219 u82 82) u110 110),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2731 113),(R Z6794 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3645,(R Z7256 u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3726,(R Z7309 u88 88),(R u1 Z37 1)⟩,⟨Z978,Z5485,Z978,Z978⟩,⟨Z1990,Z6260,Z1990,Z1990⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6825 u110 110),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4786 u22 22) u86 86),(R Z7543 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1273,Z5824,Z1273,Z1273⟩,⟨Z2141,Z6444,Z2141,Z2141⟩,⟨Z3008,Z6968,Z3008,Z3008⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5150 u36 36) u100 100),(R Z7674 u110 110),(R (R Z508 u76 76) u90 90)⟩,⟨Z1427,Z6030,Z1427,Z1427⟩,⟨Z2352,Z6591,Z2352,Z2352⟩,⟨(R (R Z3227 u110 110) u128 128),Z7095,(R (R Z3227 u110 110) u128 128),(R (R Z3227 u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5341 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1631,Z6139,Z1631,Z1631⟩,⟨(R u113 Z2575 113),Z6724,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R Z7190 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3773,Z7380,Z88⟩,⟨Z1006,(R (R Z5615 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2028,Z6311,Z2028,Z2028⟩,⟨Z2859,Z6873,Z2859,Z2859⟩⟩,⟨⟨Z353,Z4809,(R Z7566 u88 88),Z353⟩,⟨(R u26 Z1297 26),Z5858,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2170,Z6483,Z2170,Z2170⟩,⟨(R u127 Z3062 127),Z6994,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z5189,Z7716,(R u44 (R u12 Z581 12) 44)⟩,⟨Z1479,Z6060,Z1479,Z1479⟩,⟨Z2371,Z6620,Z2371,Z2371⟩,⟨(R u127 Z3260 127),(R Z7114 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5368 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6164,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2636 113),Z6746,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3550,(R Z7218 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3842,(R (R Z7497 u88 88) u110 110),Z141⟩,⟨(R Z1075 u81 81),Z5740,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2076,(R Z6367 u88 88),Z2076,Z2076⟩,⟨Z2897,Z6898,Z2897,Z2897⟩⟩,⟨⟨Z390,(R (R Z4864 u36 36) u100 100),Z7611,Z390⟩,⟨Z1362,Z5970,Z1362,Z1362⟩,⟨Z2235,Z6523,Z2235,Z2235⟩,⟨(R (R Z3122 u108 108) u128 128),Z7026,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z658 79),Z5220,Z7758,(R u79 Z658 79)⟩,⟨Z1503,Z6090,Z1503,Z1503⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6659 u110 110),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3319,Z7135,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5393 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,(R Z6196 u82 82),Z1911,Z1911⟩,⟨(R Z2694 u100 100),Z6766,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3616,(R Z7238 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3879,(R (R Z7518 u88 88) u110 110),(R u65 Z225 65)⟩,⟨Z1190,(R (R Z5774 u36 36) u100 100),Z1190,Z1190⟩,⟨Z2113,(R Z6399 u88 88),Z2113,Z2113⟩,⟨(R u113 Z2953 113),Z6931,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5077 u22 22) u86 86),Z7644,(R u65 Z440 65)⟩,⟨Z1394,Z5999,Z1394,Z1394⟩,⟨Z2295,Z6558,Z2295,Z2295⟩,⟨Z3177,(R Z7052 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z703,Z5294,(R Z7829 u110 110),Z703⟩,⟨(R Z1550 u86 86),(R Z6114 u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,(R Z6699 u110 110),Z2541,Z2541⟩,⟨Z3397,(R Z7168 u110 110),Z3397,Z3397⟩⟩,⟨⟨Z960,(R (R Z5413 u22 22) u86 86),Z960,Z960⟩,⟨(R u38 Z1933 38),(R Z6226 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2739 113),(R Z6798 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,(R Z7264 u82 82),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R Z7275 u82 82),(R u1 Z12 1)⟩,⟨(R Z966 u81 81),Z5432,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z1938 38),(R Z6232 u82 82),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2753,(R Z6804 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4752 u22 22) u86 86),(R Z7524 u88 88),(R u65 Z237 65)⟩,⟨Z1201,(R (R Z5779 u36 36) u100 100),Z1201,Z1201⟩,⟨Z2128,Z6412,Z2128,Z2128⟩,⟨Z2965,(R Z6949 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5085 u22 22) u86 86),Z7650,(R u65 Z450 65)⟩,⟨(R u12 Z1402 12),(R Z6014 u110 110),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2319,Z6564,Z2319,Z2319⟩,⟨Z3199,(R Z7082 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z714,Z5310,(R Z7850 u110 110),Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6120,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6706,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,(R (R Z7174 u82 82) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R Z7318 u88 88),(R u1 Z42 1)⟩,⟨Z983,Z5503,Z983,Z983⟩,⟨Z2007,(R Z6279 u110 110),Z2007,Z2007⟩,⟨(R u63 Z2826 63),Z6837,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4792 u22 22) u86 86),(R Z7549 u88 88),(R u15 Z320 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5838,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2146,Z6455,Z2146,Z2146⟩,⟨(R Z3017 u90 90),Z6975,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5156 u36 36) u100 100),Z7687,(R u15 Z531 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6036 u82 82),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2358,Z6599,Z2358,Z2358⟩,⟨(R u63 Z3239 63),Z7100,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5352 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6146,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2598 49),Z6732,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R (R Z7205 u82 82) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z113,Z3797,Z7422,Z113⟩,⟨(R Z1020 u82 82),Z5704,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u38 Z2034 38),Z6343,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2875,Z6883,Z2875,Z2875⟩⟩,⟨⟨Z367,Z4835,Z7577,Z367⟩,⟨(R u26 Z1302 26),Z5869,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2184 u108 108) u110 110),Z6492,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3086,Z7000,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5198 u22 22) u36 36) u86 86) u100 100),Z7730,(R u15 Z621 15)⟩,⟨Z1490,Z6068,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6627,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z7119,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z6174 u82 82),Z1808,Z1808⟩,⟨(R Z2670 u36 36),(R Z6751 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3575,(R Z7225 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3854,(R Z7503 u88 88),(R Z188 u76 76)⟩,⟨Z1167,(R (R Z5762 u36 36) u100 100),Z1167,Z1167⟩,⟨(R Z2081 u100 100),(R Z6374 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2911 u88 88) u128 128),(R (R Z6903 u82 82) u88 88),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨Z401,Z4890,(R Z7627 u110 110),Z401⟩,⟨Z1371,Z5979,Z1371,Z1371⟩,⟨Z2241,Z6535,Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7035,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,Z5264,Z7779,Z688⟩,⟨(R u26 Z1512 26),Z6096,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2514 49),Z6667,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,Z7144,Z3328,Z3328⟩⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R (R Z5400 u22 22) u86 86),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6203 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z2699 u100 100),Z6776,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3632,(R Z7246 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R (R Z7288 u82 82) u110 110),(R u65 Z21 65)⟩,⟨Z971,Z5456,Z971,Z971⟩,⟨(R u38 Z1942 38),Z6246,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2775 u22 22),(R Z6814 u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u38 Z262 38),Z4769,(R Z7529 u88 88),(R u38 Z262 38)⟩,⟨(R Z1205 u22 22),(R (R Z5783 u36 36) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2134 u97 97),Z6423,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2986,(R Z6953 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z5127,(R Z7663 u110 110),(R u26 (R u12 Z471 12) 26)⟩,⟨(R u26 Z1407 26),Z6019,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2343 u110 110),Z6572,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3208,(R Z7086 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z721 u110 110),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6130,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z6712,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R Z7180 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z7336,(R u65 Z62 65)⟩,⟨Z987,Z5601,Z987,Z987⟩,⟨Z2015,Z6288,Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6845,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4796 u22 22) u86 86),(R Z7555 u88 88),(R u79 Z335 79)⟩,⟨(R u26 Z1290 26),Z5848,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u44 Z2150 44),Z6460,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3045 127),Z6981,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5175,Z7696,(R u79 Z556 79)⟩,⟨Z1447,(R Z6046 u88 88),Z1447,Z1447⟩,⟨(R u38 Z2362 38),Z6607,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3253 127),Z7106,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5360 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6155 u110 110),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2622 113),Z6736,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R (R (R Z7211 u82 82) u88 88) u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,Z7471,(R u65 Z118 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5712 u36 36) u100 100),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u38 Z2045 38),(R Z6350 u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2882,Z6888,Z2882,Z2882⟩⟩,⟨⟨Z376,Z4853,(R Z7584 u110 110),Z376⟩,⟨(R u26 Z1306 26),Z5958,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6500,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3099,Z7013,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5204 u22 22) u86 86),Z7745,(R u15 Z634 15)⟩,⟨Z1494,Z6075,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6639 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7124 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z6180 u82 82) u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2678,(R Z6756 u82 82),Z2678,Z2678⟩,⟨Z3589,(R Z7229 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3862,(R Z7509 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R (R Z5766 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2104 u33 33),(R (R Z6386 u88 88) u110 110),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2932 49),(R Z6907 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z405 u88 88),Z4899,Z7633,(R Z405 u88 88)⟩,⟨Z1382,Z5986,Z1382,Z1382⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6540,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u127 Z3154 127),(R Z7042 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,(R (R Z5269 u36 36) u100 100),Z7800,Z692⟩,⟨Z1529,(R Z6102 u82 82),Z1529,Z1529⟩,⟨(R u113 Z2525 113),(R Z6690 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,Z7151,Z3357,Z3357⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z5405 u22 22) u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u38 Z1926 38),(R Z6211 u82 82),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2718 49),Z6790,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3641,(R (R Z7253 u82 82) u110 110),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3704,(R Z7292 u82 82),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z975,Z5461,Z975,Z975⟩,⟨Z1977,Z6254,Z1977,Z1977⟩,⟨(R Z2801 u86 86),Z6819,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z294 u86 86),Z4781,(R Z7537 u88 88),(R Z294 u86 86)⟩,⟨(R u26 Z1241 26),(R (R Z5788 u36 36) u100 100),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u44 Z2138 44),Z6438,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3002,(R Z6958 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z492,Z5144,Z7670,Z492⟩,⟨(R u12 Z1413 12),Z6024,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2349,Z6580,Z2349,Z2349⟩,⟨(R (R Z3224 u110 110) u128 128),(R (R Z7091 u88 88) u110 110),(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5324 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1627,Z6135,Z1627,Z1627⟩,⟨(R u113 Z2570 113),Z6718,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R Z7186 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z7359,(R u65 Z68 65)⟩,⟨Z995,(R (R Z5610 u36 36) u100 100),Z995,Z995⟩,⟨Z2024,(R Z6296 u88 88),Z2024,Z2024⟩,⟨(R u127 Z2850 127),Z6866,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4802,(R (R Z7563 u88 88) u110 110),(R u79 Z344 79)⟩,⟨(R u26 Z1294 26),Z5855,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2154,(R Z6478 u110 110),Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z6990,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z5179,Z7710,(R u44 (R u12 Z578 12) 44)⟩,⟨Z1469,Z6052,Z1469,Z1469⟩,⟨(R u38 Z2366 38),(R Z6616 u110 110),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3257 127),Z7110,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5365 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6160,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2633 113),Z6742,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z7215 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R Z7491 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5716 u36 36) u100 100),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2064,(R Z6363 u88 88),Z2064,Z2064⟩,⟨Z2886,Z6892,Z2886,Z2886⟩⟩,⟨⟨Z380,(R (R Z4861 u36 36) u100 100),(R Z7601 u110 110),Z380⟩,⟨(R u26 Z1311 26),(R Z5963 u82 82),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u44 Z2198 44),(R Z6518 u110 110),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3118 u108 108) u128 128),Z7019,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z648 79),Z5211,Z7752,(R u79 Z648 79)⟩,⟨Z1499,(R Z6086 u110 110),Z1499,Z1499⟩,⟨(R u44 Z2467 44),Z6648,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3274 63),Z7129,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5390 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1874 38),(R Z6190 u82 82),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2686,(R Z6762 u82 82),Z2686,Z2686⟩,⟨Z3613,(R Z7235 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3874,(R Z7513 u88 88),(R u1 Z201 1)⟩,⟨Z1187,(R (R Z5771 u36 36) u100 100),Z1187,Z1187⟩,⟨(R Z2109 u33 33),(R Z6391 u88 88),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2946 113),(R Z6915 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z5072,(R Z7639 u110 110),(R u1 Z426 1)⟩,⟨Z1390,Z5994,Z1390,Z1390⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6548,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u127 Z3165 127),(R Z7046 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z696,(R (R Z5274 u36 36) u100 100),Z7816,Z696⟩,⟨(R (R Z1547 u86 86) u90 90),Z6107,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),(R Z6695 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,Z7161,Z3393,Z3393⟩⟩,⟨⟨Z950,(R (R Z5410 u22 22) u86 86),Z950,Z950⟩,⟨(R u38 Z1930 38),(R (R Z6220 u82 82) u110 110),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2732 113),(R Z6795 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3647,(R Z7257 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3729,(R Z7310 u88 88),(R u1 Z38 1)⟩,⟨Z979,Z5491,Z979,Z979⟩,⟨Z2001,Z6264,Z2001,Z2001⟩,⟨(R (R Z2805 u86 86) u102 102),Z6826,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4787 u22 22) u86 86),(R Z7544 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1274,Z5825,Z1274,Z1274⟩,⟨Z2142,Z6446,Z2142,Z2142⟩,⟨(R Z3013 u90 90),Z6970,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5151 u36 36) u100 100),Z7677,(R (R Z509 u76 76) u90 90)⟩,⟨Z1429,Z6031,Z1429,Z1429⟩,⟨Z2354,Z6594,Z2354,Z2354⟩,⟨(R (R Z3229 u110 110) u128 128),Z7096,(R (R Z3229 u110 110) u128 128),(R (R Z3229 u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1644,Z6140,Z1644,Z1644⟩,⟨(R Z2593 u82 82),Z6728,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3493,(R Z7200 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,Z7381,(R u1 Z91 1)⟩,⟨Z1016,Z5639,Z1016,Z1016⟩,⟨Z2029,Z6312,Z2029,Z2029⟩,⟨Z2860,(R Z6878 u110 110),Z2860,Z2860⟩⟩,⟨⟨Z356,Z4810,Z7567,Z356⟩,⟨(R u26 Z1298 26),Z5859,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2171,Z6486,Z2171,Z2171⟩,⟨(R u127 Z3063 127),Z6995,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R (R Z5193 u22 22) u86 86),Z7717,(R u44 (R u12 Z583 12) 44)⟩,⟨Z1480,Z6062,Z1480,Z1480⟩,⟨Z2401,Z6622,Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z7115,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5369 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6166,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2645,Z6747,Z2645,Z2645⟩,⟨Z3551,(R Z7219 u82 82),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3843,(R Z7499 u88 88),(R u12 Z158 12)⟩,⟨Z1129,Z5741,Z1129,Z1129⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6368 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2906 u128 128),Z6899,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z392,(R (R Z4865 u36 36) u100 100),(R Z7614 u110 110),Z392⟩,⟨Z1364,(R Z5974 u88 88),Z1364,Z1364⟩,⟨(R Z2236 u108 108),Z6526,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3123 u108 108) u128 128),(R Z7031 u110 110),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z659 79),Z5236,(R Z7763 u110 110),(R u79 Z659 79)⟩,⟨Z1504,Z6091,Z1504,Z1504⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6660 u110 110),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3320,Z7136,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5394 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1913,(R Z6198 u82 82),Z1913,Z1913⟩,⟨Z2695,Z6767,Z2695,Z2695⟩,⟨Z3617,(R Z7240 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3881,(R Z7519 u88 88),(R u65 Z226 65)⟩,⟨Z1191,(R (R Z5775 u36 36) u100 100),Z1191,Z1191⟩,⟨Z2115,Z6402,Z2115,Z2115⟩,⟨(R u113 Z2955 113),Z6945,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),Z7645,(R u65 Z441 65)⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6000,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨Z2300,Z6559,Z2300,Z2300⟩,⟨Z3190,Z7057,Z3190,Z3190⟩⟩,⟨⟨Z705,Z5295,Z7830,Z705⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6115 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R Z6700 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,(R Z7169 u110 110),Z3399,Z3399⟩⟩,⟨⟨Z961,(R (R Z5414 u22 22) u86 86),Z961,Z961⟩,⟨(R u38 Z1934 38),(R Z6227 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2743 113),(R Z6799 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,(R Z7265 u82 82),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36918 ok36918)
