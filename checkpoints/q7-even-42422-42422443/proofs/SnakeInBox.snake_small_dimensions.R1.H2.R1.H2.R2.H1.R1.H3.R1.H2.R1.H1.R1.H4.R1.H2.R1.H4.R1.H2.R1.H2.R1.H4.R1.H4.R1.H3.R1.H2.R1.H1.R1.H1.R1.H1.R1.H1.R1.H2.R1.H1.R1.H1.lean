import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s37059 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3293511) (lf 111063291478076) (lf 90119)) (node (lf 221199) (lf 1008922875703066708) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 1008898683561574440) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 7453367386077380771848) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (node (lf 101166412513416) (lf 963849490866470928) (lf 101166412513416) (lf 101166412513416)) (node (lf 8634058124478159274122) (lf 94566053969964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 8117477196528920117260) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 774711505823563816) (lf 11745222795) (lf 11745222795)) (node (lf 63225878437907) (lf 8053587992) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327672045637) (lf 113257751363636) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443613405) (lf 101166210285606) (lf 16443613405) (lf 16443613405))) (node (node (lf 13745439023113) (lf 927841589735833654) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023605) (lf 1008892084880932892) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853205) (lf 8053981248) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 115462277578826) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3408215) (lf 8117477227315245695044) (lf 1597587)) (node (lf 4362346521) (lf 123158389522528) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 981879282806980652) (lf 1630279) (lf 1630279)) (node (lf 128108541313192) (lf 7453151215494289850380) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11476770955) (lf 963859940119330832) (lf 11476770955) (lf 11476770955)) (node (lf 129205167038635) (lf 774711497837576216) (lf 129205167038635) (lf 129205167038635)) (node (lf 43435743043599) (lf 7822320302841473335342) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443547861) (lf 101165002326036) (lf 16443547861) (lf 16443547861))) (node (node (lf 9731940489) (lf 107213926957100) (lf 9731940489) (lf 9731940489)) (node (lf 3557187605) (lf 1008923970718318616) (lf 3557187605) (lf 3557187605)) (node (lf 990909030104334484) (lf 954863182198341686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720445434587955310) (lf 127554758180906) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 6107389979) (lf 107214866874426) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 8265096193911231774748) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589652128) (lf 113257751363660) (lf 140752589652128) (lf 140752589652128)) (node (lf 3309861) (lf 134155988795496) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 120959567364166) (lf 10000375941)) (node (lf 1315106070263562244) (lf 7822122127965194256400) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8486466154191170060422) (lf 837764096207568940) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 107761535320076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 10939367448) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094009357) (lf 95661001654296) (lf 4094009357) (lf 4094009357)) (node (lf 15034073288) (lf 102258876825652) (lf 15034073288) (lf 15034073288)) (node (lf 13872528070710259515496) (lf 9002812830075578630164) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161436819) (lf 107214061174830) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508503) (lf 774704902915325980) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 1008908577555349562) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 1458226) (lf 3162371) (lf 3162371))) (node (node (lf 85835946946058649289785356) (lf 10939662400) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1126003273486450858) (lf 774711502937882664) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990819) (lf 8265105231896812109908) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 9002920932959310135346) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 127558113624156) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 79169132593168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044945627757707400) (lf 981879282807177260) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 8707691942095406694412) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907278172292) (lf 819744752848519196) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 25841409253391) (lf 8053489688) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410819158163) (lf 109956263641140) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315707) (lf 108861583835156) (lf 16846315707) (lf 16846315707))) (node (node (lf 954848892909928580) (lf 113262784528436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675685277862) (lf 981870486713958428) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1126020317460381850) (lf 116553870311488) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293453) (lf 1540156) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682637) (lf 119857706909772) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658630518499183001628) (lf 900812289551695912) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 15906676933) (lf 81372987424776) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 108863999754296) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 115461338054716) (lf 1138821)) (node (lf 1319063) (lf 981902379597906006) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 783720898263105580) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 111059801817096) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900799099506311300) (lf 756694357259911184) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1044936279962468488) (lf 774704900767711256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59929625469003) (lf 954858784151732270) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 120955675049996) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 900827139132686376) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 113254932774936) (lf 133602945163411) (lf 133602945163411)) (node (lf 12544308438262509879316) (lf 116555749425204) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058959936815324) (lf 107763280150566) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 31338296188937) (lf 1008913531129298998) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737953443865) (lf 7822320292945868685340) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890928797) (lf 981894675969966152) (lf 123709890928797) (lf 123709890928797)) (node (lf 3473693) (lf 129755928952906) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 8117513256112264724548) (lf 1409359877)) (node (lf 6510092321) (lf 79168327057424) (lf 6510092321) (lf 6510092321)) (node (lf 98531217785703672605851654) (lf 819749694476828716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 6936723446222775697420) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 1008913528579162128) (lf 11476885643) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 900812289282998296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 95665028431918) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 111060607123476) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 954857689941966892) (lf 1204243) (lf 1204243)) (node (lf 3825639445) (lf 756690502795198492) (lf 3825639445) (lf 3825639445)) (node (lf 1098999269653250196) (lf 7822320307239519846454) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056439) (lf 7231970447087142141994) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 5100822592) (lf 14698127515) (lf 14698127515)) (node (lf 67623924949035) (lf 8265123215508996046876) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 116555749425228) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 9002839868166017318962) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3309923) (lf 115462277578826) (lf 1105927)) (node (lf 10847144912192706764806) (lf 756683905725431824) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 40136939708425) (lf 954857684640202796) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722466349) (lf 1146892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000834017453136196747268) (lf 117658683621400) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11068532865973856059404) (lf 95665565057048) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15034024080) (lf 1008908577555300404) (lf 15034024080) (lf 15034024080)) (node (lf 13872528070710259417144) (lf 101165002326036) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 29139004497941) (lf 1008901984982138926) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512781245968597014) (lf 774704905331245084) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 67626072694859) (lf 954865381221695546) (lf 67626072694859) (lf 67626072694859)) (node (lf 3285391) (lf 103366441533496) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 109962102145096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 900812289283096616) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 116556286525524) (lf 7852597349) (lf 7852597349)) (node (lf 3162419) (lf 129754318340146) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 134155988795496) (lf 13745036271623)) (node (lf 2751782921) (lf 963849490866274320) (lf 2751782921) (lf 2751782921)) (node (lf 50033081278475) (lf 8265069181109560524844) (lf 50033081278475) (lf 50033081278475)) (node (lf 1076488969238724782) (lf 103363488743436) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140973575) (lf 89620667269148) (lf 1140973575) (lf 1140973575)) (node (lf 1360147563759845390) (lf 1008906378532012056) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 8929206034056162730178) (lf 1008916274136809524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846332141) (lf 8707773011286746021908) (lf 16846332141) (lf 16846332141))) (node (node (lf 1677910023) (lf 119859854393396) (lf 1677910023) (lf 1677910023)) (node (lf 1515577) (lf 819740899189112860) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 7516815424) (lf 53332555816989) (lf 53332555816989)) (node (lf 3440913) (lf 134153036005436) (lf 3440913) (lf 3440913))) (node (node (lf 121508719730837) (lf 10939662412) (lf 121508719730837) (lf 121508719730837)) (node (lf 12684992669) (lf 1008898681950797864) (lf 12684992669) (lf 12684992669)) (node (lf 7047274535) (lf 97865662087176) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 115461069619256) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 129754989428796) (lf 1138823)) (node (lf 1237135) (lf 117660831318102) (lf 1237135) (lf 1237135)) (node (lf 97926681115943859833552900) (lf 819749693805723692) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807456308923179341512744) (lf 120955406614536) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1138699) (lf 107212047810576) (lf 1138699) (lf 1138699)) (node (lf 58827831894059) (lf 85766202163224) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458639373) (lf 837765193303277614) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 8707854071681992327180) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224988445433233416) (lf 783720904101576748) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1089971177395601554) (lf 123151745384472) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319301) (lf 117655797940276) (lf 134704470319301) (lf 134704470319301)) (node (lf 1126034063100707004) (lf 115459861659686) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10330428896601853558792) (lf 102265520750650) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94300641405253634983526424) (lf 963856087936237596) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1843297) (lf 7822347338732888768584) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 134154512400466) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106501) (lf 3293533) (lf 129755526299716) (lf 106501)) (node (lf 123156108116112) (lf 1008885487810838544) (lf 123156108116112) (lf 123156108116112)) (node (lf 113812943986823) (lf 819749698234925100) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846266603) (lf 6936741460621285212172) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 107212852920344) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 94561490010136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714383) (lf 8265096203806836424750) (lf 16040714383) (lf 16040714383)) (node (lf 16577880279) (lf 127553281785876) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 10134659219) (lf 10134659219)) (node (lf 7852236853) (lf 756690504405811228) (lf 7852236853) (lf 7852236853)) (node (lf 135804116164807) (lf 100063611813942) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105473) (lf 7453367404769078444074) (lf 2105473) (lf 2105473))) (node (node (lf 14698111115) (lf 116559171977280) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 85769960947740) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 117655797940300) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 8117414167024857743410) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 134153975529546) (lf 4765048839)) (node (lf 100616656707719) (lf 774698305040252944) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 94565516705836) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 134149814779916) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 86321394720901) (lf 10939662360) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304812884109) (lf 109955995041816) (lf 130304812884109) (lf 130304812884109)) (node (lf 50033483997203) (lf 5100798004) (lf 50033483997203) (lf 50033483997203)) (node (lf 8255332411) (lf 8560136008302017871892) (lf 8255332411) (lf 8255332411))) (node (node (lf 83417800140907063963435012) (lf 107214061633582) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 7822203199355556839452) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 954865383637680186) (lf 121510733439131) (lf 121510733439131)) (node (lf 3482023) (lf 115461069619256) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230805) (lf 1008916280780783688) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504365) (lf 819747495453573160) (lf 33539064504365) (lf 33539064504365)) (node (lf 893029) (lf 123153356292192) (lf 893029) (lf 893029)) (node (lf 3424567) (lf 7453331383668640809016) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825541129) (lf 837748700628860944) (lf 3825541129) (lf 3825541129)) (node (lf 129207314800843) (lf 954857687056285740) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171752) (lf 7453367388276404027404) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301723147) (lf 954852741669879836) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971407) (lf 109955995140120) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 116553870311476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846266557) (lf 120956211920916) (lf 16846266557) (lf 16846266557))) (node (node (lf 5838659603) (lf 10939662388) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558569) (lf 7600896313666168111132) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767885) (lf 963886874261880896) (lf 53332555767885) (lf 53332555767885)) (node (lf 3178773) (lf 120959433146436) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615939732) (lf 954876383787122766) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664571351072) (lf 8265069178910537269288) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 16577798375) (lf 115457848393736) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 134152767569976) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3227987) (lf 7453376426261984362564) (lf 1204363)) (node (lf 2214830097) (lf 119859854639194) (lf 2214830097) (lf 2214830097)) (node (lf 954873085387358340) (lf 94563100688428) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108541542600) (lf 81373255860236) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2885902347) (lf 89619861962768) (lf 2885902347) (lf 2885902347)) (node (lf 102816082665643) (lf 954848888546885656) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249052438445024641036) (lf 927837185984954414) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 66528305913909) (lf 93468420816916) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 79724190736521) (lf 819749701120606252) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 113257751363608) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 123153356161076) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056879) (lf 107763548586026) (lf 1056879) (lf 1056879))) (node (node (lf 1946378259) (lf 981886984287633466) (lf 1946378259) (lf 1946378259)) (node (lf 12416630952) (lf 85769960652828) (lf 12416630952) (lf 12416630952)) (node (lf 1585337444088905760) (lf 954876376337989708) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3178789) (lf 1998964) (lf 3178789) (lf 3178789)))) (node (node (node (lf 565253) (lf 3440993) (lf 9003074065242245660740) (lf 565253)) (node (lf 6778429485) (lf 702640710196887568) (lf 6778429485) (lf 6778429485)) (node (lf 118211393151111) (lf 7600896322462261133356) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 8117333081340843999244) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 13086654488) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315234859) (lf 954857684640038936) (lf 7315234859) (lf 7315234859)) (node (lf 15101190345) (lf 100059853537332) (lf 15101190345) (lf 15101190345)) (node (lf 16577650871) (lf 7231925398996240449556) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 95662008336430) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 774704901304713244) (lf 1499191) (lf 1499191)) (node (lf 118211594469526) (lf 102259682181178) (lf 118211594469526) (lf 118211594469526)) (node (lf 8657969249) (lf 101167015591986) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537050976269) (lf 119857706909760) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 7379472340983537303592) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 123153356161100) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 107764085456946) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 127557442535506) (lf 13355786375)) (node (lf 127005338427527) (lf 8264916043329066860560) (lf 127005338427527) (lf 127005338427527)) (node (lf 15638012101) (lf 8265042159511796252716) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 7231952416195958210572) (lf 7584211023) (lf 7584211023))) (node (node (lf 6346382602072256233604) (lf 756694358065217564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674252) (lf 117653515960344) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120410953392339) (lf 119852807749684) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056427) (lf 107762072190996) (lf 2056427) (lf 2056427))) (node (node (lf 85771907383428) (lf 109964249595956) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418983) (lf 900805692213329948) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820241098) (lf 1008916274136809536) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227913) (lf 129754720993336) (lf 3227913) (lf 3227913))) (node (node (lf 88521223348365) (lf 116553870311491) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977629) (lf 900812289283194920) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906709733) (lf 76974940848136) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 7453367412465659838520) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335497) (lf 900799095412162576) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173398212802) (lf 981879284283686956) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 8707745985290935238668) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 1008895937198424092) (lf 9731956875) (lf 9731956875)) (node (lf 130853629116558) (lf 117653516058648) (lf 130853629116558) (lf 130853629116558)) (node (lf 51132995624981) (lf 7516815412) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248985277) (lf 8707854076080038838292) (lf 17248985277) (lf 17248985277))) (node (node (lf 12282159239) (lf 107214598045750) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 900805692213428252) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839366271999003951132) (lf 116556286296128) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 3408153) (lf 115462009143366) (lf 3408153) (lf 3408153))) (node (node (lf 270363) (lf 113262784806990) (lf 270363) (lf 270363)) (node (lf 565315) (lf 954855487496159272) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 134149546344456) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 107764756545596) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3162443) (lf 8117477222917199183932) (lf 155655)) (node (lf 188431) (lf 1008922877850550356) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 92367030714408) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 107761266884616) (lf 1908841) (lf 1908841))) (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (node (lf 127555698237606) (lf 981863889644388368) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132458688581) (lf 95661807009838) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 8707773006888699510796) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 783718705078321192) (lf 13892706443) (lf 13892706443)) (node (lf 11289920813158069854226) (lf 109956263641112) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 51132995510293) (lf 963886874261880884) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443613373) (lf 103365233573926) (lf 16443613373) (lf 16443613373))) (node (node (lf 31337759301641) (lf 954863187500105782) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638497305) (lf 85769423683612) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733455517) (lf 927851479636213832) (lf 121510733455517) (lf 121510733455517)) (node (lf 3375389) (lf 1654858) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 8707773037675025088580) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 10939727984) (lf 6509830169) (lf 6509830169)) (node (lf 47834058006599) (lf 1008900880973856812) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108407095464) (lf 81373255860236) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13624254603) (lf 981874338628845584) (lf 13624254603) (lf 13624254603)) (node (lf 129204227498123) (lf 92362466721816) (lf 129204227498123) (lf 129204227498123)) (node (lf 1504262753983479822) (lf 8265042160611307880494) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 134706416615636) (lf 103364025614356) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10805715085) (lf 94568939356204) (lf 10805715085) (lf 10805715085)) (node (lf 7852171315) (lf 123152819290136) (lf 7852171315) (lf 7852171315)) (node (lf 1098999269653364884) (lf 1008906378532094006) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105595) (lf 129753781469226) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 102265521111098) (lf 10537361555) (lf 10537361555)) (node (lf 33539064422427) (lf 954848890426392604) (lf 33539064422427) (lf 33539064422427)) (node (lf 942187) (lf 963886874261880908) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 134156257230956) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 127556637229126) (lf 13221601413)) (node (lf 1315106070263595012) (lf 8264843985735028801552) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 8486466157489704943750) (lf 900814488306450476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 108861046964236) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932933) (lf 5100822552) (lf 42333143932933) (lf 42333143932933)) (node (lf 7315365933) (lf 95661806960664) (lf 7315365933) (lf 7315365933)) (node (lf 13826064528) (lf 900822184887795764) (lf 13826064528) (lf 13826064528)) (node (lf 113643749955258445950943288) (lf 6936804515414115024916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7748434236364146507923) (lf 95668450983982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 7600833263271384809500) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 102262098100282) (lf 51133398278219) (lf 51133398278219)) (node (lf 3187075) (lf 120958225186866) (lf 3187075) (lf 3187075))) (node (node (lf 85837127537679366701088780) (lf 13087146048) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126003273486450842) (lf 7822203205952626606120) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8929278100447367282850) (lf 8265123246295321624660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408175) (lf 115460666966066) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 129757136912476) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 900799095143563280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1008900880974053420) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 9002839847275296391180) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479523460) (lf 837759151358033948) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026049810471) (lf 100059853537304) (lf 61026049810471) (lf 61026049810471)) (node (lf 133604958691475) (lf 927851479636181044) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846250203) (lf 9002902902068126203924) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558702747780) (lf 116559171977268) (lf 116558702747780) (lf 116558702747780)) (node (lf 1107986675685277846) (lf 1008892084880834588) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810525) (lf 117653516156992) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 120958896275516) (lf 3326221) (lf 3326221))) (node (node (lf 121508719763613) (lf 119859854393420) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399599773) (lf 8265042157312772997160) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443547845) (lf 9002677715489687502856) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 111063023042616) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 9002956967253887303740) (lf 1204357)) (node (lf 1319055) (lf 1008923975214694486) (lf 1319055) (lf 1319055)) (node (lf 46734412161093) (lf 7822203208151649861676) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 8117477194329896861704) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900812293645844612) (lf 774708755769425936) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 127555698237576) (lf 783712100156669976) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132458688525) (lf 1008901980485484590) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 127552744914956) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 92369916100648) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 116553870311448) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785989) (lf 116556286296116) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058959936815292) (lf 8707745999584586399782) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 84626873552489231146975240) (lf 102265520652346) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 8265042150715703230492) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304989) (lf 1008916274136842312) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 134153975529546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73733) (lf 3391835) (lf 9002956971651933814852) (lf 73733)) (node (lf 10805813393) (lf 79169132363792) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821732469624815622) (lf 7822239236948668891180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 7231871351402665394188) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 89619862257680) (lf 13624369291) (lf 13624369291)) (node (lf 8633913991695816810658) (lf 92364077334552) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13893197967) (lf 7822347324439237607470) (lf 13893197967) (lf 13893197967)) (node (lf 7986896951) (lf 115458653700116) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422724115) (lf 954870334929666092) (lf 3422724115) (lf 3422724115)) (node (lf 7852204085) (lf 6862945485923151052828) (lf 7852204085) (lf 7852204085)) (node (lf 1761367) (lf 900819989085880374) (lf 1761367) (lf 1761367)) (node (lf 2056431) (lf 7748479281151949111338) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 13086851136) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446281242) (lf 981870488727535644) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990885) (lf 116556286296140) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 7231970451485188653106) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 8117513259410799607882) (lf 1006706695)) (node (lf 100617059377319) (lf 756683907336044560) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 963864884029161516) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429720636300764741676) (lf 120955675049996) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 86321394720907) (lf 117660831105048) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915460059277) (lf 100059182432280) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 102262098051124) (lf 1728595) (lf 1728595)) (node (lf 13872528070710125199416) (lf 8117396136133673811988) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 46731190542357) (lf 1008913530592428078) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 774704905868115996) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191374874) (lf 1008908577555447866) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3293443) (lf 107764488110136) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736230924) (lf 954873085252239432) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026805) (lf 954855485616848936) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 1008923971792142422) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 134152364916786) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 134156257230956) (lf 13745036271621)) (node (lf 7046766631) (lf 1008885487811067920) (lf 7046766631) (lf 7046766631)) (node (lf 99740291233317385855918146) (lf 927836088755142700) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129856946281) (lf 8117414146134136815628) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 85767007789084) (lf 3154255887) (lf 3154255887)) (node (lf 11142328842320922066958) (lf 100063611633688) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8043744303020015894674) (lf 109958679560244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332125) (lf 115458653700116) (lf 16846332125) (lf 16846332125))) (node (node (lf 3691192343) (lf 123156241842228) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558581) (lf 837755296893321244) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294605) (lf 8053686336) (lf 51133398294605) (lf 51133398294605)) (node (lf 3457297) (lf 108864805060676) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730829) (lf 13087146060) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916332482716) (lf 92366493548584) (lf 103916332482716) (lf 103916332482716)) (node (lf 7986798631) (lf 101164197019656) (lf 7986798631) (lf 7986798631)) (node (lf 3522881) (lf 120958627840056) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 134153036005436) (lf 1204359)) (node (lf 87971266216078) (lf 1008926176385433690) (lf 87971266216078) (lf 87971266216078)) (node (lf 125908377215173) (lf 837764092583641132) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751456828358694338600) (lf 127552476479496) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 837759150552727568) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380318609451) (lf 900805692213133336) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 59928551661581) (lf 7822257252446690033710) (lf 59928551661581) (lf 59928551661581)) (node (lf 16309182643) (lf 9003001976861882023948) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784716) (lf 94568939159596) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1089973376418857106) (lf 7516815384) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 117112149942421) (lf 1008926169741606964) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153055660864929980) (lf 97867943788586) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10330428900450345598984) (lf 927843788759089210) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416630952) (lf 981870486714155036) (lf 12416630952) (lf 12416630952)) (node (lf 193522637217884) (lf 954873079682203720) (lf 193522637217884) (lf 193522637217884)) (node (lf 3473695) (lf 1802332) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 134153572876356) (lf 4630618117)) (node (lf 1368227) (lf 79172890460176) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 837764092986343468) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 7231889365801174908940) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559947) (lf 92369915805720) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 819749693805658136) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 954858786031042606) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880247) (lf 129752305074196) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 94568939651116) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299797) (lf 8043537106642709839900) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211661586583) (lf 954863184614424630) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034801) (lf 8117477213021594533930) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 116561319460928) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 6420241649148895789096) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 1008926169741606988) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 8560136024794692288562) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 8707854105766852788298) (lf 9597689991)) (node (lf 127005875314855) (lf 7379472327789397770256) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 94566053576748) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 6936777489418304241676) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 13087146008) (lf 95117487743109) (lf 95117487743109)) (node (lf 103365704237196) (lf 5100699672) (lf 103365704237196) (lf 103365704237196)) (node (lf 63228026216531) (lf 113254932676660) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255266907) (lf 9002857866071852417044) (lf 8255266907) (lf 8255266907))) (node (node (lf 83418980840616371454885892) (lf 102265520603188) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 819740897712701468) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 981886981401952314) (lf 138003542139083) (lf 138003542139083)) (node (lf 3383707) (lf 1507384) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186381) (lf 109964249989192) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504349) (lf 819747496258879528) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564549) (lf 5460866824533992112136) (lf 7852564549) (lf 7852564549)) (node (lf 3522871) (lf 103366441533496) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 7046897705) (lf 79169937997840) (lf 7046897705) (lf 7046897705)) (node (lf 120410416439435) (lf 8265105209906579554348) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 107761535320076) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154239495) (lf 954870333855924252) (lf 3154239495) (lf 3154239495)) (node (lf 96218677297294) (lf 5100797976) (lf 96218677297294) (lf 96218677297294)) (node (lf 1744981) (lf 117653516156980) (lf 1744981) (lf 1744981)) (node (lf 16846135485) (lf 127553281785876) (lf 16846135485) (lf 16846135485))) (node (node (lf 5838921751) (lf 10939727924) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 7822257242551085383708) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555767837) (lf 981901273039798336) (lf 53332555767837) (lf 53332555767837)) (node (lf 3277077) (lf 127556503011396) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615939724) (lf 963883580894396494) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1441222253865304096) (lf 927833890268758056) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 15638257863) (lf 1114120) (lf 15638257863) (lf 15638257863)) (node (lf 3227973) (lf 8707854095871248138296) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335435) (lf 3277139) (lf 108864805060676) (lf 1335435)) (node (lf 4362346525) (lf 123156241973344) (lf 4362346525) (lf 4362346525)) (node (lf 1026930679425286276) (lf 927836086473228332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108541542568) (lf 6789068428839538032652) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5033517067) (lf 927831143100301328) (lf 5033517067) (lf 5033517067)) (node (lf 96218878664843) (lf 1008892084880637976) (lf 96218878664843) (lf 96218878664843)) (node (lf 12249124504285601153036) (lf 954858784151830574) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13724918087124272316500) (lf 6789167512429386874900) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731956877) (lf 837764099630121004) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864371) (lf 1008922871206674456) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 8053981236) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007735) (lf 108863060230186) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 1008908582051905594) (lf 3959660571) (lf 3959660571)) (node (lf 12416630952) (lf 7822347314543632957468) (lf 12416630952) (lf 12416630952)) (node (lf 193522637217824) (lf 963883575726948428) (lf 193522637217824) (lf 193522637217824)) (node (lf 3195173) (lf 129757136912476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 111063962566726) (lf 9463472261)) (node (lf 1315079681447624708) (lf 702640711002193936) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 8486466157489772093634) (lf 7822257251347178405932) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250187) (lf 97865930522636) (lf 16846250187) (lf 16846250187))) (node (node (lf 42332338626565) (lf 10939269144) (lf 42332338626565) (lf 42332338626565)) (node (lf 33538124898317) (lf 1008900880973791256) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893181585) (lf 954863182198259764) (lf 13893181585) (lf 13893181585)) (node (lf 1112522164304265398) (lf 7305712375291212873748) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161207443) (lf 107214061076526) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 6862963500321660567580) (lf 31339772796967) (lf 31339772796967)) (node (lf 135254360342678) (lf 927843783054721082) (lf 135254360342678) (lf 135254360342678)) (node (lf 8657969217) (lf 103366038880306) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 119859854393408) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109979) (lf 774711499985092648) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 8053981260) (lf 1925315) (lf 1925315)) (node (lf 3375405) (lf 9002893911361545863218) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 129756465823826) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 774698308261478416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490495625) (lf 900814490990870572) (lf 13490495625) (lf 13490495625)) (node (lf 7584210991) (lf 7453313345080875483148) (lf 7584210991) (lf 7584210991))) (node (node (lf 702640716170477700) (lf 774708756574732316) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062952877763674252) (lf 119852807651352) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605092925651) (lf 123151745286196) (lf 133605092925651) (lf 133605092925651)) (node (lf 2056411) (lf 8117450179329202356244) (lf 2056411) (lf 2056411))) (node (node (lf 954848892909928580) (lf 10939367476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418967) (lf 85767007666204) (lf 135801968418967) (lf 135801968418967)) (node (lf 990912328639266970) (lf 109958679560256) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 134152767569976) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638229) (lf 116561319460940) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221912093) (lf 92364077531176) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 8707493781512778776584) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 107764488110136) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110510650499207) (lf 3416479) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160359) (lf 7822320286348798918672) (lf 128105521160359) (lf 128105521160359)) (node (lf 981897982089117834) (lf 981879284820557868) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 9002893890470824935436) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 1008913529384468508) (lf 9731956871) (lf 9731956871)) (node (lf 1071952929991475342) (lf 119852807749656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158341) (lf 8053686324) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248919773) (lf 9003001981259928535060) (lf 17248919773) (lf 17248919773))) (node (node (lf 14429642887) (lf 900827140072210486) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136281) (lf 85767007764508) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890978005) (lf 119854821228608) (lf 123709890978005) (lf 123709890978005)) (node (lf 3424537) (lf 1622086) (lf 3424537) (lf 3424537))) (node (node (lf 270359) (lf 113262784872526) (lf 270359) (lf 270359)) (node (lf 581699) (lf 954855488033030184) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 9002812823478508863496) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 8117450201319434911804) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3195211) (lf 8707773033276978577468) (lf 9518817189505810874372)) (node (lf 1288047087359016974) (lf 116561319690324) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1663171) (lf 783720896652492844) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 8707745983091911983112) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110512261177481) (lf 89619861536784) (lf 110512261177481) (lf 110512261177481)) (node (lf 127554691580040) (lf 1008885487811264528) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928551710789) (lf 900815587817979950) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 9002920912068589207564) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 837761900606865448) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 954873077803057176) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 981901273039798324) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443482301) (lf 1359910) (lf 16443482301) (lf 16443482301))) (node (node (lf 18143619751945) (lf 954870335600754742) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279119913) (lf 85769960554524) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 954873077803089992) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 120959835799626) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3473751) (lf 9002920942854914785348) (lf 1089541)) (node (lf 4362346513) (lf 13087211632) (lf 4362346513) (lf 4362346513)) (node (lf 56630151028807) (lf 94565516607532) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 8117234002149041668108) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 981891930814890000) (lf 11476787339) (lf 11476787339)) (node (lf 102816082649227) (lf 819747494782369816) (lf 102816082649227) (lf 102816082649227)) (node (lf 1504262753983447054) (lf 954858784151928878) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 107213927055404) (lf 10805715081) (lf 10805715081)) (node (lf 64324987412501) (lf 123153356161048) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098995421161226388) (lf 100063074844726) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105591) (lf 134151828045866) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 109964249595968) (lf 10537361547) (lf 10537361547)) (node (lf 67624059232299) (lf 954848890963263516) (lf 67624059232299) (lf 67624059232299)) (node (lf 13060808272824844976194) (lf 981901273039798348) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3162407) (lf 6936804531906789441586) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 129755660517446) (lf 13221666949)) (node (lf 1368103) (lf 702640714760290320) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 94563100786732) (lf 1646665) (lf 1646665)) (node (lf 62129722712141) (lf 111060070252556) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42334217805837) (lf 13086851096) (lf 42334217805837) (lf 42334217805837)) (node (lf 7315234829) (lf 95662612267032) (lf 7315234829) (lf 7315234829)) (node (lf 15034073232) (lf 102259682132020) (lf 15034073232) (lf 15034073232)) (node (lf 13872528070710259515448) (lf 7453313349478921994260) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 107214061273134) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 7822194192156302082076) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 900822185156345914) (lf 67626206978123) (lf 67626206978123)) (node (lf 3195139) (lf 129754318340146) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 10939727936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1126003273486385306) (lf 837761893560385576) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876069) (lf 1008922872280514644) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 120958225186866) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 134155183489116) (lf 7305658333200028598407)) (node (lf 1384489) (lf 79169937899536) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 94565516804140) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 7231970430594467725324) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 89620667170844) (lf 1171471) (lf 1171471)) (node (lf 1360147563759878182) (lf 900819985864507416) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 133605092909203) (lf 954873077803057204) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250171) (lf 111060607123476) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 116561319460916) (lf 1237015) (lf 1237015)) (node (lf 1107986675685179542) (lf 85769423585308) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555817045) (lf 119852807848000) (lf 53332555817045) (lf 53332555817045)) (node (lf 3375377) (lf 127555966140476) (lf 3375377) (lf 3375377))) (node (node (lf 103914386137229) (lf 123151745384515) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107373) (lf 900812292504485928) (lf 12685107373) (lf 12685107373)) (node (lf 1099008067021611204) (lf 91268592222216) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440961) (lf 8117477220718175928376) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 120958896275516) (lf 1335429)) (node (lf 1269911) (lf 1008923977362178134) (lf 1269911) (lf 1269911)) (node (lf 97926681079912863791333380) (lf 8043564137036567134252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 8707773004689676255240) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812294115631238) (lf 783715955024183312) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1400875) (lf 85765396856856) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 95665565106222) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 129751768203276) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 1008913530189774888) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 117653516156952) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206611) (lf 1008923970718318644) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058959936684220) (lf 108862791794726) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10330320810210796666888) (lf 107214866481210) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524816023577) (lf 927827290380402716) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832803997) (lf 109958679593032) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 1720402) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 120959433146436) (lf 4630585349)) (node (lf 15100813469) (lf 79169937670160) (lf 15100813469) (lf 15100813469)) (node (lf 118211393167559) (lf 8264961094718503436332) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 91268860657676) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 107212048302096) (lf 13624500363) (lf 13624500363)) (node (lf 8633859947400709554314) (lf 954855485616750616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 8265069182209072152622) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 1212436) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 963864889196724268) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864341) (lf 756690503600504860) (lf 64325255864341) (lf 64325255864341)) (node (lf 1540295949585891350) (lf 954863182198439990) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2023663) (lf 8117414162626811232298) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 113260637044800) (lf 14698111123) (lf 14698111123)) (node (lf 11585104750433446215706) (lf 1008892085954936860) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1876163) (lf 1008923970718318668) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 7453331380370105925682) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 120959835799626) (lf 2617319431)) (node (lf 96218610196615) (lf 756683910288834576) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259970569) (lf 981879282807078956) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 127552744914956) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743115) (lf 119859854393368) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884139) (lf 102258474123288) (lf 130304812884139) (lf 130304812884139)) (node (lf 50033618231379) (lf 102262634922036) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 8560117993903508357140) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 95668451278894) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 783712100559470620) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388745191309338) (lf 102262098198586) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3318163) (lf 108863999754296) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 963880284506996808) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026797) (lf 1008898681950601256) (lf 35738222026797) (lf 35738222026797)) (node (lf 860261) (lf 1008926170815397978) (lf 860261) (lf 860261)) (node (lf 3424565) (lf 9003001997752602951730) (lf 3424565) (lf 3424565)))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 79172353818640) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 8265096202707324796972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323242088) (lf 8707709956493916209164) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 107212853313564) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 102259682131992) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 109959216431156) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846332093) (lf 8117513229723985657876) (lf 16846332093) (lf 16846332093))) (node (node (lf 5838675991) (lf 123151745310772) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813337) (lf 7379535384781250838556) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294557) (lf 954876376337989696) (lf 51133398294557) (lf 51133398294557)) (node (lf 3490065) (lf 111063828348996) (lf 3490065) (lf 3490065))) (node (node (lf 6936696433977169445004) (lf 13087211596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1441187618913452064) (lf 92367030419496) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 6912794663) (lf 103363220307976) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 127555697705016) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 8707854098070271393852) (lf 1335431)) (node (lf 1318945) (lf 119857707090010) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 94562295382060) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608430249) (lf 129751499767816) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5033271307) (lf 89619861864464) (lf 5033271307) (lf 5033271307)) (node (lf 10994736874783114616842) (lf 85767007469592) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 59929625468941) (lf 900815587818078254) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224480056519836713138) (lf 9003074034455920082956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971784712) (lf 94562496708652) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929061901273685835922) (lf 8053686296) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319253) (lf 119854821228596) (lf 134704470319253) (lf 134704470319253)) (node (lf 1056891) (lf 101166478721066) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345582600) (lf 954870335869190202) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416630952) (lf 1008892084881031196) (lf 12416630952) (lf 12416630952)) (node (lf 193520556802080) (lf 954873080219074632) (lf 193520556802080) (lf 193520556802080)) (node (lf 3490079) (lf 1900648) (lf 3490079) (lf 3490079)))) (node (node (node (lf 172037) (lf 3375457) (lf 8707854102468317904964) (lf 172037)) (node (lf 1400995) (lf 6198808649475800924176) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 7379535393577343860780) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 7453250294686092181516) (lf 15906726059) (lf 15906726059))) (node (node (lf 42332338626571) (lf 94568939094040) (lf 42332338626571) (lf 42332338626571)) (node (lf 4094009387) (lf 94562295316504) (lf 4094009387) (lf 4094009387)) (node (lf 131405532717199) (lf 954858786567913518) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781975) (lf 134150351650836) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 94568939716652) (lf 12013707411) (lf 12013707411)) (node (lf 7852171285) (lf 8264898035527627112476) (lf 7852171285) (lf 7852171285)) (node (lf 135804116066455) (lf 1008906380142968886) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658034785) (lf 120957688315946) (lf 8658034785) (lf 8658034785))) (node (node (lf 8043618171440365453450) (lf 117658683621440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 774711498374479912) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 119854821228620) (lf 1892547) (lf 1892547)) (node (lf 3260715) (lf 9002857882564526833714) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 9003074068540780544074) (lf 10134560903)) (node (lf 100617059360903) (lf 774698305845559312) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012103) (lf 900814488574951468) (lf 15638012103) (lf 15638012103)) (node (lf 7584211051) (lf 97865930522636) (lf 7584211051) (lf 7584211051))) (node (node (lf 95118293082253) (lf 10939727896) (lf 95118293082253) (lf 95118293082253)) (node (lf 129754989961386) (lf 113254932578328) (lf 129754989961386) (lf 129754989961386)) (node (lf 63227757748243) (lf 116553870213172) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255135803) (lf 7453367392674450538516) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670547) (lf 10939269172) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 837755296490618908) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 109956263641152) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 120958627840056) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 113262784528460) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064438813) (lf 819747499211669544) (lf 33539064438813) (lf 33539064438813)) (node (lf 958565) (lf 76974940848136) (lf 958565) (lf 958565)) (node (lf 3178809) (lf 8707709980683172020280) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 1008885487811166224) (lf 7046766601) (lf 7046766601)) (node (lf 129206509461643) (lf 963864885774172204) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200723048) (lf 8117450174931155845132) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301723143) (lf 963859940924637212) (lf 5301723143) (lf 5301723143)) (node (lf 130853629149350) (lf 113254932676632) (lf 130853629149350) (lf 130853629149350)) (node (lf 51132995625029) (lf 119852807847988) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248985325) (lf 129752305074196) (lf 17248985325) (lf 17248985325))) (node (node (lf 12282159251) (lf 13087211572) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 8264979100320919928860) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555702301) (lf 1008922871206674496) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293461) (lf 129755526299716) (lf 3293461) (lf 3293461))) (node (node (lf 8117414155484147122316) (lf 1008919579315667022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441222253865271328) (lf 8043735271623384268840) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831)) (node (lf 3260741) (lf 7453367414664683094076) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 7748542345840383574084) (lf 1597579)) (node (lf 6509830173) (lf 123158389456992) (lf 6509830173) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 954857684640104492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1049465172316979368) (lf 6936642381429482881036) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 954852740864573456) (lf 9597722763) (lf 9597722763)) (node (lf 129204361732267) (lf 85769423388696) (lf 129204361732267) (lf 129204361732267)) (node (lf 12249124504285601103884) (lf 95665565204526) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724904574675183108148) (lf 6936741465019331723284) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9731956873) (lf 94568939257900) (lf 9731956873) (lf 9731956873)) (node (lf 4094074931) (lf 116555749425176) (lf 4094074931) (lf 4094074931)) (node (lf 134704470204565) (lf 900819985864589366) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007727) (lf 1392682) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 1008913531397734458) (lf 6107144219) (lf 6107144219)) (node (lf 1515688) (lf 927827293198991388) (lf 1515688) (lf 1515688)) (node (lf 17248821469) (lf 1008919572671742028) (lf 17248821469) (lf 17248821469)) (node (lf 3227941) (lf 134155183489116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 8117477228414757322822) (lf 10000343173)) (node (lf 1315106070263595048) (lf 7379400270195359711248) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 7896134315035445444742) (lf 8043618180232095678508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250155) (lf 101164465455116) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 13086752792) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723179) (lf 94565516541976) (lf 59927477723179) (lf 59927477723179)) (node (lf 15101190289) (lf 1008906378532012084) (lf 15101190289) (lf 15101190289)) (node (lf 66528440295481) (lf 97866467393556) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013756563) (lf 837765199141748782) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 774704902110019612) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254360244374) (lf 954865381221597242) (lf 135254360244374) (lf 135254360244374)) (node (lf 8657838145) (lf 107764085456946) (lf 8657838145) (lf 8657838145))) (node (node (lf 51131384569877) (lf 123156241842240) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260044443) (lf 7600833269868454576168) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 8265096221399022469198) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 9002902918560800620594) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 134154512400466) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 774698308798349328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595131529) (lf 954857684640301100) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449731119) (lf 101164465455116) (lf 7449731119) (lf 7449731119))) (node (node (lf 774698310208405636) (lf 783715955829489692) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129754989961356) (lf 123151745187864) (lf 129754989961356) (lf 129754989961356)) (node (lf 118211795902611) (lf 7516717108) (lf 118211795902611) (lf 118211795902611)) (node (lf 2056379) (lf 8707745989688981749780) (lf 2056379) (lf 2056379))) (node (node (lf 116558702747794) (lf 5100822580) (lf 116558702747794) (lf 116558702747794)) (node (lf 135801968320663) (lf 954848888547082268) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241050) (lf 109959216431168) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3178765) (lf 107764756545596) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682645) (lf 117658683621452) (lf 121506840682645) (lf 121506840682645)) (node (lf 33538661785629) (lf 954855485616947240) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241477) (lf 81372987424776) (lf 15638241477) (lf 15638241477)) (node (lf 3277117) (lf 8117450199120411656248) (lf 3277117) (lf 3277117)))) (node (node (node (lf 110512261111943) (lf 3359103) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402121) (lf 927820693310636048) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053955576127045770) (lf 1008900882047959084) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896947) (lf 108861046964236) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745239183) (lf 89620667564060) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 123151745286168) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 954876376337989684) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248919741) (lf 93469628776486) (lf 17248919741) (lf 17248919741))) (node (node (lf 14429905047) (lf 100066497495094) (lf 14429905047) (lf 14429905047)) (node (lf 35737953542185) (lf 927827290380304412) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 123152819290176) (lf 15101305051) (lf 15101305051)) (node (lf 3473689) (lf 129755660517446) (lf 3473689) (lf 3473689))) (node (node (lf 270351) (lf 963886881576763476) (lf 270351) (lf 270351)) (node (lf 614467) (lf 8265123222106065813544) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 101164197019656) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 8707746011679214305340) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 9002920938456868274236) (lf 1106053)) (node (lf 1319067) (lf 116561319755860) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 783720897457799212) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 108860778528776) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 756683911430455428) (lf 734172510832263184) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044936279962468488) (lf 79172890886160) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 42336231399437) (lf 95662612316206) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 115458116829196) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 92369916002344) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 109959216431128) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 1008922871206674484) (lf 64327135043605) (lf 64327135043605)) (node (lf 15906611389) (lf 7453367402570055188518) (lf 15906611389) (lf 15906611389))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279119897) (lf 900805692481929244) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305045) (lf 963880277192048712) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 127556905664586) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3539287) (lf 115461874925636) (lf 872488965)) (node (lf 6509830161) (lf 702640708586242064) (lf 6509830161) (lf 6509830161)) (node (lf 43435608825863) (lf 94566053478444) (lf 43435608825863) (lf 43435608825863)) (node (lf 8255283307) (lf 8707529812508821061644) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624270987) (lf 1008895936393117712) (lf 13624270987) (lf 13624270987)) (node (lf 129205167022219) (lf 92363272028184) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893198023) (lf 1008901980485681198) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 108861583835156) (lf 8121147479) (lf 8121147479))) (node (node (lf 720655664502898824) (lf 927836092177694764) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094107701) (lf 8053981208) (lf 4094107701) (lf 4094107701)) (node (lf 9003002017000365523092) (lf 100063611715638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105583) (lf 6936777505910978658346) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 10939367488) (lf 12550643867) (lf 12550643867)) (node (lf 32439015923739) (lf 8265105201110486532124) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 1008922871206674508) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 101167015591986) (lf 3211559) (lf 3211559)))) (node (node (node (lf 882786900221427845) (lf 3228003) (lf 134153707094086) (lf 882786900221427845)) (node (lf 10847144907794660253702) (lf 6346436645261274316816) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57729259987013) (lf 927836086473326636) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722662989) (lf 115458116829196) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 81000834017446539126980612) (lf 116561319460888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723149) (lf 954858784151683096) (lf 59927477723149) (lf 59927477723149)) (node (lf 123159128375440) (lf 954865381221548084) (lf 123159128375440) (lf 123159128375440)) (node (lf 13872496543863466164280) (lf 7748461254658811691028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46731190509587) (lf 954870335063883822) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512781245968695318) (lf 8264916049926136627228) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398212635) (lf 7822320309438543102010) (lf 51133398212635) (lf 51133398212635)) (node (lf 3219847) (lf 134152364916786) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 13087211584) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126002723126591642) (lf 92363272126504) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315726437) (lf 1008922872817385556) (lf 7315726437) (lf 7315726437)) (node (lf 3522863) (lf 127555295051826) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3277173) (lf 129757942218856) (lf 1122313)) (node (lf 3825541159) (lf 954842291477315600) (lf 3825541159) (lf 3825541159)) (node (lf 58829979639883) (lf 94566053675052) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 7453331359479384997900) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973579) (lf 107212853215260) (lf 1140973579) (lf 1140973579)) (node (lf 1360147563759878158) (lf 100060658843672) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 133605361344659) (lf 981894675969933364) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846119099) (lf 8117477200926966628372) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910035) (lf 117660831105076) (lf 1677910035) (lf 1677910035)) (node (lf 1107986125593821334) (lf 85769960456220) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817037) (lf 123151745384512) (lf 53332555817037) (lf 53332555817037)) (node (lf 3408145) (lf 129754989428796) (lf 3408145) (lf 3408145))) (node (node (lf 121506572181645) (lf 123158389325900) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107357) (lf 954855485617045544) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 93467615510536) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 8707773031077955321912) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 127555966140476) (lf 1597573)) (node (lf 1269903) (lf 117658683834454) (lf 1269903) (lf 1269903)) (node (lf 97926681115941660810297348) (lf 8264925065921484406828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 115457848393736) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900812294115631236) (lf 89619861766160) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 32438747504683) (lf 837755296490422296) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625468997) (lf 837765192497971246) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 134149814779916) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 92369916395560) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089973376620322978) (lf 119852807847960) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785941) (lf 117655261069364) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058959399813308) (lf 111061815083046) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 10330428900450345598996) (lf 900827140340645946) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279021593) (lf 954848888547278876) (lf 66524279021593) (lf 66524279021593)) (node (lf 1008927827197329564) (lf 109959216463944) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3359007) (lf 120960372670546) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 127556503011396) (lf 1409392645)) (node (lf 15100813457) (lf 954842291477086224) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 819749697698054188) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040960235) (lf 93467883945996) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 89619862323216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 92367030124568) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893165199) (lf 8043735274921919152174) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 120956211920916) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 981879287706239020) (lf 5570453523) (lf 5570453523)) (node (lf 4094074901) (lf 7379454319987958022172) (lf 4094074901) (lf 4094074901)) (node (lf 1540295949585793046) (lf 1008906378532192310) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 140754267586798) (lf 8707709972986590625834) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 12550627467) (lf 113262784528448) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 1008892086491807772) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 117655261069388) (lf 1876131) (lf 1876131)) (node (lf 3424553) (lf 103366038880306) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 129755928952906) (lf 4764803079)) (node (lf 127005338443943) (lf 774698304234946576) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 1008900880973955116) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 129751768203276) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049483) (lf 123158389325848) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125901) (lf 4295393304) (lf 130303739125901) (lf 130303739125901)) (node (lf 63228026200147) (lf 109955995140148) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255332443) (lf 103364025614356) (lf 8255332443) (lf 8255332443))) (node (node (lf 46732801187861) (lf 107214061568046) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 783712101364776988) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 102262635069498) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 111063023042616) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 981894683016511560) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026781) (lf 92367030222888) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 1008926171352268890) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 7231970454783723536440) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 79172890689552) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233316286277107722) (lf 954857686519414828) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323242088) (lf 9002857861673805905932) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239499) (lf 927831143905607708) (lf 3154239499) (lf 3154239499)) (node (lf 131403384971431) (lf 954865381221548056) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 113254932774964) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846266589) (lf 9002956945263654748180) (lf 16846266589) (lf 16846266589))) (node (node (lf 3691175955) (lf 123158389325876) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136309) (lf 837755297698627612) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 113257751363648) (lf 51133398229021) (lf 51133398229021)) (node (lf 3522833) (lf 1605700) (lf 3522833) (lf 3522833))) (node (node (lf 8117288054694580748428) (lf 954876381639639118) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1441222253865304120) (lf 7822347321140702724136) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 16040927463) (lf 107761266884616) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 129754720993336) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 9003002003250161090620) (lf 1597575)) (node (lf 2214830105) (lf 119859854573658) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276696404162) (lf 900814488306352172) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474212521) (lf 134149546344456) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885804043) (lf 107212047908880) (lf 2885804043) (lf 2885804043)) (node (lf 10994736881380184383498) (lf 927827290380009496) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12249124504285601153092) (lf 95662612414510) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007157) (lf 91269397528596) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971768328) (lf 107213926858796) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3825639475) (lf 954876376337989656) (lf 3825639475) (lf 3825639475)) (node (lf 134705007206597) (lf 123152819290164) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056887) (lf 103365502009386) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 963872585778118714) (lf 1269787) (lf 1269787)) (node (lf 1515702) (lf 85769423781916) (lf 1515702) (lf 1515702)) (node (lf 1585337444088905760) (lf 1008916275210747976) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3522847) (lf 1933420) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 9003002007648207601732) (lf 4630683653)) (node (lf 1466531) (lf 6346382602065745772560) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 837764093791649836) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 93467883945996) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143932939) (lf 95668450738200) (lf 42333143932939) (lf 42333143932939)) (node (lf 3020251149) (lf 94563100622872) (lf 3020251149) (lf 3020251149)) (node (lf 1071970524325265550) (lf 837769590141796404) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781943) (lf 6936777493816350752788) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 95668450787374) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 756690507358601244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135254360342726) (lf 900822184887844922) (lf 135254360342726) (lf 135254360342726)) (node (lf 8658034753) (lf 129753781469226) (lf 8658034753) (lf 8658034753))) (node (node (lf 1286173) (lf 117660831105088) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 774711499179786280) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 123152819290188) (lf 1892515) (lf 1892515)) (node (lf 3309867) (lf 7453367409167124955186) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 120960372670546) (lf 11208302727)) (node (lf 127005875364007) (lf 7822194185559232315408) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512009) (lf 7822320301741961707564) (lf 13490512009) (lf 13490512009)) (node (lf 7584211047) (lf 9002812825677532119052) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293049477) (lf 13087211544) (lf 95118293049477) (lf 95118293049477)) (node (lf 129753983303820) (lf 116553870114840) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438020455122562727954) (lf 117653516058676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056435) (lf 7748515297854340235284) (lf 2056435) (lf 2056435))) (node (node (lf 117108525670533) (lf 13086752820) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 85766202359836) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 954873077803057216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 127555697705016) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730843) (lf 116559171977292) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977645) (lf 837761893963087912) (lf 35738221977645) (lf 35738221977645)) (node (lf 827461) (lf 7231754255613330292744) (lf 827461) (lf 827461)) (node (lf 3359035) (lf 9002857885863061717048) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10920940896786378440712) (lf 79172890787856) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129207314768011) (lf 8265123224305089069100) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657395039200706664) (lf 8560172032700990390284) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 5301985295) (lf 5301985295)) (node (lf 130853629149326) (lf 116553870213144) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327672045651) (lf 123151745384500) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248985309) (lf 134150351650836) (lf 17248985309) (lf 17248985309))) (node (node (lf 14429642899) (lf 100066497396790) (lf 14429642899) (lf 14429642899)) (node (lf 31339772715033) (lf 837755300114546716) (lf 31339772715033) (lf 31339772715033)) (node (lf 51132995575837) (lf 116555749425216) (lf 51132995575837) (lf 51132995575837)) (node (lf 3375385) (lf 134153572876356) (lf 3375385) (lf 3375385))) (node (node (lf 8117414157133615890572) (lf 113260637323342) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 8265096200508301541416) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 129751499767816) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 7748515319844572790844) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 111063828348996) (lf 1335443)) (node (lf 2214797329) (lf 123156242038880) (lf 2214797329) (lf 2214797329)) (node (lf 1026937276495052932) (lf 963864884029063212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1049465172316979368) (lf 7231790286609372577804) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403029131) (lf 954870333050617872) (lf 10403029131) (lf 10403029131)) (node (lf 102815948431499) (lf 85769960259608) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 900815588086579246) (lf 1695823) (lf 1695823)) (node (lf 16443662549) (lf 97866467393556) (lf 16443662549) (lf 16443662549))) (node (node (lf 88520417976457) (lf 94562496806956) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538661834773) (lf 116556286296088) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364932) (lf 100060658925622) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974959) (lf 120957688315946) (lf 974959) (lf 974959))) (node (node (lf 3959644179) (lf 102265521045562) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 8043735265026314502172) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 113257214492748) (lf 15101304993) (lf 15101304993)) (node (lf 3260709) (lf 129757942218856) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 115462009143366) (lf 13221568645)) (node (lf 1315106069726691332) (lf 702640711807500304) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 8486430125394151096454) (lf 8264979109117012951084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 103363488743436) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143965709) (lf 109964249595928) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964941) (lf 94566053412888) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101141137) (lf 100063611633716) (lf 15101141137) (lf 15101141137)) (node (lf 66528306077753) (lf 8560090972305744085012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 95668450885678) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508519) (lf 7379472334386467536924) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108003719927611542) (lf 981886979388473402) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105569) (lf 108863597101106) (lf 2105569) (lf 2105569))) (node (node (lf 51131384569869) (lf 123158389325888) (lf 51131384569869) (lf 51131384569869)) (node (lf 846779546229620890) (lf 8264916056523206393896) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990851) (lf 1008919574282502222) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 111062620389426) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 9003002015344788996178) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 7822203192758487072784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012041) (lf 963864884029259820) (lf 15638012041) (lf 15638012041)) (node (lf 16040943823) (lf 8117396131735627300876) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907479523466) (lf 89620667072540) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1433647) (lf 7516618776) (lf 1433647) (lf 1433647)) (node (lf 133605361361107) (lf 8053588020) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315739) (lf 9002893894868871446548) (lf 16846315739) (lf 16846315739))) (node (node (lf 116558232961156) (lf 13086851124) (lf 116558232961156) (lf 116558232961156)) (node (lf 828762948696850582) (lf 963856087936040988) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1126020867820175514) (lf 113254932774976) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3244301) (lf 108864268189756) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 117660831105100) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658617006051033448476) (lf 92367030321192) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16443613413) (lf 6567707497755597504520) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 8707746009480191049784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160329) (lf 954842291477512208) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053962173196812426) (lf 1008900882584829996) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332435) (lf 111060070252556) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892722831) (lf 107212853608476) (lf 13892722831) (lf 13892722831)) (node (lf 32439284441139) (lf 7516717080) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 1008919572671742004) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248788669) (lf 97867675353126) (lf 17248788669) (lf 17248788669))) (node (node (lf 963870385950048390) (lf 107214598144054) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953542169) (lf 954848888547180572) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890977949) (lf 123153356161088) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490073) (lf 134153707094086) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 981901277938794580) (lf 221207) (lf 221207)) (node (lf 680003) (lf 981877085797302312) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 103363220307976) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 9002893916859104002108) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p37059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14928c1c1a5019e07b28c0c6b5086614f2805ced3201613f47ff4f919eee3ad427e8f9089db05042764d278e7a165c88e83f297ab101431f85c28f731f7c3dc437786ee0e241b98bd486ef2f7c1bb8d2695d72bac5578371160145fe09b84eea2fb003c00b8086a2f7004c04351798bfa17e43974d51974a35441e78d78a2ef101c09b84eca2eb1b741e14d4f9ad62e641e78d4ea18f101c276475b90661d6a3e0c2330bea09723a7d0c70f8119f607582e88bd717ac33e83450b4a09243a7884aa2e71b741e25171834e07ca8b7c63f015a0aba8b6c58b099145ae7178e3f057a393a8b4c5cb0c25459e315862d2045459617a90438cca19842e1503581260a5a740c461095a110a73cca79170e02f462a4e759cea40bc225901a8f630afc3d84e75889a11248214cbf997e39e473a84851d2139e665f8e81090639e2741c44d0b96103a740c489197f3a0c740848f1ce12b2e84f8acb206a32e41c68cbea06b0dcc1bd8cde9597427c5708acb06ea2b3a423c48b090e40d23fbc09b052d1ec624985cf0c560fe40498033052e1ec420847b390661fda3bac8330ee91d4e2ff87528f53053c0e2476b8bb217d489f46ab8e561ca412b836704220bea0b7c2270e72196c075839f106a20ec43f885f0f1e1f0443e876b10ba458c1748113022a19cc33a828d0bd2013404980270c56171c14b87b70f6620cc435874b108e1ea400285a5049205bc35582050e42065c36683c4a2c7196c07582e6a2c31ce42cc515f81aa033c389805b004545768628798a2b7026c14a515985360a7423f47c990ee1f228abc5d50ba240e28aac14109e11fc63ab87f0a2a700b42065151880601740848442a29f008c856830906c54536051847aa29742bc01181a3042545263f0914790fe1f028a2c5990386450e41b878590f61e128a0d0c7101944fe36c86d70b8544f62b48c6081c718dc33440df81be0024071425f8466097a89dc0a308f91d4e1198752a27318ec23e847900361b7c2e151378bb6186a89ac201022544ce36d85850e1d44c60ce854ca25f196c33a512d814611fa895c6df09be1572894c58507d21c42893c5d9224b18cc32851238452448688d911f8b3244763f4883d907e20f288dc22907e9446602090cd0045445e36a81a1075516262c485a0a22b1b9c3975113808a106a888c69302820c420fbc6830d4507d60fa820703ed43ee2d290fb0c95443e1c483771a3d44362f680510855442e1349109847e441e03a88798f361d5e43c8756a20b01040ac51038242036a880c135008207940ac50ff90a61e7287ec275047d43ee4288877108543e601882c5048543d6206864b0fe6214e43588528f6343d43d847498e92219c34e50f78d7205f41b150f590ee1fba879c01100120222878c01d0012106a877c5bf0b56107a876c6910dce0c4a875c4ff025a054a874c5d5066a090a873c6b902fa14ea872c21d040a165c3c7887f1069438e0a987738f3e215c3b94791840a20ac43d87909007200c43b875ca1c3010c20d50df82da1a9c0c990dd8d92436e3bf883f10e54366105820905f21cb41b2486d82d61aa41a486c90f9e21fc43641638db615720aec16300160572047c0a101b1023604780070119434620290d0a1af17d413d835100be098286ad0cd02b1434e31484890c95434631f80ad08f9433e37283c0a19b04cc0988212a133079c0f28710a0ef199c25b4713839a07640678213026241da388c7110e461c4a83bc23301b6008c0e681d920ed1eb611b90988e9f1d3c3d650cb8f5620064198800a1931c8433a887d218f21fc42c47fb90ee200a3a1c7430ff542de20090b6a18b21dc3d848058ffa201285fc62b217d430e2448f70a1831c9c395870a90371d2440d484d8bce10a23a3c747109942e62ee90b88ffb1d1c3fe4819900e21ac40c50bf90a2192a3a6c74d0f6d42f632590bb900621dc42847a790f21e9a85cc40108b2106a85bc5e30a3a107a404c401089e106a3a6c74d10111e9643b87a48fab1e9443b87d4a16b045c859c83b2163217c3b550af82ee05ec01150ad82f205d401150ab8db642a60d4855ca14f03ac08a475380c609823a8c65b0e7203ac1138599106a20ec3a9875110521dac42e854d0226123433950a5826a0c42851c07900fe008a850c29b05ed427e84f90a1070e0dbc57150a1a13e349c1b68b00a13f0e041b5837f15d534fe71782c51e450bb611982ed055131361628e50987b31341eb83cb187a30fc2b28c3a989b427c69f83d1189a15946274d3f9a82159469f509f989242761e88d3ca1373f6c27a8fe8a13304d43448310a12f082410681f2a12b42547ee84871fc9425624584911fb1424e0d281a908fd42468488fe709263f62848c48d090e3f7a847c4931fe941fe0d381a520fd4236105820f03e5422e8458e6d09224052845c493091e39aa703c447089a381a843c34b072d41ee11985b3060e098a7d4cfa9210e41ea844ce53064639ba843c32b062e3ed2842c723053e0f127d4c3271f5141f6193907ca1070c8c79d50818a86278a83dcfa920f541fe09a80230b7e0c4a7d4c331063a3ea283ec3311eb541ee7d283231fad235e1bf838111ad41e602d907780be084a83ac043083d41ce02081609ba700ac01a80311ba541c616382bd1c5d41be8378e8d0922418a837c493091e3a22836c22907e1) (ReplayFast.packedGroup 6 0x1cec90d524585e60be433082aea487128c23184651a2a15f490a5241838e1e1441b8594a47f1e8c3fc523da166166a91dd1470ec948e62be85a0a46f1b54232854ca42f0a74320515fa45a47cc68c873f045e457c90b523381fa48ca90bd1f31a3248b425e8d0119f62d9c39f822f19be0f946668ae1242e1682919c369159648cc125807f050148d61f891cf032548ce1b48acb04960bcc17c829b0e5a48c68568364a42f066c2c3857d1a1634540a584650daa464c90b854ca3e747cc5b3522f81ee1292916cd1b19be0f24537922d16ce46ce8fa87e90eda1cec10d91b319f602fc91180ed1a0212e4676806f15c148b65b38d1923e747cc67d522b8dce1582914c0d3019a008a8eec65923b9489e0759222a44b010406d522387e647b408952218cb6486a90fc0fd243b0a6417b521ba3ea48668ea8672a42f20a43c152158366157a909c1a10daa0eb2908c1c70f12044a907c05704bd34468c58d10a26b44d40e3520d8bea097a905c5e1082d48260d4855ea40f196425152058bfe1102901d16f1a02323408482f6a403088457051ff89b2058a8fec7030a5147ee87f864aa28708748a151f983661b9c2af46778e5a14f2338c6770e3219c28fbc21d0b3147d610d91eea3e70f2410e85751a4e337a8f8c22315c147be39d83f2a3db1db43f451eb84521cf41f991e98fd220f42cd51e789b242aa8f2c0fd05ed478e2c591cca3c31cf41f95143a36a450c0e351df907a1f128eec0ed0945476e42b8674a3b3071c8a18598a3af1b6c2af51d58fd6218a8e9c22f0b4147468e2859aa39f1dfc3f451cd845a16828e5c4bd1a36340430691c98cb219d28e3c599238b20f443051c3a14e04528e0c80d0ec946fe33382f6a36746cc08b51978cba0ba27c8d1971f2146f62ee84169037045485386748f1342c43c447f590361fd28ddd1b5237342cc08a515f8ac616828adc16d031d45660d48d14a2a71d2c41a514580a601541095139800a1e52885c5d90c3542d685a91b4a1eb081442450e9822619cc853c76f10c541fe2ec905e9d0710b429e488381da0452440c0c119f521fe0a08693062521f6003801302c121ee020915e90ef0fe487a47518ace1d42438c21d228921b6015910a90d70dec4364867846e41fa423c48d108d0de60168e8286ef0de41bb476b84661daa42fc3f922a52176316915a909b10148ac483f87f62132419c03521d1204e20291388fdb0894853442b87f610aa236c3fd08d910361fc840c88230fe4208442987f610a23c7c7ed0f1d1fae3f687ea8fa71fb43e947c78fda1f1a3c0c7ed0f011dbe3f6876e840b20fc102478b907e1e2a3efc83f10251db641f876c8eff20fc3bf47a38fbe1e8a3b1c7df0ec500164198004906320cc418476190661d8242bc85f10b9204642f88108f7f217c3df481d90e220723e6c8710f99208e4388822905721ec415480b90f6202a3ecc87b0fb11f2e43d87ca8f7b21ec3de484590fe21123a5c87f0e9520a643f8828903f21fc40f480d90fe20323ebc87f0fad1f3e43f87ce9097215c43347dd90ae1f72403c86b100d1d7e435875e908721dc421474190ee1d0240bc877102d1c86441872090932204390484590fa1c822d2c8450b49210e42185a48f2f212c2d2479590921692102c79504091e4e3c982048f1f1e5c102474b8f1e0812002c74b00091d163a280048e831d0400251b7808a146420f446f87fa11ba235c3fd08d5135e1ff84d6a34b10048d2519b8452466a5e8c40117a141d6200907497ab08d45ea517f880e45fa8dac22722c1446e39e911a8fef18b43fb514d880a45328aac69322a944b6202912ca1f3174487c4589845a1622876c23721d944ee202913aa21b0fec88650ef808643ba889c4012225438620090e0a157161485542a9846a0aa2156c23505590aae11a82aa883b100420e441b8802106a20cc4010831107e200841e882f100420b4481880a120223dc40508f511e62028478a14b08dc85244e9880e13a2130c23304c10976119825c84c708cc13142af846a0aba176c0a505d90c3611b830c862308dc18844f1880e13c2275c40709d5096e119825a8883100c2204315846e0c52187c237061d0c4e11b8312856308d415844438806110a21fc403087d10ee201843a887b100c21e447d880a11f223fc40508fd13be20384eea1271014849519f8806467a8b7c23522dd444611b9110a173010c85c50d78466435a85bc045216d46ce05f8cfaa2f700f48bd8158a363063c8d7c8390ef721c43bd51ad826e05823d7c8710f5d46ae1478ccc8fa321c43e851a9834e07b28d3c7b310d146962f0841ea34706c40b151a180ae018c230519f80c617fc221519d820a0404011440f87f2103a8cdc73d0b2d46662c385a083733abc7b181b91c9542160d79084a32f465c27f84fb1db1465e7758507204d13b620384eca32b0f6c2b9918ca327086c1e7919183360712814c4ff2051463e0d880f904251e3610e8841038a1fb43c6518d8452349a8c5c1a10daa13342a551898dba0f025e8c03f0839187e2fa861e95c740bc779850320c12a9641c886f90e221ba1bcc37915c62a9c1ba8aa495c70e341bd8bd086f30e3c1bc838b15c5461e06a81f4a0bf17d430d4e85890a124c74250379df640dc27e905e95d71c94394870889db1a4c276437786ee2baa8c2c4070802)) (q (ReplayFast.packedGroup 6 0x32c06892770e192f3e05d8ae1045e2f3c9268b66979f46ac6468d1b19be1cec05d8ae119f612f468084bf19da457c8918bcf0c1a472c43187eb23de0f3c666921f053219948b98621036606bc68a847b08ca3e1a891d1ab191a346c66f873b01762b8425e8d010cb233ec8af91f1245a19cc90d8861079e1e2c6669123053215bc8b981b31a2948b666f873b19f625d44b986430e7e48b489187850fc648cc1fa522da2be158c2b79258a3e3337c39d915f12ea25cc91983f50fce215c339864305b946ae68d8cdf0e7602ec57084bd1a0212fc676915f235647c4916924f16cd46ae07b8d1b0e76196467d8c270c9219cc43088590fbe451c8d5526d8346069485151f181ee19643f487e723e21f7c42b8121094a19d42258df2a45b02ec57084bd1a0203dc68d8cdf0e76196467d91f507ea0f3c666922d102a20343e38859250d47c607b86590fc21f9c8a3885724da09628acc29922e5448e07e915f12ea25cc0589265199a487c14c872b05e60f1412681ab24513466068914a95c334648f880bb1a36346467d928916ce08ac66f873922be25d44b98ae1184e192489186730ce2194c32c865b1a02323407f84bb05ee0be4676860d23d62f3c1e6824d199a069c36e82a504260f0c09c8023214603440935123817608ac8af897512e62184431883d0fd616648f0856722b20f3468a80cb01a2046c66681a921561b6c10983c3215a4442570c0bb1a36346467d928916ce08ac66f873912ea25cc06a915922462b846469233250a2f3a8c1c1a3034a008a570c7390b3220ec42b88390ef602ec06a822b22be25d44b9865b2516039410180f7024e340433a8067097633b43068bcf15c206340a281ed2306068c8515159a2be4562945c65b0e7202ec2cc9123106a20ec8a38857250f19cc33a8643250d4a2666f87390aea1664693883510760f3c1ed914710ae333461387390176457c9448c8d243e0a6432986730c860b52944ccdf0e72448c1b480bb22be25d44b9865b0ce619d43218603250e039407b8d01097633b43068bcf25160b64944828d024a0b941228288a5170da4090828aa513049c16c807f053e2b2c85190ad0356084a943c60306d2457c17382e9051a091413682d9179e048414451598ac6159c8ac528587122b82941c16b03254a0609c835706211e4e8588792a4ff20ac40740718c1a01c440d527b834e45ca93bd0ad0f5949d60d1815503e146be2cd91af0329487632d80eb106a20ec8a390b110ae458c90e8112a4df1c94394870e90ab192c3b1c76310a946ae32e8259245a46aa92bc73f0dba1c3a8d9ce4b1c82120c7224d118e7e168205dd2750175342e1478f1694df121c7ba48818d621cba389c4650dc31974251468d8dc20f0c24ec68d0e5d096632e82e68177346453792772366457c68d926f0e7202ec12c8c2719f6131426486670212111417b82f91c92028406e8025093a158c2b38d15215606a436d855f22de2b841e191110b36092c41d8bcf216201b408b449d8c921ce48da90b5106e20ec4058857093a19cc33882750bae195c120927d22d1096605d8a6f24ee49bc68c8d1b2366457c4ba897319be33ec26284c90cce042417c925705ee333414d8d111c92035c16787130e2222042b885671a163454350869f215606a436d855f17aa138412c802291031ce493b90b522463abc0c38ae0817729bc05d8881184d487615f8672817702c4537927724de346c68c91b322be33ec26284c90cce042422282f7243a333466f8d1103ea02ec24885710ace342c68a90ab0a263dba05dc0bb05661ce48da91231076215c93d86730ce2195c13985cd0476184c93ec7470f3549ee32184930e2242dc7b84d118212199c2b1858d0b0a46d46858d15109a20d425b8829085a344292bc1a724ad49e601980c8a4ef089466f5275a49e46ca937d1b3191a493c9375273a4e612442458f6ca4e73dc42438f84a4e318f415846e58dca0f12937cd1b14de03ac8af8d190e72337c937811324ba489c3b28643228e458c14682bd05aa309a937ccdf0e72196c058926f184e49c4339885910c6451c3f5916305764782938c2c7057e47848a49162a4df1ce48af926f0b3545668ac81f2a4df196c41a883b228e215c8b1926d8ce60a3432182d8a4d71b6c2be870ea4bb03ac32d90e8a367497467d8b6714de46cc68d5269853248741079172a4cb066c1e781c6a36746cc05f9265191a457c66f821907b60f3c6138ccd053245cc107921d0ca6199c68080ed245a499e8e08112a36746cc66f5265a2be337c39d821901d6196c913925f21d20f6c3b28643184e451c8b19263851a0b52930d0b11076165292fc0eb0225497667d8b671a3215d453780bf0432346c26291b5107642c466f8d2702260f6c1e780e501d6309c6668c8d0cce487292dc83b10ae42c441a914701d6196c897867d04de045292cc70f0db6345292bc299243a495639583c4a4a718d415552518bc61072901c2290e7a166a8afd15f2406493e116924d8e7e162c2d0524b80de0452901cd1b22be0f2468c873907ce0fa466f8c27045247bc69387e70ac6215c67d86490ace19cc68a86530cb2196c36d81a92406157a924d1d10ce5490e2cd91af032548b636e9242a2bf457c68d51f3808610628afd22d23e6346467d915f184e19245b383c9097a340432c8cdf248f) (q (ReplayFast.packedGroup 6 0x18fc23f50f98baa0cd427f90f89c2f00fc70b53d587d20b729e9c095091a031a9e8d1fb047d4f3e1d7831288db0254314846ca1f319e43a490f8a79b179c225804f085140d631582bf20694f2e1a58260a79317a495453c78cf21d2412046138bce112c30947a78f4e1d12236c48d08d94f161a583108e931d243cf52e38d724b8a9e1c5a90b4e129c21f93c1802211f29dfc039048542f604a8629091a42f423652b587ce4ad29dec29f035e0efa9ddc01901c11fd63fa8410a7731e9c3cd53b78e6e0fc49d686c48f93006406e43038baa19ec12083030f921e629dac74b0fc1323610d8c8c825f04bc34084d6a7671214314864aa7631cdc9d7c6c507ea4eb63f58874a7571cdc1fa53a988aa18629d3c01101b94d6601d9358a74b002c00c80daa747176430c53a18cf21a729cfc2c5047d434e2a1846e8c23179c30840c981921d8c8694805900a11b23dbc7b70ec24d0a9cec687218d4e6e28e815ea733090491f840ca72f07940704d1d9a3a0dec6ae5395805a103c3f88074a7270b74169863505614e461bd838d18514d861559361055120964088824a71f05b496f938da1b6063a3a7d3290e9e19f29c5c63322754e260278076a70f1afc05d530d806a061c138930ca70b1a1c09b8515218d4e0e003801302bd4e065b38240a6ff1914421537d861e0c342d9937b8026098a9bcc2b105a94dde05082b0a6eb07ac16a53738126031a676c5b104c519ae016844b0f421ecc42f8493090a179c225804f0f321e843cd87430eb61d1c41f807700ea184410f80ed0cd633b29b8c63f015a0ac29b7cb1526d74dac698536d8b6211f29b5c37306f635aa3a8c1a10daa1d4243cc879047d4da607b8204a6cf1e643a1883ea6cb00143d053638bfe018c131530f830e4c3a9b0c5b10022098a9afc63322594d762ee935b88b2444a9acc08926af004406d5355984e07129a9c5dd236d4d4625390d0a69f153c896534d80b211029a5c09b0c5a11ba9a4c5e30a2e41d29a3c03f083530c6629837318614d16344830ea687024c06453418a36079c0ae533f8032057a3afc75f0f394cf6343933b8bb61a8a99cc1e720e54cae2f0932aa66f028415453358c1202ea215c44b0bce013c21553338bc62f42998c5f308814cbe09b815ea65b00fc22e841aa65700fc20f53298cb619ca993c7cf0fc14c9639d9223844a488a991c7eb0e414c8691f823ea63f16cc21f8690a63b08d411982f48d23139429f449d8d221272850c023233a428298dc0bf0432071a98cc5e321c14c5e34f86a120854c5617b82f9053a093c2e146e181ee1b82989c4931db14c46353816d0a5d4c3e01582710baa0cac986c077261721e4120530983661b9c2ae530781f203ec0115305a3da0fd2981c3e522e54c0635b8366a5ff089c5e752fd844e166a97dc16d0d4e14b297ccdeb04ea3d5a97bc839107621bc42b86c90e3e19b297ac59b25da1f4c42052f3a15e14f288cc0a1046a4462978c6a906f61b0a977c21d033a15a48ec52dd86f64b72976c37b02d61aa41a452eb858a3932974c2c51c794b9e0628e4ea393182c8e452e59f2e0b1472452e382fa14fa970c22303254b7e35386c4a5bb05ac96c5053997e211c810849320a504ee09f813b042529be8278a6f1d194b6e22d915ea5b31cd4921c22324854b5e003801101c14b5608680dea5a7069c10952d1834e0f12941c06f25054b3e12582fa8d37469c34d52cd9c7e0adc78b52cb851e484a229c45308a20a2a964c1db21994b1e94a8fa8a5870eb496183f2a3c30a3c1e686d503424784962c3ad25871f643f152c181421efe31a82ac8f77196c1e6828f05921eec3df91470fce0b9c0fe91eea4f70f9c93d52bf8452478295ec28f079a0b243dd87bf228e1f9c173871907e54aee0d39174a573147435152b78d121a8a95ac58b045a45c2959c22522c61cec958d1470fc20fd2933c19d0ada1ea2311c6d524cd188631085a70c4544d610c876d0f1644d2859d0b3022545660d39158909b199c8df810905f22134126824f255f110425b47938f26044a956c227247b48f408a52ab89b214ea8a9c16d22a6166a94ed29d035a0c32954c04d04914a9e261928d8cce4a32952c2f3254708441b352a180de064a94ed111253a0c3a94fc3231bf14a76348855ca53700f4044529982ea0d7a94bc81110754a5609a830ca52705f429e5291a33a0be2947c407080a156a946c10905f1499e147916324ce0eb2945c20302294a260098158a50f1e3c40a5285835a084a93bc7250e4e49323edc78b0fb5499e3ec87c2a4b3196c122867c811f0104047523384960bd4179872d2465493612582f9246708441b2522d833e0eaa90fc299237f04248df521b852e013400287b6a42b019c900c2450c060a228f8c0432349472e01e9145004546ae8098ecf0a0e3fe28afc03f0831448e3bd87e507e93e1e2fd84409a3704d40af4d158b5216e43514d01855a0aa431f921492eb0a7c4ba4cfb904620e2676d2670945337e0a581c2999b20ac41b4c8d87e6071c613c78b0fd12f3e076811296cf48fc2074ae1903e20d42cd425584aa25d6182802292e720f42cc40bb99be480468d8cdf0e7602ec57084bd1a02196467d822f22be25d44b991ab191a03f45e78c270c9219cc431873f0fd647bc1ed83cd16ce33342c581a722e21b7410983c303e2) (ReplayFast.packedGroup 6 0x37ee09d84ee9bc74c84a414ddf80624dcc3afc75f047d07ee70a9031089241120c5c1490315072e6ef8de3064237ea0e4c1c903f2072a0cac6cb10e61dfc0c8c19503f606420ffc1ff038953f605f8bbaa9f705042905151a33e454417954f9887e041417954f78356428aa7acacb1ea553ce39b923480bf017c1305235844248d2a78c0a301b953be0d983c6a9bb018c12f528380be537286ec6a921ba4a0aa68c10129a14c9e39b8221264d53b61f893ad0d91530639587272981384e34c814d1ded381e7098e071c0553ae1d88312a9d3088c354816b0e6a166c41c877b0fa221bc1a3818f064a1b12a73c75500e9539611784c0a9c712ec33454e18e6a088c2cd54df87f20572a5dc0412975443600394d690031eac400910ca9bb0d4413054db891a128aa6cc4ad00c610faa6bc09f03a60382a6ac04f27294c9e976932707e12ace1ba8ab2a96b1cd4a5a54d383d20572a68c0a105e5533e0a491b1a362166aa66c4230a5d532e0c781ff0381530e11494c2a9931b3c23754c78b1a037aa62c211024d466e8cd911d20d9530e39e91e920d953062c38708a97f199c26254bd8d7e41aaa5dc1e502b2006406c54b995c2307aa5bc13b09e152d6a05859aa96730541c38ab4a9630e3455b4b45829a2d12a57c4a921a1217e35486c88fe300b403a87f110bd52b6552859aa957024406354a981fa0bcaa52c83b10ae19b2593d4a529520e041bf8b26a95302eca53c38d15bd52966c08cdd070e2bfaa51c2ef0cd1528662980bb06fe2afaa4fce67090a3992a4ecb4907b23142a4dc4871cd9415605080dca073081c10781269d2b40e482a84871d29526609c8310a92f0484a4ac03b01b9524e11581eca92312a489d548f82da490aa46c059087d522e115812690f708cc43d477589fe1dd2850d31d21414c568219314a35f088c8d751538446454a12ac23704a9522631b847ea29f16fc8a748778b9e21da21ac6b10869438e11290e2a8871594a21430386460c0a335c5cf0cd51d3e32d874ea61b0ca498652eba5d63e7a941c21f2505488639d9220a44f0894913546b8bde51aa859c227216550062eb9400a73f00c49cf5405806650129d9c5cf27651c4e07b8712a46f068491b5487844a497a693c2271a4d520e2eb9482a8cb05e4a32548587b647d287ec02b21f94f2613793c88d231ac4348515987ca45621fcc73f23310de61fc8378a0db1cf483652c1859e4b02a41c039081952063158294a8ff153c23f547da48a0aa221ac5c10b7e42bc01184350a7951ee8668160a5271ae494954798bde17c4397532d8bba4cb2a3bc5dd21c10d1e3548346a8eb0a6493954738032002c09181e101b551c6030843ca8df083410481eea63f004c0bb931ea8db18dc240546b8c5e17642e154698bee10faa33c05d042551961288364a2930cbc18e8ebca1c70fb48a4867c9f7b08ac07d82129dc704ac8714ebb9d760c8c1908ee29d773aec19a8fbca8c71274189546181fe084aa2fc221031d232e11984030bfe44fa464c8c91196170aa2ec21b044a0884513545ba8b6123c2429002a8b73fec2448ff4a8b32a7c0a68ba4a8af15cc7785455a8aa515c66a814915ed515e0a7814b159d51565488b57029a2dfaa29c3cb079e2d8aa28c63f015a161423f544f8cbe170a859c0eb216646d2a26c0ed0cb21292a25c0ab0aaa11faa00c0392801512605082aea88f1c9c3958708a88b159c8da53ef8cb24fbaa21d18b199a1652932c21b24c951061ba8373164950fe39a92de95c31cd41118ae125f550f62a1848b172550ee16780dca8731a1c278515d8d124f12871c03521c609022d1c5430b46434a42ed15d10b950de09a8160a86b178c83a5433865a4e1aa18c28b04c150be6108c230ad22ce2001c00309ad4e0601c9380a85b0284156486989ea120c434542b86960c3aa14c5e121c142d611390b4a84f0dfca12c18f239e0fc2a11c01902c1508600c815890db0134436541f83d2507609a8158a8371fec23650fd8b9a43f2a0cc5cd047d505e31a82aea24308a439e9120a82b2e642b48db8a50f4a1c2515413808a46928e2d1c50ce504be2a1812ea8231a24a07c135062550361a587aca77f175c9df53cf8d124f3a214c0510bda10a23bac6790ee9502e55286c8a71316345ca50df871e437a235c6290912150c235530ba6164e22a04ccf716b615a467a54078bc246daa02c4870821500e22d9346a803104491f93bea7ff16e427840f58d120c4a078c0f101ea1d029fec3af07d54fee01c932108214fe61b38396a7ef0d8c565425981ee09629fad3ed0b314fce39d8659044a4fc68ed83f4a7df1ce48da93eda38a19d29f5c73b07dd476e8ed87e6a7d304dc2785155880e45529f3c63308f14f96353816d0e6e0e341fa87e50ef6208c43781930a5e112c36452738dce06cc1e251b3a4e646ca9f1ce191d52121c75253e184660a0a902c06324094f7e1a5907b06214f760288246a79717d49e550d3812a122c8694ddf86460cd46ef45a38b46135a87cc5f3087d385e1d7916e8e931d2401f80451bc11d2687c87491c2d43ae36d855890d3150c6d2474989fe19e401283350baa1d243bad0eb0eea21a434e47498e9200fc0dd8e108e9300fc3a4883305821c1c6f653db8c6a19423a4c5d5066a13fc33c8748a7b318cc23e50f9807e385c87c8df6a7af)))) (q (q (ReplayFast.packedGroup 6 0x593e2c3870eac9b0e5c764564b8442085c51d5551844e5542b24c2290b3554e639a859b25b220ec1019538ac8f193c2e1506daa1e008a3c4c73d20d9043e3c4810ea8171cd4a055645a74a4412b21c42d252558c6b188af0ac8305042774a778afa1c22519d641146629dc1c38a2a94670dfc1c08a32ac8302ec530838d145158fe354837529d958f601d8088887310e403254cb842e0524a65487990f201dab1dd293072d58e609b851eac6f21fca088520ac6b003400d80daac6710c40325631870e333ab17ce7d08963a2a9abc00726ad4b769d2831292ff4b744bf42eb81ee0baab16cfe11fda111c7ed562b8e0e474ab14c3d31a6d543e09c950eac4f0a7c05754f7835e53dab0ec2d70c725872b12c73b07e1588e2c08afaac430d8c13c8366ac3f02a4afa561daba619a42fc8282ac3700e401a8ed8ac3308dc09e90a2ac2f16dc2de8668ac2b439c1cb56138e6e0fc2b08c5691ac9583e73490012c1b121c7fc560b8bee110ab04c34b0509581e2438edcac0b15d4af656038d120c425b2cb6519ba350c1e98b82aa771cd439b8d7ca8b354eca2c54ed8e6e53b2b00c0fb00c957fe39582cb078657d2afec0270052388a884c02b22113c36027804d1e1957ee114821d04462a42afccebb039611247dcd03306463ee2afbd00f1ff211346ff55f58c720ac2af9c5db2af557c62ee957aabdf08ac06a8126abdb1ce42cb55eba3a61302af4c5f70875531610494c4ab3f03ec0bc80649faf169cacf4fa5802a00440038251215a0192761cfd71d860c947d255e78e6e08849c7553baa76053c58f55e58f961f8a8a7d465229d4bce9c892f291af579446b80bb071a22e2af2c957138e0e1c45e55e38442086c1148a9aabc32bf410b8b80a84b05b4a1255df871a0e0456855dd8b961fc2adec6892b79576e11a82d6abb318e416b4e819d0217dc23055d78aea3582aeac5d92af5574e395872728f255ecacfc5a90cd1354e0ce819b1aa5332e10d83d92b3e309c0e04b65aba62d941e78ccaaba70f641e58b76aba31cac39395c2ab9f18dc23e55cd81fe1302ae5c09f013a084aae4c13d07620c3202ec05d087d39d635384231cea14baab7c09f2add571e31c82acab8b02a410955c3a2f2098aae0c1cd01c156fe31b913aab7b4bd429255bb870e2f1aadcc6032a8956de1eb80baab3356643bb55b582ca0d9aad9c19d040956c631c82aaa48b0044082924494234e44508538d8d4e05b49c686c8ab5f01540bf55ad82da53caad5c3690501217e1bd885ea8175544353940aa54b08d41198237254956a61ec9266ab4f010407055a58fbe1fa2ad1c37f184953662fb94d8ab4317bc30e559f84360f641f8559d84660a02acdd2730b1d56660ce874aab2f16cc2dc8668ab2b05241ec81ff842e0fc43f287e90ef61e2c0ff555582d61aa4aaa55938b0244aaac8c1c50382122c3704b3b96762ce41e78c1296770f641e58b3aab1f30941ec8aa5233556361b1836102f2097aac5c1af05592a962ba8c6490bf088caa88aa50e6a217a26dc4db0a7556260ae8ec8ab0f066c1e987a8ab0b0574767553daa7a063aac1c233046e0d82ac0c639285955fe43f90e68b2f085c2cb8839106e1dec3c281ff83fe063aabec5ef0c3555ee2f78618aaf300ac88390fcaaef18bc328544f8cc6513aa4dd00529363ff2abac00f003a038286dd0db28bd3fbe7f78fdb09263972a12c2212849533e0b5822306da533aa12c14907b25092ab9c53b0a6e05ec21f5391880e100c29b4c31a72230c2ab8c17d06ce439c97ac237080e1a4c2e150d98496436242fd2f525ba485442f556f83aa0382ab6c03b01154c4e221806106cd2d1611a823329511c5e5a28ab11572053c54446cb9dea4c4c71146c78d961c5c363556b8d4e1b22ab4c5c309b6439aab3c0bf1ce541b611483d920d94bbe06292eeaacb0dfc05d5563814a0ab2ab0d23724fe1c4aaafc14d02962d3291ac16d2469546e062951aa96752cc1c683811561557643f8524aab7015c04454c18d425302aacc0c507ba05242ba81c8aaaf16149045555a71a1b12aa9c3af0555554639a859aaa9f02fc59f554d8032004c0855261a4c2043aaa5c17d06cd55260b9852ca9a353449225547aa92551c5b255498292052c6845547829a2e8a5a2d547168a2ce2aa3c14902963072aa2c06705091e363c68598aa87092c14155418292063aa9fc80127b954f63bf887310bd54ee0a49458aa7342c40875537840e1572a9ac4cd0a5954ce2c38528aa630e5c141552f828a149aa96c20d06cd1d5e0b583468e8b1d5c3a2552b8abe15640d690c6aa2318241149510a23f0f5ca61506d8aea447c83655298e6a4bd2a93d1cf28bd4bd611192f4aa4b1ce42cd55238e72164aa90c57d0abd547e142824b072e0a2a73ac2030949381e73a8e0690d71824435551d87ba2e0aa8dc1490391546601c8410aa2f43340bf55158e5a0d9ca89c3b90425544639c94a50b35543e09e8212aa1b0dfc1b98c10a12342447308e59090a396aa85c2851c1b092c1cb4ddbaa1638342438ddaaa171214704550986720e5aa83c1b3035613ba42ec85d047d541601590fd0896013c883550382fa0d92435c73310d5540601c8240a9ff004c04454eb8e561c9ca72c3e70e1d378e01c8de2a7bb17b49ee4fc79de60c847e35373827a53aa822d4e5024d) (q (ReplayFast.packedGroup 6 0x5c3e08082ae84c317d413047db85fe1f6ab86c6850d061cbab85c27b0c3d594611287372ca20fd2b84c4bd16c55c1e36e83c6a32f03dc8cb51e98e7a47a297ec7e9107a4bf2897c71f0d91429e39d87ed214e44bab82c3f504061f943bd92a0ae07196c33e56478c9a591a9e9c6590ce54c16112930490073fa47f884fb1fb511b69e9880308d94c169828114ae0305b4353873707ea1f943bd882310de517c97d84ff0d894a8610f92a0adff1ce497e56fd8e3e19d2b7dc22b29261c1c0f74fa79f4e0c8c7f856f98a66018422040718cb603ac03856f79be63e542268f6e890318cc24056f58cb24862b79c5fb0e5d5bc6a3c8618a13b427431056ef8bea0a02af4d20505f2199caf456eda63a008c8ce805705f10bee11982faadd70894b5e54398a5250e42905441844a0fca73ac7332881216e32c87330c1219d442d8861104639d23b9d3050225054601a82410ee6054273ac7df1ce95ba634384e8a13b0a042fa861898774274b748c1d079630eab74c3d7079a331a84ecc49213a33526facdf51edd01762d9805cad8b5b147b88f9d0a0e3aba7c7cf711f1e5b9e27e8eaeadcb011420c56e38c7611e2b70c58d0e215b7eabf90f6aae71cccab952c3a6ee0b528f4c22923d107e61e6828f0e76196c0fc82e703fa080496141f98f86451c3ec87e1075a07e48f756dd84b21b843ef87c4a4331cec90c83eea6cb17642d8861a84774d9411d53f58e7208749fa56db837606fc75156738a0e2d9a790ce4d056e3c828f0c22923c1528e31c94a2ac97087cb2544db8d62136aa9dc7332a75548636d95208eaf0dec3ab522f8cba48ba98fc6b1263d4e7e2e8939eaaaf1b6caab55038d72540aa6ec5ff29b9524631b94908d2305dc34852bb87ce4aea740d6731d015b5e2569468ad5f5abcb6b96db1ad55b5e1c5838f15e5505633384052dae573a6dad4151b695b6e1c48b149cdb38c473645518aa206d23d7c12105b909de13b87af0fc938c61618e30adb318dc23c4c37988a30dc5a056d78036410a718c2c5057238c2b6ac05928d15b4e2f7866884d73e541358f04ada3176432856cf8bc24d1a8e7d1cf07d95b362fb84b329195b2e106855cad9315bc2ba8dc2a733175c01c9398ad8f35841ed8b8e9c670ad41608e32ad8b5b1475a85011d495b1628285031eed5b0e1358f029e6f34fc79b51c58e724714a9156c181fa049ab5fc3cf1a9509762fc825c8cdf19bcb4451c78e72471c33956b7ad6e5a22a52c739294a1662a51c5f929455a462e6844b009e441a5e9caab17b60dcc5e94bc1829607fa550cbb715420e345e04f379e6e0adc74651d58bee12b43344c3f987e5a42337d1d50cdd5af6b5b91eead773d5c7a5844d1bd55ae67eb9576a7cb08849f256b7a3aa5a0ab5acb7718a1468e8d193d8ad671784abb405180a244e2b58c23505a92d9e9df85d700722d9ab57caab17da0e345ed4de584e23792b56d3bf247e520ab55c5d51f455aa67d185071d655a6e2ea85d71eed1a76134969a8cf719ec34e4eab9e3a0ae47cb4df59f32141c756427384e637d2434cea91d5e3a944348eaaa777002c9dd4de79bee0ae46f3569784d25a5ab53cdf304d23c12b52cf7b1ede11246f956a39ef637cc2258f9484df37cc7ca826f1e09490610e9240ad43176430e569f9be609d47ca569d8e724fd2307c60f0c1a36eab4dc04d220d34fe15c8d3ead2f0134b4b569985de571ab4bc5d1220f00ac8838240ad2b12cc071506d846e41b28fdc2c523f55906349964090ab18ac15f809310aa031ab48d69117015a4e7a58f4d089237aaaf1cf7b1ede111c7ca530f9be63dec7cc8f531d5a013c9875071a0e25a4a78dc2b91e3134de15c8f1a986b30d45bc8c4307aa34da838c2c3056a3c8a15dc2bb20e23c8a797d5e31e5d5a4e78b82b91ecd30c66188ab4a3b71cec8ed91f4ad2335041ea8c4eabf715a46d24c35abf60f6c1e78c34abf72cfc1e68b6c956730c45598abeaaab0decaaa52498e724922af0c221071a5a22797d5fb2bc139b673682b71e5d30de1e783db186d598639b966107e95a3e1ea8d38988304ec27547bb8c921eea5bbcc4116920f345bb568d801a006c07052498c924922ab9d5250c124fb2a20c6090ce934d639685f72ae657a2574d4411a6a0e345744eed9dda13ec76d568b9c923e5478e85cd1bbd5a2639d83f4ad0f39247b78f83090e378e2eb8de2ad0b0dd41c68ae6860704ac18156838e7619cab40cf931ede3e0c4348f8ca3d347a488d567f9ea63e5435f8f98acfb1ce492454578296515a61fcc3f16ea0f345a3466f8e7619bab3dc73b0cde59e68ea91ee98830f6c1e78c40987f0f6c1e78c3eacef1c6c1d653af8e6e1aa4a2093ae9bbf0adc6ef558ba312562c8ba5675a0261afc80756738806100423056718536033416b566f85320f9416a566d81620b4ab35c407001e1004010966982b21482933c1370d2934d6a208d348fb70f4c88b87db24cd44ce1f49132a95b1cd4a56943eaccf3b241908fa6ac3f18dc2548478a0a718e4158961f014a084a65fc5810e11211e65f9053108e12542489022accb5154764566387b23b3ab30d3ad0d8d597e0448284acbb08d4169565b90fe4b8ab2cc0510491595e10485a09fab161c3864fd18afe48227e7cfcf1faa12147e856558076036ab29c28b06a20a12b28d3ad25bd) (ReplayFast.packedGroup 6 0x239c06d9566a5fb03b43b687df0226481c05f84652c26239a8a0c0ed25fa45040898219249e239ab09c9bb0aff15fc495514181da121c249920722824f4a97ec6590eca1db44068861240e1214339528f8e66271a91dca030989469eab989c6a16b087c45e507784ca45f2502c0bf2169280e3338403080a042425b4995841a08240f84985a0ae40b427d9064928f089ca21492b83524a3a463d2ff2476096244fca03034e26542d685bb113e035450289db125619444d98649079a3d9a44fca03113e26cc4a38985118d251e0cb8225041e251c0588792928f100c20280eb01da251a4c2c403080e05ac0b68984940f042483b4a03940625924f8c5d3234d26164c292e313f9251e4f89077128d280e2df85ad0b761a8c3888a030dba4b44bf782cf0ca1280e2df8021062616b42df86a3140e008400788c702be0e1c0f88215045608b4bf589b3113e280c97e9612afdf0084007815f03e95fb607a887f027a058a347c68f09d15fae1988ec0afd34a34a3482f8afcf1bec377872eafcb129c9ec51a98d1613ba1f1c3e323515f8e2fd86b92699240679b8900ac4f06bcb13478d843a15a43c64b9f8ace15d42b88b9e876f18f41db82b0afc318bc318872ea5c305ac1bd92e0afbf175c99055718d7255c275ecef706463af2beec6332f361a7cb9a551386ae544abedd547153a053c56f57d98dea1bec29457d78c5e18d48f257d5818a35a2be8d28d2b9e5f42be9c14121cd5f4686882f4a97b1a1c277532180724c842075067a97a419abe7d28d21a15f3608080ab04255f2e2a78524af8b18d4be25569859a1efa219c403086655a2be4c0ff01f211f2272c403086605dc29d84e50b855f1e16e80a105a95f16a0b82ab014a0be29c0c5d727015f0e1ce8f56af8303f417c5297a52e5bfabdfc21d0ad21662bdec6490aea471a8b5c635059e5122412c4a3104a14b215dc3c9057645aabddc2c30582393aaa5c6b92a953d1e7a383211d691ede3db903489ab013c1ff87430e821354215554f8952038a529d54f14a55ebe28697aeaf734f5c8df847aaf6f029c255847aadc716cc2d586188aa7154cb7153c38a325b929b6d3c3094e106c003800926da10fabdac4a7087d5ece22c91bcaf63127c9e657af8d0e5eb62a784eeaf570c8c19883351d6d3b067608321065e3ed2760ced3063a3b02ad9c24b05f111be076821b2d124fcc3f495b30fce215c3f487df0eda1cec11293d30cb203b42e384a3022618a405e80b30c9642ec23757a98ae644828f6d1ed02215e9e10c80bf24b95e961e791f4acb7596c87b57a394520214551550584ea5412bd0c49d06295e7e279815d2d8933362bb9586905b177c3284811818a32320fec4650daa068491b8ccd105a07f440884a2af3b0f6405d579b8a5251fc292579982fa1ae487b83672f2f092c1ce5795835a13842ad57938a2e5e462f1841eaf1f14d4221578d8c925a0ab96c22b03e1045e01e972c822304440fe8116adfb1ccc3f287e710de215cb7e86c8af1705ac3c7578981da4c92bc3c56708ca3332bc2c39d06c933362cc8ccd0a99430e24290c2a58b0f3c8fa819b25895e0e1018112af03450438949738e7225cabbfc1092efb1a2c6fd577b8552571605295c49e03099c1348dea9bcb37947805779a8f244dabbbc65b27db1ce49f696fea43b1ce490e96feaeeb26ac4d38022918b23144608022aee75dccab28b14aee70e041c68ad2aee30644891c22122455dbe319847eae030884b805517aa2e084a618c5b70b5e1862559cab318615db611a8f3712453ae675c8fbb06423b7abb5cfdb1fd213f476457698b6216a430d57678b6a16b430d57658b6e16bc30d57638b4e1102a58cc452962319abb0c5b12ebf16a430c42fb846a0bea86dc73702da436cab547a7a30607b2123c7a7048d5d76866803d02bd28c6110822514614bf639a92fcaeb7591c38557598c56192ab6dd6db1c3206f471f540581261d028d3c4fb280a469c9d053c78baa4f1a9cbc041272d566602180daa4fb431414a46138b9a09d487e927d0c254476b7f911d2d1145c6037818c90574aec0d3917103e2010468d4821905620820c7d599031d5d5e0a68223031d5d56332872eaea708ac06a81f2a3b308748ec57518be610eaba0c57d02c506c60d89740ae5f00ecb97574f814e11f2ba6c6df2e6a157aba5c5db0c315d2636f85c308e2157a342c6850d0e42a2ba3c1b30dce0f0a9d6d3ad0d855d162f18416ae6b10142ef9734ae87011420f5741835a008aa10c009284143761bd90dc984f309c1f8573f841e1582b9ec6db0ac148ae0d9922a8dbf1b7c37185c2883b011420e573b815611faa11c00928455ce62f886b10b855cde02180a301b55cd631985c2ae6716c432857318a1e45fab97c0a300455cb609b8022ae571d0c215419fa18a026414b819f0e8111be314846eae53009c03a4cfbaa4a33ec29750df843e01b486f40718e7601c29ebc0ad27ad5c76031971c8f93002c3e45727801a006c06e5725a0f2098a75cc33506463ae2b91ce731cfa111c7455721ae42293c0628a38ae4302fc0608b38aa9f0304aa7571f837650f2b8ec5ff087d5c6e35a853cae1f5c3c17a4ef9893a0c3a76ecef91dba120c7745719a1a25c4423e57178596037a345c68f0d161cbab8ac6b10e5e1a3c29f57138bc2106ab88c10105ed))) (q (ReplayFast.packedGroup 6 0x196c32c89fb14062542336c5630ace48ec50c44a1893610142508873107a5494a9194e1043a159c458955711991286201840108c2180c2df85ad0b7616d425086a50d4e4e4433689fd0ce602dc1c688c88ce71b1c34c89668cdb128435293910d4e1c6c24d8739080610042308603080e19b43638697230a147c0a285632a4620d497b88290b02163450488f7033a44c424688708cdb02dc35293910d4e0e044b34595ac9202da2bfd60d1cd113462008405099f3dbc2428f828943126c39c84030802118430188d70d91126e201840108c2180c2228405080e27ac51284cf093622b425d84bf13f24a3c50e84a1142e159c23285931c12407c824903b1072013c43784d10d811286202840724562684250955711fd1286201840108c2180c24d88ad097e287494784bb13f2289426789eb088a1014203821d0b3620e441b886f0f0a1b2436084a11c12407c824903b009e13462e984fb272912860cd85750802100c268901b1c061284872818311a513462439265016d126e4f5801d0802003c202810d0936287425c89f91ede3e0c24384651c92285c2bf80da899f1a943538a108937043451289eb0b225544262883b140642c44a780b708021014a438f6f090e3e0a24cc4fb2641125e2f69658884f10042038f90884b1ca43854293816207ee3218d3e816f008400b801d001e5dd405b89bf0526239c10e81fd128215d42ca8835101a10944dd8713135e100c21380ff080a12dc32989c3016e26fc14988e7043a469c0fd4425816e26fc14988e7043a15d42ca88370f0a1014203922b24761604ac3898c87c7196c924429383fa250421389c30cb602dc4df8739080a555c4dd89ab0ace164c41a8293131a1b544228979138d0a4e1158021003a16ec007927b05260ab42c680d502be0f8a1d0c5672ac10a4e00e85bb24f60f9c0d39753055907ee2138021002e007400789a509765dd405b89bf080a101c0fd89bb245642ac91d8581131a239c2b189b3043a0a4c2ca41fb816e26bc4df81fd1282159c389880d106a548c4e140b7884e12640fd80c31376109c4d581fd1282100c20284bd138626bc32d80f708ca1c4c407880d1016216421283a111ce15bc05b89b70c861c5424b866d0816111c4d9858720790e860fd80c3137626ac0fe89410b5a00742dd858b256a5eac158898d0ca255841f483a0884b030c4dd89ab0e7e126c212856b0b1226ca0fdc427135616b42dd8401080602c424d80d5097e04844e189210ca2269432481fa8937030c4dd84271356239c2b78425093312fc4d24425818626ec21389ab03fa250425e89af0e261194407880b09361264321840b084a161c4d94427899e26fc213801d001e493c06d44cf899e48ec4dd8427016207f44e18941112e008400b801d001e42cc2b39774899f109c05889c3112e07f44a0856309a242cc4df4427912e109c4df86730cfe162c267467f8802101433f43a1931a16fc0108401080a122c2488f311fea0e841898fb68ce7109c4df80c31376101420386731c8a150c723467fa36626aa339c427137e392c268c0c3137607f44a0889701d6158c2c5858711ce26cc10c819d02261d9c3c288bc884f270c44b81fd1282109c2b190b3112e101c26889bb2156133a268c89709a215040fe89411386225c2b191b5106a451c8b1828d0b2226ac2c7875124f62632268c58d099f26ac05f88e6884f225c11381fd1282270c32d97ab0c8659f20fec9c303fa26ec91d89ab080a101c2c089b30ac648ac4c690b511ce109c4df821d22c20a4e41b8785199a255a0fec9c3140626bc4d58465084e133c1498707216a239c4df8569043a190c2d685bb0cb21ce48b0865103fa20dc4c6880b053259b424d4293a16a239c0ce8427137e15a410e84cf0c86280c4d782df0b5a16ec1fb84010806101420389ab08ca4084825903d1386194432c8739056652940fe97870b96179c4c6867f0da60a643cb8f330f720a4a213c6730e7e08bc2d08a03135e19cc4d580c31376119421344cfa16a239c50189af0ce6337c4d580c3137611942b78425084f161c4d984bf1356100420289a50816407a212c40108061014bd59021207a048425f8e0b08922692061c57d247502de1fb84010806101420397ab0b0e15f44d989bb0816119480c9023203a39c421384250c8a191c26784d1018602dc89c4cdfa16a239c50189af137e087466f8921135615d44e186590c92471a3d4c3dd0f51337e0108017003a003cbba89bf216a239c2ba821d2cde263450189af0b2a20dc3c28835105248dcbf748bd99be22f2bf7c9bb24761604ac3c9b32b0e255a85ad0b5249e26fa85aca03135e5fbc4e1865913561ce485a57ef8b5a16ec3288a03135e26ac49089c30c921014aab89bb135611947c457ab8802101442389aa9d835eac76057eb81b23cda40dc73301da1964305881a939f1cb417a498f880a101c4c7922b139d584e3288f36aacf100c203816b02da4bf64c492e314194a3e9478a210e722892947c7330e6a287286fc7330c16437a93fcf4306463e7291dc405080e43aa8a0c6592cf926de903927f226125e620184070d521a9c4bc92e3136d42d650189af080e42ac8ac89bb131a159c0fe4673a47626ac50189af1386196444b8401080a4a3c8a090b525fa21843398f6d2ace162c86155679356225c00e8401001e) (q (ReplayFast.packedGroup 6 0x54ba0c6c8d7031a1de446780b7223e022a3e5c22b01aa5b023bcd24f2cd606340108017003a003c2c685870b0222c446788c5119a1cd404583dd25dd0636010800f070e05b4045818d0b1a161c0ac91850ef21c140a483dd1d9d1de60fe806725b223ea0c6c1fd00ce022c1c38401080e147c2908697031a05140c887790f960cdc1eb80b692130f74a8d48ff844e487247bc383071e02ea479cf15056e38f2476c2272371239e07e95b291a7100c20386a70d524bf2464c245232d202e07680eb101522fe159808a917b019c0fe48ad8cb25af2452c97310c1227e6f18f4a912f1304264889181fe12da433c73b0ce9203e32c865b101727d4501894a8ff3067423292868feb1964a5247f3890e401a3dcc65b238d1e8e9aa94408ea302fc85941c5843606740e244d19f82395c2438fba831b0bf40c684d101160acc00e85bb0e021c1495d82af20e119b678e82b71c9113460c682fd0042003c268866d22921c141908ece8cdb06340e4c08b0566100420287012aea0fdc4af418d831a16fc2d681c909e61a8a0e4c4071f2607247c6857f8072175c24187f5025d134628d815e884f175ca8040c3834e0efa045c0c301160722061c1fd0186111400b800f01120484724408b83fa003c0618445002e022c1328089021a06340198487012a031c3b087a10cfd07262028f82821f072410c810e831b10047b740f78bae4fea061c1fd0b7e008400e8401080a030c21384d10afe03dc0c6902d209a1214831949705a20b3c806831d1f8a49ec189418d83fa048407b892b016207f4033818d0ace2294113866d119a0e1ca9c418d831a493c454418d81ee003c00e80dd125607f40338401080a101c92783e9142615ac44f851f0a421a5c0a28a2122fa233c1329567043e06341c3877f10e61b1c2e69321203e150c81340f7925602c448b896901aa224407b85670da503de4ac80f703fa019c3a8457f89a202c421381fd00ce158c2bf8959122e035444880f70ea31b04369d24f12dd1b06113926081ef03b407b8961140624ea2bfc4d1084e079c0618401080a15fc19787971db23b9424287011de915fe268842703d6158c06181fd08023fe409090770afd13460618401080a46cc1fb84d10186109c200840507ee46cc38086d306621b02369c401080a19ce33990328d831c042c68021001e16544b244278042100400784070d821d4436080c303fa008400e800f02c2109c4b288f322061b4a3cbc331065e3bda369c401080a0fdc8d980b707b2134638384d08d83030c20084050da61b048d946d383fa007400791028d831c041fb44d188021014b0743f794de134480f848d1ce5030e0108401001e101c1fb86c10da6030c4f387970e0a59a23cbc8ed12be008400789db02c2053c2b987958e0a3bc2061c6d30d8223b44af80210802003c20284070f2a276c0b0814f01861c1443447958802101c3ca85870a411e56010800f02b11b4e36080210802003c20386d30ea3056429246d38042003c4ed8161084d1b061f489248b2b057c21343f787ee16522dad0ed0ab116562008ff929061fe43d187f310a6101c80485950b6a404c27d89db0c3f163428f45958b2a404c2dac4072012101480084011ff24ecc8088701201a48ec84045958042003c41984d382b23b3a1fbc3f712be23b41ec80b681ef03ac07b8891097625820b7d25b02dd0fde0fe8021002e100400784050b2a0fdc80f8de3290609943fc87a3277e0cc418e832f20a23efc2698ee48b2b07f401080170802003c20390271bc6520c13287f90f464efc198831d065e41747e18eeb09a7219c0af917d0a3616521fbc5b512be16fc01083f70802100c2028407064e0cbc30f8ed922923b2477085d729060c4c18887ef0f6648ac971834b0e86278c4ef8e9709a617b421484670f29187e010800f0b1a057a2dac92b210207f400b8401001e40b46f1948304ca1fe43d193bf063a0cbc7e28ef110ce45f42cad7531249134624284d08aff100420284072002402480685d70afe079c99084fd1d9d13462498e7e8943149438285208933121c72441fd893237cc20084032d4a12841328f6f005a3dec02784071f1a175c2688f5305024c3475681fd25c627342ca8f99065613ec9c04595880a3e0c2038f8d0b7e00844ac83171e820c4c1cf898f0a8613347c9851b139507f600b85b512f6098c0fe837306d64c2a268c4991be6100420196a5094210147c184071f1a256426886970b2a3d0418e83211ec2187c4bd82ff131e150c3828f928c3f0da4201840725c627344e980b72bce22fa2cac3690b7e0084188834b050a274c05b88bf0c060884b3044d192b2101c7c684011ede003c7cc84fb06460cc419a89cb1e823d84756941f0a3d12862d6890904d209d4782861f1f291266200840308c212641329766893713447cb4499888a100c20084610936128424c85948cff175c11f46739d1e121c82844998b5a16ec2008405080e3dbc7c68f8309a2120c7cb8f930ca21c041598f992d3612622cac60313ce27b439986730cfe030c4f18405080e3e347c185492191128624d8403080211843018021002e00740078739094227b43398595107221bc36480b7071a23122cac7390b2919fe32d8659128a280c4ea46738d4a1a9c9c889de8943100c20084610942126c301866d2a4620ec42b87390cea) (ReplayFast.packedGroup 6 0x71c4de84d391f20f3c78b41c792b225944b3823509a6597416a80b112de23944e089a7033608742ba9161106e1e140e3897387a625524b7c64302e608cc1148969079e23f432d96b7024256aa4b4c2351e2d134e4ac8237046a462448e882f1e4e007c00689130642134a4b3c237046a4624405895792ae24724b2c959046e08d48c4891b11c6266c4b0c21d046e08d48c4817305aa190c4c8899f0f7315d43dc4959846e08d48c4896112b2262a4b0c23512c20f5478b4961856608dc11a918912ae23924afc3d5127525661598237046a46244abc82f1e2d25463f483ec929f4ed41f645eb8fce215c3f4876d02e608d4b4185eb290d0a461d582910759253611b8f3a92971a94ada4949897e18724a2c64324b9250ebb2826e8bd7190c05882da85230a442f5426984d237b2481c0d912750fc6058890282e70fc41198235295205ca49fc01b0b7a11f44f485670aea2854aab88fc921b243449f891b07ba238a49fc3d107a6236a486c91312a60f5446f42fb8566006c11a800d2fd505ce1f882fb02e613121a2d4e1107221bca1f816d064a00721a1c3a906860d1487a490b8796244a47ad70707d523c63528366915b03b4982489d912a224c1e78886913313c4291482f905e236c1e7891a905f0f341ed88e2903f03b440f48218716182c3bf47f9844a22b217dc1090cce0bea0b9c3f1263a1c9c8f181728f23576cbb6417387e208cc00d97d107e24c74119823505e6082c39381730b411336410918a82e70fc45a2931d04664a3411a82f301ca082c39692a5099a1e44107872b0422158c11b8235078e08cc4748991113225f4261819b043205cc4ee853d08aa115c1378285121505ce11b8235078e26444eb85c1003e14ac0b990c70f1e1584417918b13c11e463939198899b08d411983f105e64c7410587270b42161c1f88233046a4c7439382f3041616842be83f1168a08cc11a931d0e4e0bcc10585c1121a1684b1a801f09de1e4479b95db099a24ba3c8c5af0b7a08d4328870705a513362d783f1168a08cc9468235263a1c9c39582f3041e082c2e09415046e0f1c48685a10ac61cb4952821101ca194c29d88f50ff213347c084651302226c4c988ef02e608640cd879123151fe6478889d130627bc10c81730ff123d64cb88f5141e27cc36a891188ca26da486c72723c50fc648683f1122224de2de85af0ca224fa486c3f11222250c4a686490b7a16bc328890d046e5a340f28eb31e8a0c8449b49418b7a16bc32882352e4e3cda49fc2351e6d24f619081c0921b0fc44888235121a41c249dc235259924361f889058b5e16f432849038c86576a46ec7850fc60fb21f8c3f11206237245bd01706463ec21f8c937120a22341f8893c911b08dc11a83e523110fc649f893707b2086c4a6873b116e0fc43f4878b232624344a4893f126e0f6410d894d0e7622dc1f887e90f16464c0cd8ccb036e007c2d7801b0b7a00344a180bf0922122c44684bd097e11f420d81591da924ae36d870c916f24fc1bf88b6924315d48c64903929a248449f873b07d224ac44694410fd21f9c3b68857120608cc11a82d505a6190c05886712b720442481c93f129a223439d94410fce215c119823512060b54b6186430ce124ae1f48924924324fc11b823507924624490893c924b0354b2e4921879624da48bc2331e0524362ba8942920b052445b48118366204247dc22f07f1235e4838903121e241446c83cf2441207e39b9304894b108c406881f094a1c7ca6648d3829605345ad48cfaf9e52a2466c305078d231633395ce877f0f0c1df863d285922fe11488bd8cb21dfa45ccce92242333a454d0b7108d21de8418f6880a317b4028402d805a21da0dcd6db0371204611b82350dce0f1a407c21b04322252405d6352cb91f4e0c38df28f9f51741f6477f8e764fc23bbc5d3081d1abe113925c8b7f1ce400e408b8d5e022a2d6c65b2f025a0a2cac0ed247902de7808de480431cac38640178e961e0c0e0400f816e005c4ed80170b7e00842d6800f0d4616523abc699070259420c7c14b031d1b1639a85928b771aa41ba86c48937425472f40b78b5a16ec05b849a8e8b3e6c8618f848da71ca438646c9833a15bc1ed8810880f3a547429025091a39ea202ce650906399a201d45b200a3ff4241901488031d1403b41fd8e66182486e41c984425a220c6c737071a2f0205bc8bf0ca1022e2669548802f02dc00b818d0115005e00b81c90d9228820e4c8d72985063600b95b6803b088c8d840178806101c0c692e30d9207240108017003a003c0fe8067080225fc462418d83fa06344ef84018b5a00742dd8401080a022c1598651292e0fda364c587004210040078407249e59a20e4c18d0806101c4698a0d25c62624467837b0da64a3c50e880f039223ec3ab877f10e61b24304860b13a2243404281fc8eaf233c10b8403080e4b8c4c4816b0f9d07264c481c91426234c2df802112de0c4495d899d0daa0bfc39087d30ead1b4e4678403080e4b8c4c4837b02d6072450988a9043e1b4c3bb87cf917a064a369c8a910161f3c3a586d3068e068417e92bb133922c622284c88ef3163429346d391f622a40ce880b0e9507262c0923a831b0634369800f004205642008407230a072429046d3831a22e446b858d0da605b420084070e6a088ca5691b10d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x42ba49dc00f2145008e00780228b87003c2e14935a1a25ee4b6c9710925f08cc135492d891a124c78348f18b5623c22bfc4f50afd219e32d886692530f9493449258db632fa48dc229223901c6112807091c71cdc47148d98142236246bc5c111ad23360d588cc8cff00e433f49198bf65e3a48bc2291461243611296889217113c9b64903801e0b7c0b9919c91e316ccade48e3871a509246cd5ff2b01235e359914e916b0dfcaca480b84ea55e239ec38d29e5188e2bb96c8880709d4b4843a9820e58ca1d3c21b2b510d0e1b9932685ff46fc8a842e3870e53a2170c17312a60a3c48941c791ae0b840e3892512660bfc48e834312624afc3f4883d045216bc2de8651124645842b88567125224bc8f382e28687235c17081c7124a0d0c17f85af003616f400684bd097e1944491847d0836100a1a1c2e1038e249445a82ff02e6170400f85af0b7a08d4006858b0b1a1614328841f09de0d0c1d3828f1cda3cac79484fd03ce3a721d3c1c70b16158c170892505fe24748c68930868705cc4ff89b11402478449442e3838e170400f90ab0b0a06a486387110a2a5cb20d0c1a10c450b8611a834305aa190c16982ff02e608cc78b8f0305c60b8445588952d7a071c114924f114d0b860e382e1044e089440542e184660bfc78182351e2e02c40e382e1074e1ce439d880a874f071c4e0873d249e286a170c17305c20b8c17f90e9244e27021a1c2ff129a235c45a8173046e08cc11a888b12662474075865b044a1cec8f78f171e061f841d383a90e960d0c422816511e2246246bc8b505fe05cc11a8d0a916b08dc11a9189116a235c48d82ff2e4e24ea46bc23505aa08dc11a9189116a224c17f81730c86267c32d96eb131522d60b98237046a46244cf898b13220bfc0e385af003616f400688b51336162c25e84bf08fa264c20d955728b616b44cc48b582e608dc11a9189133e262c32d8991038e08ac17f85bd04524634b5e85630c86192445a80d512350bfe17f8237046a462446b82ff0b5e16f411a865120e1235e48d890b123922d60fa81f32126211c85b871085ff0bfc49281c6913b1614ba94719844a1d9485891470fce19f438c83f4905f0ad471745eb8182192487442ff838e493c41782ff105e08dc11a918902e6224c4cf8953044a196c1eb891b0bd65a241c089a285ff05cc11a83cd079625ac447891312e2236417f482f838e08dc11a918902e6262c44a895513820f4448e965d05aa02c4321924f137a1abe39c86ae9017493c4de42ff8452597416a80b11289071e17f880b038e2532405c2ff0f723a8a0e3c1c70642237a17fc237046a46240e388e311be0f2c47241c785fe071c40547b9803e00340ac433b829222120e3c1c7067616bc2db84bf0c31134ebf391d286770cec17f8237046a46240b982df05aa190c46b82ff2cba08cc090828486770cec13281c70466134c090826e89a716bc2db89488677597417fc2ff046e08d48c4801b001a0cec445889d12050cee0e3833b097a249c4918237046a462448d81730b5e16f432888e1125e15bcab0433bad1a08dc11a918912be262c417893a85ff1ee417f810d0036003448684d301b2245c4a5833b123205ac45a433b8f7224b40cd890d02e60bfc10c80eb021a08dc00d8233001a036448c8923017e394c714833b129d24b6086801b001a0acc06c894a921b1ee417f8219021a08dc11a9189003608cc006954b1016036449a890d122e252c496816d1169252e10c817301d608d405e8e312579245e11b82352312245a49ac237046a46240cd89179276246a486c17301d61d2c10287e10f8a510438c873705ce268c147893491c31cfc93547b9821a202c11b82352312262c00d800d01b2257c48e42ff821a0bfc1e783d51016247217fc237046a4624086898b101620ba0e3c1c7046e08d48c482ff11ca25cc4c544d3821a202a17fc1c7046e08d48c482ff11c60f2c46f42ff846e08d48c481c7079e0f644a941c789a61ee40e388e112ee24844be41c78f7208dc11a9189038e238c4c58237046a46244908990838f245c0e387b9121a25340b982e105c60e9c17f88d906852436114821d11c9236639c89708f73134c0e38237046a46240b98233133623e44c3819b129a26f450d821b0e76196c78182e10685134e0e38237046a46240b984d3137a266c47c8a1b0cb61cecbd287eb046e08ccaa58a0b046a46244cd8a1f0d4e1c841d4894c89a71ee426981c711b20e9c4a648d9846e08d48c488d88f73071c0b982330f720b8478147b989a608dc11a91890f7223664b088e28f7308dc119954b11b2190c3dc890d136a270439c915311752436269890d0e7a597405891d8921b08a44a581728f73236432181c702e6243411487b9129723f432d96bc8f7308a40b982370aea27a432d87b907523cea486c8e50aea269a46cd6b109a7071c11b8235231205cc11984d31236236c498819b043a23644a68f0307520b8c170890d12321ee448e490d85fe244a46cc237046a462448647b9846e08cc39e92bf0fd21f84102894b1089134e11b823523122434b46893a84cf02fc49141c792b208dc11a918912ae05cc11a82d50c86071c47289bd1382269c10e87b8838f08d416a8643038e25940b9823309a625a411483cf11fa236432d8efd04ce5ada269c965046a134a0e3c965046a) (ReplayFast.packedGroup 6 0x36601888af01b2151c4424087810e250a018c29311aa288c0b980eb01b200c44e2837f0e7607ec1ce826507e24c12149c0d9046e08cc2a5829305f7552c1cb42938a8a099406c8031038e08dc00f85af046608d40068595068a0bec14943458b2a03642a583690062071c1e48015001a019c0448345138256b4507434582e603ac11b8733260a12e44da89bd068a3d022cac0d90a960da42a2817301d6071c1e4823311a222ec399822507da1f9c42b8595050a019c982459582e6196c30186748a9707ec1c083871175151606c839d0a8a151e1c381fa8a8b0054119800d010e250c45944699c760c8c72843f1838e08dc00f85af046608d400682fa8677071c2d785bd07d2194217dc49f1f3201ac0378323066a17547898eff1d3e05640af81e509e638ec15b823f2fbe1e6479e87430852202479f4293846e03220fdc2371f4d03660e383c902e608d406c870303f6243c44489070e76489c1f880b1120107ee06c9765125d036601881c70e0a1c0c06c82fb03f658d43c895db11b6222c05f8e4b097215d449841fb802a16bc11985b7001a1864b2f40d9838e0fa437c87030e0a473406c8941126503660e383e9036e036419d873902e6196c0e383c92e4e25043c881fb123903660e383e901b107ee8c696eb092a489a0fcc2270225032694f8de88063071c1e4865d006207ec94b91eb0cba07ec4d68031044e05cc32d91dd289a07e438982932cfa05cc064846708d20ff40758545236a26fc85993ef106a009c02785c70bce20a432590fb10a21b3c0cf84d50a9515160b980c9044e15a42a285470b2a4bfc858883b2a4916561fe822702e603ac39c865b038e0f24bbb95250b2a171c41a925b004e013c8a387d7108a1edc14882e8819311a411380eb0e72196c8b188c70f8a451c41e876d10b21664bdf8115265219d401385c701910a4e01881fb0cba23fc0b941f983f619744d691dd006205cc39c865b03f21f144309163265219d42e3829311fe099a149c489091a42ca147c5750ea1099ebac90bb269507ee44a889b006205cc32e865b038e0f248c692bf04525af43f487e10fce1f7c8a388570dc2096443384630912171c3e7888703f615a4449934b051e1fec85f41f9907a5bfa018c17303f203ac32e80310cb6071c1e4823504ce23bc4d683e92dd64c941498926867705cc075865b038e0f2411a89bd11f25bac99283e90c8602c479b893084cf05cc0fc80eb0cba00c432d81c70792099c472873b2dd64c94a2087e90fbe477424688e884cf05cc075865d0cb6071c1e4823507d21f0c39d96eb264a510432180b10fd23cdc3ef91dd091a248a0fcc0310cba071c0b988871136229c1f383e90f86224c445828f03f25b7436686d508c63f4445140d99282222a018c65d01b2099c44d8893033605cc32d81c70792203c44a888f23b61cec91083f30676171c3f487e10f161f7c8a381c12b220964018885484cf197406c87b90fb208640b980eb04ce044c3b2914722c62474147898a84cf02f413347d982e603ac0e383c90e764c944eb82668f73071c32e81b7046e006c00683f112aa1ee43ec8e9f06463d1c38189ea8fb3052445d43f182e603ac32d81c707925bac1f893248ecf05ac0b6880081b322340b9865d03f603ac0db865b038e0f2400d800d01b21d9c48e96eb264a190c05f87908ecf19740fd821902e603ac0e383c9017a497c99287670f0a006c0db800d01b2071c1e48237046a5c1c0cb893d12a907ee0db81c7079205cc00d8235001a0f9406c888b112a07ec91047cf838e05cc1f383e92aae224c44591e111451f0e0e383c902e626b41f383e91316247414796dd04b2118c3e195570fb24b2c4dc465d8cba286c0e383c9138224fc8c6465d9156493c47e8219038e0f240b9801b001a197406c8933017a497c85887e713821ee44b883ed0652386232ec9f7249e23f40e383e5133e25c44e0819b115623f410c81730cba071c1e488d106fe1f3c87187e90eda1f7c9b487ed245e05b40b5806d00de20024f5c0db2bb524f649e8e3a847704ac11d49e787d2071a4f1c06128cd278639c91f693bf02fc89a49dd8d3e137c28f49db870208943bf49d7817a488a4eac98103dd274e056863f055927460d383e72e59273632c86492d79272e08380228327080c0c949c7a5ae049a4e1c7050d0e541c8ba49bf844e46ea4ddc0a1287526de29b92930d620c424d9c5e12249135e09684d680cb16dc2fa85f300ca008a175c65d05d5027e04f95c0936344ec91549af843a5ef24d5c50f22ed26962bd85a104124aaa4d1c14d06fe05b4a9383ec9343087c03791c31ce926761f481f49337011409b851302bd20064008496933317dcb7944cda1964f72045c4cd0115003e0079646932f003c9484117801e045a4c9c00f2e992646007972e931f003cbad498d801e5d2236fc00f0dbd262600797388363003c0d847a7801e1e9a4c3c00f2dd9260e0078d189303003c8c1497f801e48c24bec00f20d925d6007897492f7003ca7b4979801e49b24bbc00f1f4925ce007961892df003ca27496b801e51aa4b4c00f262d259e00790a092cb003c9834961801e4c524afc00f22312566007904284ab003c12a4957801e472a4a9c00f2451253e007916490f7003c43d476b801e1daa4a6c00f2295252e007913e9293003c8564945801e)) (q (ReplayFast.packedGroup 6 0x405e2f1841aa02b004412d5009891a423a803d54b2e3a4a4a553caa3154e0e04557500585560aa42d490f09fa3362c8c68d549f8b2aac5f48bed110e2f6a7e1c44d1bed39b642386d485770aec7364f1b9e363dd27e0cdf31f2a3efe2018f7a9f6f17c435d4fb18b1a14a268ec2c31f2d2b9668e8b0715ca0dd45784fa5856a3c52417d2cd058220ba7d1cacb1f373d241608e3c9f0f59fc05d4d2baf7638fc1628f669a3b34741b9838d1a553e164b2948a9f032bcc6b593111ac53de605d8ad325b233da7a3cda7224235827a2c5d12d553cfe1aa83969e771ae41cb4f33a6de0decb428af286f70dec9b54f31997e0d8a795c21121ae0be2794ca4d00de2f9276fcedf1a2d3c5e65f83668d233c5c14044e581520aba26ec4dd0a7110d621a84e50d210e664a483989e4f4dcc1094a8baabe2a2c0a78ac09d77176c37696f09d73028c25b41cb9d763ae40e595f929a93c5e2fa97249e0f5f843284f018bb21bf437896f0813f010404f49c58bb2271277fc483209d3bf617782808fe3175c3f84efbafa643da777c5f32e353bb699b8eaa9dcb1ca47724ee987ee1b524c1c0cb13053b963208cbe9dbf2c8c0a48bac9daf25241cb46e78dce53ba75ed5cb01c12e4e0088b929d3b551cbed8b1c9d2b0c144b24e85ae1a1a8c2d386ba836b38a4ae581b49ce708ac0f74e718de21bf4a6b8e569ccf1ca41d983669caf45e4b924e539156211a718d37b062123f637988fc9c53048c08d82129c4f2b845354e21997e1cba70ac72907660d8a508c0111421382e4f1843c9c134eec88241fba22207ea6f2c503116535764598507206d28460038a109103220435a85c29a87250c75e4d3f8b720aba691d62f1bb128f66918a3d1afd34de1118a2a943b287470a4d319cc2396c2448e5e9a3304ec86348fd8dfe1cba1bdc8fd06f5343eb038ee89a17387c71384851c410dee1bd8d1e99bf266421f4ccd87d61bf44919706997f1adc35985c292b706c42af463b8c761cba497c95b125d3136b549030984f5f1417a4bc18c6a170a5c9c01902fd2aa656f8d0f15c2345a1dac3b50152505a537c6f10dfa1cba51ec37b15f9241e030890694632e0c1ea8d42945f071c4bd83c4944f1b5c2e14a25818a030451e4a23acea3f4a510d03929250efe05083bf0551287e86883f6943b061c77a4a1b893a0d64bf085c29433467c2304a17a6c6118250ad73d0b1d284e10989492e492846009898693ff09f44ff4a0f841e082c0f84a0d83c20754109495581fa03440d392bb25a6095483c894512a9282e13d905e94130164b8e97e892fb1cac0e3803b023e01e44bd897d0785280ebcb83969403141c19a938093ff015cab6430b8616170a4fec6f52e1927ee25b84c49033010c06e412f903204ba4fcc04320a927deb8685c293eb09e490749f3848a54a24f7c3351cdd27b61a5936293d7565c4b549c5ae6618624e0d6311ab926f6ae580dc937304d401149b7936e26e4514814f144d26e60a5814d147126de5178a67029229024dac22b034e07ba4d6c94b0e110a9e18282a70045267e6268fa2931706c42ae4973802613c24b8c6df0ab1256e054897292ab04e40bf4943866a3d1a4a0cd371ef924fe78f82b91f3506ee7aa81bb1c7924f69748f5892674c249b8492f8272084a493c3fb07fe3de2491c49d062109de13b83f48ee31b7c2af45a39d5a0c847a04153825a06ec01785a30ee2054a487c1af0356008a483c5351f0d2406288974491fb0dcc1c68d3091f30f348f548ef93124bca472c4710dc65cfc25b48df854a06bc92a82f691bb0ebc43f48db8e7e48e246ac72f13c65b5a468c4a7233d231e0a08693278922ee01e90d4916722cc45d8eef0a023b5a45dc4f509ee3b7a459ceed1df5062e10d837f031522be19a9672915711f423d863b0ab9229e17795f49147084c4c090d49143115c29e427384e209ca44dc14b2aa9225610d83cf184e464a1d3c21b07b223741d348938d1652da447c1cd21a9222e4f1843e911318d416682ab13a647e2443c38d23d11e6e02b827d24191d1e2d985ab0c3918463cd87470c211e360ce878c910b16ac30d48618b661a8a42cc84503d2202242ac2c50926378a422c27b27951f6609a81e90fb1203e00c82ae9013001c94447fb807a50723ecc51902c1168e3fd88170b451f3e15c975887071f3c1c1837d15e11f3e554837f17b11f0e01e81588cf71754191867a8f7300642784427884e175c91f95188f6f20ec85881f88ebb08845884751ac222dea36ad7731ad62bcc1c38cd08d9f05b400e465d8a8613e46d245998b3215ccafd4599972615945c745958b7216ac328454b8bc219422a3c007274d151639f86dd13310fc6333977e868b08841a1963f02d6091430195450e790b862b391608527144ca0941fb936e05dc29c40878cb659ea00ac015111e0054043895503f61cec4b841fb922605cc07581c7079251043f0914703f6275c46f41fb82e6071c1f382e122c625c2043c01512e2071c4aa83e911be021c4ad40d9892a3dd2043c73b038e0f240b980bf244d00c63ae9342802b0054119800d00620364043888881b3036401888ab115e1ccc119889503f60a14033839706d2071c1e482370466552c4509235110907ee01888ab01b20da40e383c9115e22549f587e510de1ccc11b82330c060e5caa5956b1141) (q (ReplayFast.packedGroup 6 0xc4cacb946296ef543c0114a3196ee28c4b5a4d5d84660d4445148b39aba22cc2828de49c571b74a3c4d0fa51a130224dd095093638ac2418e5a9a17342c687848d09263b529d3d67f17d602ea0d7c367035e03d29c8c63b08f14dee866815ea6df2f1c8f48bcca6db33a48f48ccea6d751fc2dc97aca6d308843bf5365a3f221fa9aac5250a525e6c2a793fea697543cb0152359d5a0cd47cc4beb9d6a3a8419a8f5a8c1f48d43078beb0c122fb2993c63b08fd41be7508f5b064a3ce206cd06f1c8203647b853259e6e0ebc69553218e7622b298fd7df1eb94c761ce9314a62f2c14672814917114c565538f52a6175f2c2945307ab2e5c3231dc6370c754bf67968d42a5ef0c241b3525d85664972409d5cf10254bbe0a48190a5d300fcbc952cd9a0e448466a4eb586520cac75a467b8cf63ce2553c4dd154e43ecadd8bdea5970c24011466f8cb619ba95ec1370f854a9636a8f52a53f464c1894f0b9bc63dba47bceb1066a3e8233bc67711ed38ae84a8e58805f00e4017492d9e1624b4715529788ae27ea948d7d124c94a3eba393d69027204c3975289897211ea936c7332f4d49ae7b78e4909263e5a834c58503e940be8df916f140d141e8178ef30a0e41a2934cd5b23d2365a932d3d72e8e4dc2930cc67156e31144438c62a4bf1cb4395869512dd49764e98f36910b16cc4424bd389ea41721b8c37117a548fe50384c4a47b3e647b785011f254186537882ea0834d94b684447a0c240b42239040a477256417c402f9c8200bc7525239a7323d7291bc6dd272548d65f08d8f0c163632918d6ad1eb93c1e2ef86f51e0d48ae10497848e7b35846d58b0b0e7a368a914c5a72e65054e7a88e3d1e9e3d540a98ea0a44732fc4bf425784ae4e4a90ec5290a4a15ec27850db8e5a0d9a76cd6ad1db13ece72482c11ec13cb62798f2c9da31e5c7b04ebf9da20cbc18e8ebe9da33ecc1908ed089333e0c24c8f6e96ab3d3c71e84871e950a9e11a82a69137085c44d49d787b6275a3d3c1c70f4d2cee59d83d716a91f3e2e887ce938714344e145bb8e6e16ea4eec58113b9265e98e899692c30e3486d48f18b7223c24a7cb4512c123965a2894e91bf197c47241018202237a1dac2cd0769246622d96ce80c3018448c4b45968a00528fbc54f0a1616a423f80190b5613ba8f3c08300fa021400a80228f4708643d1418f842e063a8f1c73325ed4786110942690570f9c41551c98e6647224bac23712e922be7508f4b115e3d6a8ecd6af1ea52ab626e8aac9a3b34747b04aa19d660b1470c438987122a828e5c023061706ac1854ed9a05a40cc2828ed8a3873a941908f3ca3773dbc75688af1f3146e629285290b0613c2887cf77066a3a923d8cf971ede3c743d88e4886e3443c1b851b186c6560c4a44f319e6208cc1af51a781762b5c66a919d871a3d4a578caf102922de2815c2d723260ac26f2c4f91bca40aa8ccc34d2f090bae8a3880d05d61b8414684630c81464e16b83af05b92ab65fd8bdd071a2ab21c1c4dd07062f228c5cf7b1f2a54146f95185863a3f2a8c1d39301f257ba4d5c56113561dc24bfd58312fd45f67c98e4909163e0a1d0cc831982336466d83a119a512861f2887f094145de1c38d78a2cb0e041bf8b1e960f0dfc5835153a8ee0a2a8a8c68b0a752ba6bef8fda947b2ba451e514f87ca0ac27f2cbe929862f6a5f1c4851fc90c2e0e3830b07892b9e824821286e32bcc1b88ae697b306ac7144b2f97922cbc5f1878917b1353e2468fe49a8336e46a794c31ad52dd65ba914f19b60f4c6a0514fa8a60f646644b759702514c5ba514b8356254a89fc30d263e0c3a7d7d1491d9e0c847d7513992f640a2185c2a106160f0a708d06120825414708503784462bca814c0a90561357681b8d5d205222ca892c13b12a5447e290813b2871447616990d1236544661db82d6a21b52cca505103957631fc1c68c4ea1f70e34ab250bf824a0474109508f988642fc847488191021cba4a1c14512853c0ea87830c84d309a478150f198b247a462140ab815611ea874d07904bd439606580d10045438e61180bb29722ac286ec2650739108e2118c5ea19341f4751cf4906523a8a861c0d1130142fe59f83d9182d42ee10d83f4a16b5c3499d437d86fa0e2c05d50afa3d231fa856c72b0e1d3fde28384ff1fed0fbe39b83eea147010cab74abf98c647ac6224389a146314c1c48abea1470e2c1c78ab4a143476459e508f9886530c62c49a38442268a841c1c703e607d401e89809c730b0415a8e3882a713e40a95081841a02bc4a44b338ace15d4599507787aa2d5a836c3cd07b62dba796c4ed1f212d561e683db16a939ae1e281ab12460f0215bcf2d056e39aa825c9490046084c09e8366a09306c4b9d504380324f626d9cd6123d6369a5cfc5991b66369c2b68b948b332e7c2cc4bfd8ade15a46c54b3597fa15bc59a427384e64be281ec38d2e0123deb8a971b0b85137647b84dd06fa0e1458044dda07a02ea0bbc17709b93cd679a82b71d1140f61c7838b159d139e27381628e7b05b439e457f9e963d3c7aa8f390afe3d42792ce51056e3c9281dd1e11a91409672082b71e31408e866813b0a4940861aa817e9f6f25144a48fb6a03b18f4155501b99ee4484668405187f60142161cf4905863d6280cd0f9221a222a804d009293d) (ReplayFast.packedGroup 6 0x3c2a7d6d06d08c10eee1a6834f07761cba6cbc4b91431097693491e9287e325212dd4dd04b6097402d84b69ab33564651922117152e8e3d691110a4110ce219919e8fe742245d184870fe60c8c7d64d5b9b2e32546ad91c51ab1365e8908d972b1a328aaf5c9cb096d471632d91c49093196c42455bd99ee47a466855b5ab7a1cba4e5c103139541b6bf091d50e5d35366688b7b07a634e2357d5b516ea1abc2ba8b7916db0f2c5b646af8d5e35525a7cf2f169d352e7ee8c91885e1322357c6af07962dba010c72700412cd6af591e920d929c6a8797a08d5f0f4c0df8d4d1a9632443578a7096672ccc59a55f99aaa0f645c34fbbafbe3eeaaf5cd69192e50fc6b34c8fa3d2345cac68c8a969f2d945ba91e92cfa196c6418c8f07a62d3aaf3cd8d1aaa2e1c9108c9eabbf1c9c30046d38e4a1b4aa95d5eb0985468e8d193e6a08713a486390432a55573e8bc800e9497512c52555b5990a33ac53195b5199d486632d92189cdf448466e47f38fe639ba34dc7770ba61a6aae0ca2914c25c04534533f80124cfaaded1790cd154be6b98c9b1a7a55846b64a7b9712355c6c98d85194254bc53d55bb8d2a003aadcd479221556de5338cd519123424adac2252b1956ce56b8cd5110e341aad6d027259956ae92784c89fff071c3278fab92961c325d1cfab06463ffa1ddc2130776509a520cba316fe29043fc8b9aab5325241b3559596ba33c42b78d048d1f1b6c3475587adfa07222b5c56b01152f4e66a8d092dea33f24c2cbd3130940ce682856719e13fd624584911fe9409e6838b5d0aea33c25e9cbd30a02409a5e9cbd320652e7eac38cf50aca33da311c5990c462e7aac8d5910ae215cc5ad559196c615dc67b558d8cb65ada5d4cb9f0ad615dc5d44bf797ee47a45ee4dc39aea369c6e28cb11b8616b46de442f885e1182ac3c5710ad6344aaa2d54519e110be21784c49f9b5904939887e916f3f3445b4111817e0442a3ad64128ea21faac1d583061e565c77c5583878a39ac10795972a31432e86584969f9b0cc418e8fcca30b21dc1989184aaf318ccb9d4ed99d823b64678502789ee409a573c63309562b9aaa2cc8916ba3424683828f14cd52e64cc85c2a0db359cb5f8b9495ab02ec56a838d19a52b0e6418c9d070e2b0a699c1d913792f165e28b29079e2f1a340c1e915d50146340805086df0dbc1b5c32d07020dac699436f865a34841b78d789f6b301c9178c469da741b4b478b7a9d6f296405f8b46950b2a1405e8b94865b02ec66a837519750c6e769832d06363ada769ced306323ed2346c68d2a8a52e2abacf591e96215471e556da85a41c2ab5c4710b1d559e4a5870aaacb278c109888b0206008a62fcc1918ce295462f8c450eae317253ccd551b0a29e46c78d870eae3382a5cc68d297139e609a9462944b289473c4b1f963e2bdc1c08ad6a78310ec21e85b127814a467a58e3d09223d52529c289262928965128a52949712ac1094a35946a2cc405e8a4a960f18ec896443982f610e24e0c9c12bbe2c1c05d4eb9813a3ae28a8c0ad252142060f392248873041c21c44cd899a10a27f9ca5123d229627efc473015d3f661b0835f197e084431990809cc308448404e5f814e084a6bfcfdf1afe3f6457e4d7f870e0dfc6bf452da2a214b424884931fe514b6730848f1cbd05c60b8852ca3bf1b741f5425984b2477ca70555f967a02fc528508ba2e649cc0554ffda11639947fe84951ff53f7e05d8cdb071a2b727ecc38116492f8e7ef8fd9091e2f8a7f3c155039a278c0114fdf9fbe3fcc2418fe6a15313848545555976e47ac5df51fd8e0e47f2aa8c8e128713f7634f86a10b8525fe06b80cf12fd3f667ee84891fb145467ef8fdd092a39624c4ceef0b8626248a855498d1613a2aa2c2a10b85133e2678f968547028c1518640aa73177420e552f8e765e9a6f8c4d90a624e423a4cdd50e9237c2a93c4b70985548ea9180c501822902a91cb8f017a29faa8dd24f01bd43a68bc90e89f4b3e947a445fbae3a17eaa8cd50f0621541e74094b708c1241e48384b6aa0317cc25b54f788aa27eaa79d67f1b5541f6695932507d53da683e92f906563da295cd70d257153be5b38dee8fa73d4c3e98eaca9d3463462254d5a8f2170aa66c377197e0d922fdd503087651c42fd8364946b03140608a34a09b121482654b98dca170aa5bc72f13321aea2a8c011002615444f154a5997e0d82a50d58d0f81206e036821f1035527e1958f98a90719247ac546b83ca3822a33c3271d9d516e18b832b1f9522964528670a8a73d4c1388df2a89f178c28b8416a883037c695405fa40a439c3a985370a7217f402f543f8cb659f2a1dc13d0789509ea878312a5f341f47a44f9bada21c425dacaa71f364be47e98ff106622ed27cdcaa71f354a8e4919111026a148a2abc72d254511f631d847d0aae12d41095425ad120fd4a9d8dd0a83f47a46284fc999ce33846678c8519d616b46714ef59dea0c847e45415835e412a958c73725620962311c62317414ffe5b294a516e94fee0a7814d15294fc61a683b1042506be00c81af04253eee198831d1f754fbe37a86e91c414f769308d611b4e23e46a441e383c6075c10953cb836215829dfc2b323754ed66a18cf0a53334647c84ea3a2923a8a84ac1df03a6084a772d50f2531396e3968ee49bcb)))) (q (q (ReplayFast.packedGroup 6 0x71c00785d9129609ec29382cf2952034c06682650c9a12ec091811b08aa19a447789e91fba435429449e9a7160acc4f49601041a157c4fe8c410b322614bef902c93d30b440e3895313fa04eca8786d30d29269e2ea886c8abb1bec2b1825d0c2a006c16881c70bb2252c32686030c862ea43298f611e5e4ffa00dc25d0c2a09ec293864306d240e425d905307920b3438187070de21bf4a54855d00364f64474d1b302e6269c474922113d1157632686690c86003c345855d0a3e26145a7505384ba09ec8294ba99c420e5a293c25d0a4e0fa45d486dd25a20b3c96592bb0bb241fc885957d110a17c4bf381f5212e5e1485252cb9752149c00a825d099209ec1f489dd8c9a17644ee4ba989922ea41ce51e3ad4e5a1a8a4d28d05a64e4c47895909753149c12e85d90c9a005430a8ba9001d414e16988f105663e3e1329686975309ec00a84c51752033c06b8397197e25241b383a925952ea613d826507d20acc16988f12d0d149e293839c93bb18544ee452784ba09ec29380150bb2132430a864d07ca27760078397197e0c1ca9691748a4f149c1ce469b80721a6a293c527099123c6be793708a4f097400a864d0bb218544a5852705a21bf41cb8e210566099426284a92d0d149e00a825d0c2a003c32689dd0a4e59145d48fdd11e23b025d4c9dd0a4e591412e82b30bb246ec95b85a28a4f0e5c11889dd04ba185400a864d20a63f745d48f8f0a4e3b025d4c397002a097430a89dd20a619347ee82312bce005430a864d1fba176465f827b0a1e2ea4b0850538462057413d9053069a168a7c7c27b0e023b045d4c34d20a5277612e827b0c060acc3218369072e3cbc05d89dd059e59145d484f322922d945ba91e32a492ea613d90271f261c045d449dd9e5e005432685d9197e185400782d31f1e4224aff89dd27ae46caaffc6030c86158c2c097e727ae194c9ff960e9f1f0b4c11886150c9a1764813815d2bfe13148299571251a083410893711f1e475c62055ff8e0257fcaa2d28d09893e3e7c7954497532ea4affcdf52a89414e16984c508aa4a349b8939320a6564605284b69c4f09bc1a58d4294d329a47138a28a04f5644813490392060bcaaf3c51f10fe4612a97c24d0045400e7fd848720051ede81c97248b271edc2c951b9a04646e2293c87f0a4d49b605d8c8b16c6345c67b926d14d552be59b80bf149951ce8ba9392a6fb0c846f453519eee3e742488de2a3434f645c997cca2932d9c7fc4f85845e5b0276cd28d2f82130a257d1bf27ae281a12ec25d073910ce39d88b484bb097439f864d0c9e190c927950b095e0f2416887070de20a148e982330866130c1cb95e71c4212a48d944afaa160974927864d0c9e071c257828508663b641cb8c9104a63f74a994ed9838e493c39f864d0c9e190c1cb815d04a60d4c4a5800f2b6a12f453d8b2f0e021a1c6cbcf8f09eb3e3427a8f6e886711848ea8432965f37d453d44af84ba071c14282d304ca1cfc32782b3072e094c1a9894b0e5e52bcb43443388c21cfc6cb88cb1101097612e839c885f40e47c2949284bb10bc25782cf0866130407f95ef050a40e4166864306d24494843917504b910ce257842f050a12eca85864f0c6a08d4597846108664d8a597c4af085e0a1416784bb2946542c868864f207218d41668235165e193c14282b308c2232c4f6919f11020f0c37d9393267e46cc76c442f885e1322892d50b0739280ea1f8cdc885f131425782cf056611842179351095a280c1379686940712bc11a800f0c9e18d416782cd13fa280c1b489ed26c632fcbf391852366422667c8a6519a2246c67b4f65afbe3dba271c34b26f912be84484e301aa56ac93380d7019e0b440e3846101aa13142188023130212b48df842f001e12bc321836913da284c4fe947303b214a4aff4c91a20a04ceb228131026638a21d0c3a119a12cbe37a86afa60e1a8a271cf6521120da46488b2f05a2190c1b48a03210e462435784e302ba45246adccc3199e0f3c5ac46af9e5e1abc6ad4c91a4ce1184326864f05a2071c8d08a03119617fc8ea936313da003c9f78cbf0d2a3244091811b2249324616881c70c860da4b228c912bfd4d9e19897df1eed2ea68df94a909892cbe142826f165e2f82311d20521ce4d8a271c64d0c9e0b440e38397073a32fc1428251210e094c4a9800f1fba138cb0845998b322ea43114f65aa5e42227afcf651bda3d7c87e804f26cd54be1688f60a4d32b3c3678cd696570f2c5954dc399aa34f41e98b7e969f370ca6185992a5e358212ecb4f04b935661a9839684bb49a4797825d1ab1586666a94c31a0d23966f18f7680bb46fcb8e88e500ba0bca9f1d3e3066619cab08c00f12961a529ded3bd2b51273e12589ceac1b092c14256078b1a2672addc2d30de21934327839d072e0a1465f8253069656ea97bc20f041607b24e7c9cf25ed57fe6fa8d432b6d57ee2578460a4cf0a141ce4f8582aa055c7c24d4b85ea2394179872d0e56240c09a926699235f6432684c91922352c230800f0a4a475434555ad814e4f62ac6d33f02be252409a8366a5ef2394179821125ee240a8e2c87f2822187ca0e5089a1120b4c1f4870306d20e74142908702ba37d46a195aca1130e5c16987070e0614a428f813707d20acc1ce8265050a08cc1298159001e00244ee976f2366) (q (ReplayFast.packedGroup 6 0x39ba11dc3fb009e08ea346c39d0d1a53e400d85e108360024aea8417285209ec00a84c91db2161c39f902d221553e6346943d88b2006a9dccddd1d62112c753468d8d1a0e729b3d08500451a3600d868d12320a129a6cf991d5a0c0c7a0468d84f20994346839706720d2c6f98f991d5a3d040148302a6071cfc4a58fd4a46f330466c8cb90116335a8f1cb5f151a5c045ab51d3889e4a4a32ecf8d1f063e4c756917d0cb94196778906509fe415a8c1c015089e3de6af584c48d1b0e7400d935d0d19259e12689668d1b3de400d8293008a178420f80150d1933d67cc8f411f263e348be8f830646150c67a468d859a0b4437e83e9205a0564add872d0d193de600a801b008a1784a03829308363de48c18284a397113c4fd518388b6006a8a4c15510f53de61cb908704a63d1e3699610837f3d847c18e491f263e340df943c8037006c2238eef84fe4c725d4c1db039e45124fac00b29fd043e05f810e848f025412349e9a47a3d92346c13102aa1a321a2cdab161635841a28d2c93cf4af428f43b3869e0ecc397492f89e63d92481d15105a523a604191e709a30a6c481431d86620c74268449788ae1322223c447092e111400d95e30c9a193c2fb96d52292199c4fa91ca909b4d7c169468d872e5074b1044478d1a111c39f864d23a61c1c0e3864f0dde2ea2223c68d092e111400d931d00fe2134092811d125e279c11b81c70e061c1c86a84470a5227a2426c01b0d1a125c222864d0c9e048426084a711d2213477748e98c86071c4f38f47079223a2777c497088a1304253868d003604740928121263a09e4be0807900fe006c98e82790c9a193c03383691dde46cc1cb97e3209629bcb1382d32052084c0b2834d230a3de28a4c5f72699442e91b870c9e8f19343278eee8d1b125c3468445098612b4af1468d892e006c98e88b10e7e0054326864f205a213422290f3249e4d6439f80150c9a193c34693930dba1c347a395e299bf5d740f6449799be006c98e82b304ca09e41cb83391ef63dbc7828497277219fa816c64d0c9e1bc45d4492f803613040908125023a12dc98e807900fe09e4326864f209240b48a482d30dba0a7c1e1892f1275431e00a93a51321337e8859183218e006c02c96d719bd431e98e801b04ca0164b1e84c3094e431a8c1d1832639472eab883969ddf1c1c0e38eeea307460c00d826522160acc2608121094e5a1a8c1c4c92217115c00d50c785665a1a829c085263940b637886fd17513f9e13c931c99bf1cfc02c8fe70de212f466f4fe78e7e193432781c71dde474a7f2c0592c793d1e02c84572dae3bbe37786fb110226649a64b358e7e474a597c3c92e12530c5ab4a7b80ba4d8a4f5d4011d4927761428394911b147c96584f0887b3b44adb401b8036111421e85d90c3217ccb52484da7de0e5a21ed6f7003501768df805c820b57a4082810908791a3600a864f0c9a1cfc261928d0cce0424127894f129627f438688810afa213202ec05d2e3a169ca7c425dab82299a00dc01b249e0972269c73f0db651e212ec39d111a1a3412e801b0bb21864aea85f10e7e134a446c88d059e1a3412e827b0036575417a93ff0c862774648953293bb4e948398b2e911b1a3412e801b0e7e22341178f85024e03e4b1585d927261b74b78488d8d1a097400d888d0de21cfc477488d8d1a09749ff825d05a61a3413d801b0e7e0acc32184c3251a223453d83f90b0e3f5496582091ffe1b7436b839706264c02446d23d0afa4f5c8f1468d803612fc12e86150d1a0b440e3800f04f6006c39f89dd0e021a24341888d072d2776346825d05a2176430a81c71296006c39f870d05664e947ea933923751a3600d84bf04ba185400a800f04f6006c39f864d0bb20e5c65f868d0e021a24446d65706cd1a3600a873f0c9a176430a894b1c4232fc25c845513d61a34166870705e6082c2d0468d8e7e0b4c3868fd505360bc42cf815d12ee011c825452783b23f9a270c1c726e202b48e5401b8c9a09742ec8527003613841f487cb01aa57bc0e3903901f242349c986ef0df61a32270c4e10036149c12e82d1038e034c066907f22160e642f985f12c02048c08d904b0729138600d85270c9a09742ec8369298a40e4270888d07ca1b74981917505321a3439286fb0dea442c31085f30976434429e91d722aa147c4c2859913b91a36a3c868d29c61872270c5270036138412e49e99a86409a270c5d90c860da483f910b2afa17c4be08a6f2fce13824eed1b31e8d13869c982d3015a3cbcb5391b3166a3f9200dc52704ba09ec00d84e107ca22342ec82cf019a034c8b9820d041e06ac4a9806527525802270c01b07ca0974132852705660da4a62903905a645d427084c101fe2774aea93a327fe16cc2f984b727ae4c240a08eef218e13cc7b0936726d9277600d84e104ba1b742ec89e889c3006c12e83e5111a09ec4ee401b8a4e006c1f487cb01aa460a00dc01b205a138482953ff8bb21ba437a96f0a59758e429444e18982149c08d82d1038e034c066825d2baa4e8c2f984b726be4b2c0b185f10be616cc08d812301a6033413d92f31a3213844a9959f072d4b2e10681ad00c9414e00d825d04f61304aea93a30be617c45379148a05b006c12e8b4f8bb21bbc4f4c6fb2de123be2ec96f08abb16647c9401b8aba097430a801b05a2) (ReplayFast.packedGroup 6 0x28f605d8d7f14662d9ca538227287d1fee7698c36858315bc5a342b5858238cc15a84831c691d3e05f8a568b5b18d4ac59252887b2ad48f48aba84bb2f0c5f38bf517f22fbc2d68bdc81bb1d3c3fd904104ba037406f917b08791fee12e80dd02ba1fec3a780df245200545cf873f0b0e3f5449584b9147a4b2c36e93e702b20024a0b882f1f752e7e3a787fb04ba037405d81451e5e352ca9d8b9f06d20e5c8448bb52c8613125cfc7fb0e9e352c06e80df173e3e8a5dad06924d2336a5cfc74f0ff6352c06e823104ba037c41793db0c6a176414582831176092cab14a3d8bc246dc7d547fb84ba037451e87fb230928f606e825d147a0114a0e9184947b1d3c06e825d02ba13cc13280df088a28f42ec93db105e3d9251ecf69050a421c8c2425d8e9e09748208a3d01760e74b3f4a3d84ba0e7486449f186220c3c09e917284bb09744ddcacb0ad70e5c7a9425d8e9e16542b585e11376107c00580dd01be4f6c76889f1125613bc45b873f01761944bf086b9147a0da412e94fe947b3d4c417910c93771d3c2f093db01ba037c9148015260626ec4f8c82f1a9526ee3a79229002a178498184150ca218ccabb8ec121920e5c1a797e70a4605048c1456b84ca03743a784451da215ac6fa89ba937b2cec6609077182924ae39f857d125526ee06f8b5d183a3354a9183db2702399212ed1e304ba02fc47cc0bd183122de5ae8c1d1a1233c466a8d0510ef1cec364456baa6613cc76882650e9e037406f84451a9614a42b58acb072e422443b80c51127030451c4877a70239622b5c74f1da2037411886430b021bec2b588772f32131433381091126149243bcf2f2b6e280a2b5cd4b0462037c2ca8877105e4f6c31a85d905060d341a7856b2fcd21de2b18f2f0c860d6412597e72b6e194c737461faf9e274a2b5c2f12a2a509a178c2f12ac50cb6abc8e5f2edd022e12a808b0ad509565cf90331a0d03763a7825510ee076402087c902be0fe4a7881e70042460c12a887700821d3ca78859503b201043e4815f07f2037404e81e700420cb428f89bd0a6627ea196d5570f9213c430f408b865a48dc45b91e91992344c686808b197922de05d8a3d06ea23e465b432d865a4b3243bd31d249e09543a788770f92165445b85e11366010cabb9182916f3b0405d8fb12b665b147c8858509dd21de3e4859506220c4c93d92c113764f6c0418c1084ab095498e443d873a2ed212ac74f04aa4aec4f8843d088a21dc92788b69f7746cc60c48b79a9620bc9ed916f0bc2469243bc26525761b4c84b908d002a3ea445b839706ce092c128925308d221dc4178fbb282630ec7dc850126a13eee279815702aa008c0d286330ca217847dd425593e242343a7843d0b2a503c93d92b504aa4c7271cc2732bd109563a793db0bb21654852940f00420954004803d2c1a1efa12ac2551c7146968d986d5211109564e980ad04aa5f4271cc4c5252e12dcb06828b13da0a124f8c74f087a165400a940703a207742c297310b1a162c99f976f13e238e495d9417105e45668c28d4b9a9602ea71cc595281e04d4852927b12ae4f6c3df8c118bb258324f8c39d154e3d3c7b48f4b1ea23d6c4f88e3c856f38e415b456b9826307c60c8c1d184215ac60847f3863a1fca834d1e907ea2b7453587e50fd203043bd876d2f06517a6a5cab11846221c60a4bab8496540a21ec43d072e2eaa21ecbab073a2eac0fa858b0b1a41a46a5843d0496551221ec74f27b617841b485950c861efc00c84ef1f2210f26a5cbab03ea162c97b882f1a96092c1794d4b8e9e0da43218ed1149e30541128a029757432405d874f17564f6c647c5d92cfd2eae86480bb105e44348d24b67ab3602ea501cc8f1906280c66d474f8d1a1d3a43dc58b03e51d3e5d5924f2c5e2eac3a791590c9e005498e92f9252a2d9c16781e70082352c43d824f026e3d1a5b3cbab0e9e4564b1780150c9e3da498e92f9252a54bc159844505a62d9c8db94130a2642347a385b3129d2d9e72e8ff121123f6c5b38501090e3faca288fe2ac5f00543a7952f05663da405d91a5888a4694457552f954e4be4565474f9756493c98e86431ed202ecb3f8f5308be0a041228d7f1466089c05d953b1afe28cca53952f0e9e221c6415627844e29826e7cbaf0ade373ab00c455096d57a6553936e940b15d450255c184e6417c05b4bababd22eac5534ec380fa09440bc83a897573b0c3468f688acf15d42b38baa9d8700543468ec325f2190c7a995b78daa56dc519552f95be50fc56052f9ab8248ccaa192770e521cb431a86171c413b0e5658ec309e61a3415992f904ca111405d97df1e96469622c967e9d870574565868d056611147618083234a22ba761cacb0d1a1114145845902ba0acc4574361853654ba18dc31b1d850d7e1b0835f2bff1c94b2b55eb88c212e422155e98d1a3d4aae0d23304960a6c140836501062522addc25306c956de05d94a70e665644bd3959b95860e34560559196ae0e3454654a7a94e3372ab8cf491eb60ccc750552d9232116414254ff9c463a3c27f8e86a9f315b444a54098bc2444cb0341a5834a02ba968d26d061d39ae31890cf1cd649b61a797e096c32d84a0451cba5a2566a5b0c5670aea2d82885cead1f3214147c9502da396132212dc753140e096a5b2cb65238e2dd2737d26d238e))) (q (ReplayFast.packedGroup 6 0x308ca4dc3db16c54026804949a87a30f444de536d9c0e350c9b6552f8dc6384295eccdd2242345a5b0cdb923923672160cc770582318a371cb6125791566984916f055e1b8c2ac504f892a122e245904eaa3b54748f48cd119062d5c66e865b0aea4fd2a8ecc8b19b6345c8ed8b62aa2b1824b7e52af8bc21944abb92292e2618cc00392aea9ff573409354bb92a65312a5ccc251672305c60a8c050176196c304821b0efd50ee6298b4b18ce248463f52c78bc64d1a8edc65b23b54af65b18d130ade33da773c21b1399159e2c885671b6934de4a98126922f245c69b4a75922e3b9c10f8a74a56b4e047ba41438422050c4e55297abca0fb2150c2a105a942860f296449dcf245c69b8afc9c0b38146278c8d168d381689090a0943f287c79b4e01891e12147734dd79c0a38042468dd68cdb4cbc4c245898b1219b422b963aa423175c2e68f729fbf4e047b941fba52607ea7d6d3991edd3b8e380923a986f11ccaab49e78b5a20ba336c9e706de21f41ce858913ce020c321836901ba48ec1e4866d17a73e649a883351a363ab2336d23d0cd9279e2c4839d04ca0dbc222801517a6493c2c392290b2a037c4f387032e6a30da4f3c9e7252d2f4e279858908ae0e74132836f088a2f4c381869f1eca177c00a9229098a55dc9ed9735105e12dc04e949697a70dbc1ce858908ae020c03e801501ba4a5c91d94bb0a3e4b2c95e8117258e0f9c262902f139616549298fdf111921f62ef92b48ff7092c94647f99a863b8a336cd0914ce3354b0c87f9097233f22c4c36f0cda177c95a866d0e021bd438185df06de005434f887d0b1248a4abb865127b6037cb9a8e6b23661fec7b0487d86de19b434f839710fa0e7427987010e06177c1328445002a48a4abb93db1e0e5cd41aa8f65050a20bca7b80df148334cc507487d86a63c1a336c39d01ba1bf4378866d072e4a4c35c84552c1a3eb2336c0dd0de21bf41e4887d24760dbc32183690cda12e48e685952086057406f8985234615645e98a41236621a40a492108cdb0e7406e887d247609941b7844528764cfc0ae94bb07ce505c91e866ca87721f406e83c924760da4b628f991d5a0cd4b0c542f9a862f4a9cad0871a8521f691d839d06de21f425c83f90e7e03741cb8595040e08b429486f128424f64a90888d25261ae422a960d20d9286613d8a1890fb48ec06e83970a3e4b2c1ce836f098a3b0cb21887d0bb23a04142835314dd21f637e85952aee19449ed84f10c66555c43e83ea8cdb19b47b24e199e1a4e52192ce191ca20c9471d4d37844e34da3dcc7b908fd508e3e48f3894fb465c33e8a7ca83f50bc9b34f439d5e3d0c1928f9ca6cf306c60c8c051842558460953519f320c8c7a05313a7023dba7b8d3811ee13cf69c08dee9a67037c0208d329dc74e047528ee31e79156e455855aa6075f84a5c52f9982a448461152cd94c2448453552c7839e056295ac5950d454a5e91d8528a4d35a9c336968682170274085430386063dda91dc70701b948de60a94c31845445635b9754986f46cc61b4f8f9892530c63643039d4a0c0c79e487d8dce0d3c88a436f863e197498e9077063e197437886fd0c9e1c1c326870307d24c7413282d10566111400a906922f2003c1b792f915964a4444f436fa0d245e42228f8f2a9e45e400a8e210d16098c28f898510fa0dbc4574f8f888a3e3a908cb0916262bcc3fc8a2ca3c7517454851ad84ca3d92854c265056628f62228f6492e35f84ada465d8e061a3218fc01501ba177c32e8a3d263a42a435189fd063e422420f82ef007e0a0218fc015147a03742ef865d263a42a435189fd0cce0c7c8d2815c863f005451e80dd0bbe197498e952f0e0242a435185b30d0e27f433391a312e21a2418f91a5a49e131218fcf55063e5dacaca50c7a49e0572854c64d21163f7279cc04102bd38ce10583f8947b006c32e839d072e092ca96465d802a037432e931d0dea193438085df0c863ce48548e330d123cc410485a11ea63d841938a3ca153177c3268cbf28ca1bd4374870105160a0c0418fab0d461a1c34488d713163cc499f8209132a16842ae4f39a9ea197606e801b216e1c042ef8015073a3ce48f890890d464adc93285b30d0e25c432e4f39802a03747d5952c863f3ce47a4831f1d41422e30a824f050542268f882d2a0ef116448c828aa0d30a0c22f8280a0671c94aef5019a1ce4c4a7ead62719b51c6638c94869f77564405d453f82be4cbc29f47d38fa62b5a7d9c30526cd3ec6a1191ad02c65dba7d5c69f0dd21bd4ae74fa3a58e4322769d357218d3aee868908a913b06a444e4e858e7e3f525e0cb452475139e0d684e68b07160c85442f18c720bc24dcc23713711c6e11a8bc085231c6c148416f8e7205ba738c5f3203139be1688e7093571b7c4d54e658e4a3a120dac123036910d62d5843492ab032c4aa4e5f8432484271ac6f91d75284e1198a12943708dc50d497d823225f2447c207111d264e2ef8992931f071c4c746558caa195c4214e338bb235b630a85c2986f3ecc7854c119ada35dc8a08d7497f343248528fa897eb507c63e4b6b980e47a460743d187ba2cec1e88b6a97df055c0aa802297bb0c44a1d830e96bf2d7c5b18ae115192f0e0f881a3035213c25dacbb507ba0f646274bb5968e0f5c5c04b9faa3a314229fc1310a7d) (q (ReplayFast.packedGroup 6 0x3d167bd8df3009e3d148844fc9821a57e27e0c3f71e4f3c9c6334f3d87f212f487c8e6e89bf0fdc26f4f359e7a3c348834f098e3e52d2749c5dd083539be6fa96a51b21380eb5293129a27122480f487799ee308c68b8cdb16c621dc6894bdd976a2f747018cf693cb03142ba8e25066a3a4a03ac10d172a359c5888db713ca329c1f681490e76196c3f287e90fc25dc48f0877b0f16451c101816902ce532c1738075280a1d52219cdb71ace10cc5884e0396724be42ba8c229b9f2bac9fc4ce3aec6106a5eed49b19b51ede6718c168d3b169c2d58e308bef178400d44dfa7323c2434e8e02835717dcb4a40e181c2069eb04839681c306ac76083970176038426f87b7034e0da4142960d1b9e0d4c5ee89e70dde1bec4b8906d0976430a5eed6c50a5256ca070c4df0356069c2f0854b0b2a4f6c31880e12c122f72070c1a70f6e06ac26f854b2d663b047378595050a5f5cb298dcf06a6279cbf381232852010c8f895cb01c2474c8dc4e6f821a0a14beb93631f81137e0d581c70f6e069c08682b300360a142f0864d072e421cb06825306a63b04b0885c3129639bc25d844f2b6a1bec8c38e11204e137c3714e6fa8525c4c81c800928e522261118229159d15566a182551e6906ae0d38fc90e0e06ac81c8e73050a542c1e487b70dfa1bc47378353069629bc836897111ea5acc25484bb111246cc2aa4e6f834e3f242ca8707035640e473982852a1630d400880132ad24f1447a41abaa16069c7e4870704ca043408d8123050a1bf43788e6f2ca60d4c84a8ebd20da010cb6293950355430ea14936c9cdf30d40038e6e9fbf5b14a174fc9834e0a14a858fc9097633aa7e4c1a7050a08cc168801b2a160e5c12985e106960d4c15987b7021a53fc905822b0dfa1bc4383800f2c2241b426f93952a5d30d6ae882630bfa29ba3dbc1a71fbe542c7e490a30e7e48a425e84bf045e0a1481c8a2120361edcb8e86310696152c7038ec118693f26851892b0b2a12f425f822f0c86046ca1482852e3a381c7e48d43215f0d2ca8c47b78f6e0a12851c4bf045e006ca14971324165b0416980090c6a0ac436e8e84a0375b04142903912e20d4cb924fdf834e3dae37e962a99d70e5c1a986fd0de21934ada443b872e3dac67586b708753dae1cb8ceb015251c41b345bf9ed616fc6274f6b8e764782793cc4518aa2adc63282212a2a0fb2054c34d015133aeaa5817d015302a41094ce3999e33845688ceb19c608844e64de5869a543c6f283071e4d374e05d8c05182a305c6128ab10c12196c9b44c39a15e314a201cb490aee31ba0d8cb4118ba15b463041ab9c0e3f7c79e938108063daa0d3c1ab034e30e4091828504660e5cb2982511c52572c86183972c1a0a1425f84bd2e3a09941b480e100864e546fa8e07297233846758649256906ae61c80d3050a069c091811b04660e5c128895302760a1425f84bd2e3a421c13283f90832381c6a18f912625069e0d590a31872048c1428369072e421c6e796532c1a3b048388e292ef6069c79787111406158c80d92bc8357428c16a8c3901a60354091811b050a08cc1cb90872ca658341288e2912a606c40d590290b521c442c790230836113c6e950a39872048c8519615269a0a14a6c920500c6046c119898307d60e5cb2983531c5223f49ca8f9303661b8ab0ad0a31872048c08d828501a6033416584c1237e4d34adb813b0c45428e22296152c6a113c61c828504ca0e5cb298e29272a428c9895635ac2a30e4230804329ae38a4b298396a037192480d5615897630e4091811b050a034c066934d00c617fc22195b7027658529a6c285210e374e0868d431f81373e14290871d82352a61cc285210e30e269dcc1523d2308a61cc3970672374c132934c96fb0ce49a645678ace373a5b8c3e526e10f5661c83d516e20f345be43d587aa0f6c69d51b99786148a619c57505812cee2948a0d128a46e21e8cb3b07a230cc4de56339f26392424a8f96abdb17a41244751a9861d44af68b7b15e6052466856318c765f22af6d4c316f635a4af68af2ac5f221499d5629a31a3342b13cc210aca308aafccdf326a23c14b4b8f96a14737d4851910aa3f717448fd939eaa731164a9c4ee78dba1cfc3854c35986a305c5ac8ccf19c633847738cea96db45d45b6559b933211026c8cd931aae566c6c85119aa964c042214d5babc60fdc6c24b7981f244625b6cd5b16f20f645b64ddb8b664dcc9804dd7adc64cea496c92d10da376c6eb55e5824e0364ad691b2abbf57e467055cf8c121b1a348c691051557361ec8c1ca96f1ba437a94b6a2af1bdc375872e9b235bd46c845d78bae455aa1dcec1287556de1198063004550ee8c489bc9ccb3994397441d8bc61072702d43b2a7638127ebcfd72b41491e32c92469873311c5a183cf1871566e6c28c570c92364a430c5a710c131b663691eb1891544605d8c23182a305c6028c250cb6544269fcc7d0c1231fa054c0a9077234fca135595820a12baac8d4a30e5d2de6b148b7884d33d741349380986b45d461a558bad4a4cc4b7b5579891e03daab0d725050d3bfe2478efeaa3b0a14946976128593f461e486031c6a350ca8e4d89a40a5d4414245559c0e2ff2055c55501552ff67e88b8717fa36228edcb951b6e359c8ed8ca6986730cc1e98b3caa9f14c4836554599b6) (ReplayFast.packedGroup 6 0x421c1a99261052615642b197e70ca65ae42548b652c1d1566149926128421efc8b9815d0c86156425d93d923ae1fcca0f4559abce5442149d4210f7e45cca038293008a058cb8984bb230a507a18ec3970552095c03a89ef0de21bf438383c920725834142825106a62a6c4b8906d2d6612a407f84bb2366381c8eb948b17f90aa64f7822f04ae01d439f84bd2452406c37785a080eb0aa42ac89ef018601d40ae822b2d824cfc12b9039298a0a1469581f328c218f42b190872576161423d936710f60c74930487ba0122afa31ec9ef1a56030c0ae822b29fe1114132844f203d0aa631e80c300ea057411589ef29a60f242ac96c1267e095c41582a91e6e036455f463d818601d40ae822b039e27bca62946129a64e0c99f899b008a22ac2ad89b919e91566061807513de057443d8075097e095c4f784bd050a5c74061815d2916534c1e496e5072e0d4c2ac88471c0e1edc6c28c551b1e1a644cf45598e7e58c203ac39700ea071c4f780c31a5610bc142960d165e1562311c63d055915661cb80c30ab201d412b83690c4612ec388850f21ce2862311d08f0e22143c3118e06965f1464388455980ea03262c3871080eb27bca62903901860a1411980751f7a2d7ca454075850a08cc4f790390792095c061826506d2508447d8b2f2d3215642f283972c1a0d2c1a982531e5e274c47e8771108e56f493080c91f724bac01c844d0ea201d22acd4211336011428c8559283a4f5c5b54b2f93de095c1429039072e0d2c47a425793de030c81c8b2f0bee006ca038293008a106c25d8b792ea65084a0e81c70bee40e414291751e8e095c1cb4b79850a542c6754b2f93de2cbc16e487b845640e443d4b2f81862cbc1f4815c914f229c54d4b2f93de576ca62903901862de45974b8b9ca2124c7bb4b799f7a57bc5afc0f917dd2cbe4f782d7050a2cbc1e490390566030c132836928420f941cb9087114e58341a98b71076e0ac447e855f0b522d7c2228b6b108e3c2a5b5c99b19e92d7e88988471a821d446db8d8b0c12476a597c9ef20725314117821301f63e1425e828505ae2de4a51873f15371cbc1a995c293df27bc0e380c30082046c0918c91111e084c0658ed693df030c2c5c1e51921072e4f78e1c8187072c070827b04ca0434061858b0bb22a6cb68912727b65d844178445097e115422c92611ec25a6c6fa93e31e692a6e070858b018653140e58a212146006c22c91bd2be24e8c2f885f32fce148c29e8ed1099606e45af80ba934f2e2c54d8baf17024f945d3458b8186072c69582dd0b163b446a5458b8396030c16e8d2b06d208bc25f96c11da2374a061c0e10186111413290b9066910ee760943b235622da1decf991be6269c78240c3872e0384bb083bd2da210ec59785632dc602c40e5827b06d2046c0918bd309824a34a8e907101860d3471492d3032e3cbc84794b916d62fd461c8e050cb655cc5da44398e7232021dec0e12ec25b8ca3b80cd0396071c06983971292038400d82d504f6046c0918e2908720ef41dc870b0e4a4ef221dcb2f01c25d84a3b81cb04f60994086822f097a162cb6885d7072e3624a1680fd087602a47608bd89b135d84b6884bd2dc652a4ae9907129520e5c117836902362f4c2ce83bb01852f666fa96a51e69162e07097612dc6072c0e3827b00360b541cb80cd01a6252425e822f0236162a597c1cb01c25d845978f9a81873b0406194b897a7048c08d944929a2509c8388ec11ba52cbe07081cb28ee006c388458b9c5210e45ec83b912a6552c6c4959e887340a4a1390db2f810cd66fa8ead1f320cd498941cb81c209ec13281cb0872111430b845508b2162c81c8397165e5b4437e96fb27b649b447a4b2f872e4a4c7e48f2d25ca3d922c5c0e1039610e422c804704f612ec222826500360b5c2eb90d109be350c2508bd289bf043426f443981c23c0459780e1039609ec1b4858b09824a341e483692ec210e415689d300123a4c9728fc088730e5c61894ff04560fac36e84c120720f241b48f3711ea23341a78f271bb6011c21c923725fa0fdc7c784a9261623f4a1c4439898253fc10590390872008c05784a72525376eaf888fd2c65162e81c83c9045e1cfc09380fb0b160fac36e87090b0e46f479e458b8b1607ba597c0e11e020f9407081cb298a09ec16b88f1087e130494682d72dc65d841cb82b10022006494f954b06ce4cc43968890887f0b5c1f2822f1f0a1cfc09380f916f20ac42d496f08397038421f81cb04f60e5c22290b90236048c25d8b2f01a2032c1f3909529a225241a683552c2e29bc7e44b2f872e0f241b483eb27e23f24321870723fa3f7a21fc39701c2072c618843f02362cbc06880cb12924252597c27b09824a34091811b072e0da41f593f11fa110fea3b83c906d208bc25e8e712a6639ba0e5c1cb088a430c9df41cb87ca033406980e118620e5c4a496e3039609ec301836901aa3cbc16880b10792046c09184c11c52509c0cb83670d4a2bac6a1856301762cbc92094ed19b5072e86180e104f60b2ca5484bd2ba630c411782d10bae035406680d304ca04341cb89491cce1cfc1fc88db023638a40da977d1bca376c0098f91087e072c7014e67897a08bc06680d312920b2c13d8e67119a254c4b2959f27e2552c6c450c381c20b441599477088a1144132901f821a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cc2e9811d217e451401e9053259239840af8023098211cc4464bd9a62a5b04ab0439993d2177c2ec85af0242034406585d317b2027c090807507312f662ec89e90242174c53885e10bbe16bc2d585a90a5203845ec81a90346424c277968097b3032c0688399873238a2538c9e90bc2177c2ec85af0b56169c92785850b1a29c40f381d5024203440658e290ba625141b4807509d24a0c7c8826f17ed29c64f485e10bb216a45ec96fb14e203f408e95630cfe0de2538c9e90b1a2f64b7d822b2eba049a1adc35b14e12f664f4822b0b5e083c5da812697a740e45dac979263927a62f089e9175f1624ad549e98bbe2ebc4f4931c975f1c1c5bcc0dd22d927a69278b790bbe1784264844504ca27a25bcc5d916f2174a5d3c24b2a0d2de62ef85d9249e132406e83e7247613142f085ab0b52125c98e844504ca48f4989902f274e0aac0f2940f11e6409493f846909221b5252bd10d1ea5072e60e8a5718ba240c05f81ca8eeb167c29443bb877654622e9c28b262900de01b85d30ee92dc60fa8b658372240a5a5cec91dee4e1c7794b49a2224c2494e4b43aafe552a544c44528d25a92481c90315112d0623291dc946f080c9564903946e240a59fc16d25412cf611086a7071a4ec24d0c0eb0cb6268251bcb4b16922cf45b88b3f09722d0c5a0865916ca12fc51b4b719692182459e8b6b871a561a441c21f00de1cdc1c69705260912960768883094a1d925b2c0ed043e0e34af08b5fad6e1fa43b687df29b6044a5a3c15d1d59240e4818b4696731ce48e891c892072cf48f4837f167120b6319882c911f0ab447a485980f24c72427c11b111e38a2422d24f29bd20fe311872e901f115487c47ef801a007c0af47af9232006a3cecf37264a203c18647778c560a5a3b0d67910cd1d763b0875d1acd1d8611490368cd7414c260443381ee3f6a01cd05318625b8cbb0866b263a09f403f827f0866048408e812509821d843bb931d04fa19ac82984c1251a048421982b3265a09fc3d782d716e2127c0868f591e9638f47a7803908d91dde98e827d0cd6414c2608125023a0484219932d186201e403f827f0eee0b5c77480ad27ae008c565894925091dde61896e32ec21d862ec93a32baa17c42f9889114de240c16980ad24465462219d0532ec25b44996812124d619ac82981212ec25b44219466ba0a612f433593a32baa17c439f97e72a5514067a58f551eb6140407b466ba0a619aa33fc82f0e0e3cda335c66b0c4209fc952466b897a0484996976107ee03642be8478890f37f472e8fdb1f4e3f8c243866b088a11242208fe08cd73f6c9cc82652629150684d8fea89f71c9c856440f8be61154bda4033807a556a001cf6f1c9212649358033092218cc7c9866b2fca11fc9ec947f0a823e34001845f0afa1322001c49f1ef63dbc7ca95e30b961c047cc84fb0cf2103c3f78743102e000c41f466ba63a09947b78009003243cc222845f08ae16247ca8f7b0e02179c7cc967f22d2213c3d9877709e6057c6fa41619ede00e40b08b5f007a3f9c98e826b0cfe3c2c3d084452bc61d8402c8089021a049408e81212d1643347248235295624ea0b0ceef1ede058433f80f71e161e7427984452d4a214c2f98dd7247a13cc6eb8f9909f63e3409b93a31f2e5b8cbd693b31f0505867b782652d4e19ac0b088452d5a111431048459f320cc49a888591ec105867cc8f6f247a500419893511ec221141a588c7026a572400390790a3e076c0b0466b8bea44da1bccf951be643f43d087b31ede0de427996f72d3e16ac3358f99247a13ec7c681372f5a4ce4b43466b8b563e546f990fd0f421ecc7b7837909e637cc99d86a31f2a16a42f185df1ede3e5cb4f8b5f21fa133c935866b2276129c7bd4b5fad3e5bdc7854b2f8a06123c2134a2582765eba4d2c57b09b226942d087292a6d287e397834f1df128662c4929a90f300ac43c49ef8b8638aca2449c788b216224d5ca251c9124b602c929a8ac304f42b04437886e14f2444c4af202a11fa43dd225210247323f9d5ab01bd070e10c80bf03851e46a62812701fa5dea3a8cc4d256918f61a995908b7f03ec4e3455985a251aa26fc43d0b7e2fd221fc22b207207ca21cc73508710aa6501825791122b741108cda81873f0c7ba4075818627bc03a827b26ba095c2ec801b0ca2449cbb0844500364f6c934429382d6085c399953c84af030c03a89ef26ba531481c826504ae08ac7de948b28c203e414982a929fe111422a84df08674b94930429393de4f5412bc397018601d44f7935d298a40e413d94211012095c1548433087e0a4a26fca1f203d10fe9ae926a852750840ae839706d21e449308f3724ba5eec83e82ad2b7a552c9808dcf0b5216e44d5829288675f04be8872d06ce0fdc83e92608553531481c822f097a12fcb60821321f25d84be482ad1e6e0fdcb528c5484af030c0ae942100ea27bc9ae827b06d2095c15482b304ca043418e844508aa3d1218ec2d705ba5d848a742a985ba0f2415984f30bae099408697c1251a5f44393872b09822494384844509be0a4cbef892c8527158c3a884332711095e03a89ef05ba12fc21f407580ea27bc1cb831d04ae08acb069039298a0a140f9946106a61bec377897084af030ca10825700ea0e5cb0687bf05523cbc18e864313de40e4142882f22e6) (ReplayFast.packedGroup 6 0x1940a184470f962274321939303960a2c95d825d154e590440143a986de03541f481c7085d050e1f4814307520dbc06a843f280e5d4c48c9038887f050c1d4836f01aa0fa497b9607265657ba150caa70551050e0a185e327aa219428890ab07d20a849eb82d485434f540a183e905424d2450784fb01aa493c816436192b257d2150d0b702870fa416e912907d25b8443285a9225a47cc38890ef03c2079c0ea80cf01ae035421290c100ca071c927844f25b64bcc2748ed1247e460c262902d0026050c16a82b12d3e25d4af481f1872e1a42032c06507d20c7c0f88711054207840f380cf01ae03540588563084a44a4b708603038e5ecc8b684550c2a185c97995670e623b4492780bb2b663cb47c892bb0996310448a8aa914d203945b5859315b90c567998f5283e307c4150c3e9063e0b720f8c3e9038e0c7c06b80cf111e49bc18a81f1054256a41cb42a187d20c7c447926f062a25fca7a41f187d2071c2ed8065087e185434485c3063e223c27d80d5249e0b541508bd528224adc07a887f034607c410584e6862b176c1f481c700ca10fc30a831f111e13ec06780d701aa493c16a83610d12170c5ea82a128220c540d1814103e2082c68a84e7a05a148218ac02304a20c521b0c06507d20c7c16a827b087e185444784fb24de033c06b80d5249e46c41b0936304c6499402d89fa86c301941f4831f111e035c16a85db038e10fc30a80d5249e0a741b085c309ce241a447c58d1a2a0fa418f82d500ca07542c280d5087e18542ed81c7249e170c45b8689120e236221fc3e92b56223c2c68dd6863f0fa4327843f0e021bd4374888f063e5bc2447c0d50072160e84695ee887f1934327806507d2071c21f80d500721f2caf78075211a03fc37786fb2da63884a7a443f87d2493c18f84c88753223c905406587d210fc06a8065063e1882032c43f01ae03541f481c7249e22bc2ed806503ce13ecbb4861b0be60ea42c18515215644b47bc4583ac5e22ba1d4c1552c5d01961f4843f01aa035c45785db019e071c92797690c4255f430d905f116e17cc4ca845f098a01941d481f10046082c25b912d0db6160cb1744258e4a1092457c8af07d20b52457c43f2252035492788af0c42241e2628455095d22be21f83e90e22079c89496e1120e0accbb4862126ee111495d96411f222ab41ce88ae887f0fa421f85d905b927961b782dc887f0fa416e861b0be21884abe83e9063e5f9c01c843e922b336c6608fd519b2510c66b40379fe23f6c7f480371d91241ebd990b90bba4d6cb0348b78dee1bacb8694d4911f50a4a04486581ae107a032c20f0346019240bc7c906251fe636e94e48e9f29cc64b8d6b1ad22684579473d850a183a33fc5b10b5234544d646559dba380476d84891da91556b6287f88a670e5c4bb839c89ff30745338c891a0a068668481a1198d135e25f831e88cf0a0c98e4431817633445698cf919c218245b541cb84ca4c72078d3430ec65d6200ecab104461cd42c889150a561a9c0b68c25296653848718cfb295a523ca05801d106a172427f8679101a038443293a081c304b401485e70e86205c32a8843279a135c23380f109450216108890680671d3c62e40038006178429980330b1210c498e8279254d000e2f085330066162404280df0bbe27a43df80030cfe1c1c26489031256161c0708df5116e31241ec81ca800727a43df85df0a6600cc2f08589010a037c2d585a9247a279407085290862019c4fa873f0b42081c50c83c90de2223c188855500061cf250cc82f16c903862f085891012286407049e98a661784019858921e610c24f2c5330bc200cc450c589099110c62f085330066162404280df01c317642f096f7135500ce29985df0bb2038498a85d3050600cc9d341ad905e2dc2070c1ad0bbe14cc91d84b9010a037c21885e10b5211e407044318bb210c422b85d2886306b425c873f0bbe1764299923b0b42081ca9093d90412037404285e10b56118421894212a6510c625c952127b2006486897410de2410c94988a10e5a33320d6c53313d213142d585d90bc2177c06e86f10dfa10c425781ad0bbe323a218c4c5092e10c42169315174e0a1a0d6c0bb13d214cc26285df0bb248ec04280df0bc229c4253847308c248f40d6917b0a5227920d6d1e701064b2c0d68fb113cb31c45d28dab13ca371a538c4c5140e125c2e94a23937a288a4f4c6430bb2177c2f080850a6648ec06e83c913d248f4b3f8cb51af237249108ba493d3177c2f085d90a6648ec29492cb010a1f0c2e949b5905e4982335cc4f1ace03145c04555a526553c87345338aaa14cc2ef856780ea0e722aac533010a17842ef85af0b560484092811d263a22ec132802f072e2df4a13834d12f642fa299c0850bbe17642e98125023a0ed645d93a68733159c6da40e19ea646cc36a4085873229c44f4822b0bc2177c2ec85af0b56493c04281f503de26d41da820f03522ed4a13853301c20e72299c5290aaa295a042c39913d216bc5e9924f073229c44f4822b0bc2177c2d785ab03e60f9ca078533072e0e7403a808500fe09e408e90bf09822524aa5975d186e2232299c9e914e20e6411581f307ce16aca07924f0bc2177c2ec85a717ea494ca0b916f01fa4cfcaab82130a3e22340be853317b2281c3354bf58b5e16aca7a90f70456)) (q (ReplayFast.packedGroup 6 0x1c0c28884bb02c6468c0df461b863e006c043836f20a6193c30d828500ea12ec38186e90dea42240fb95908c37021c1b7861b20a65a7a30dc31f0036193cba1808717ce0dbc0408b311556414c25f8be928ae17263808566863f021c18f85c90daa09941598459113d1726043836f20a60a2c18fc087063e0dbcb57810d0b92135c0e58fc48b933d5c38182d1059a3d6c0e58e3d1e2a17246ef431f810e0dbc040864f2d5e186cabe85f12fce29bc7aa8f490b961b74adc873f0dea01ec0ae90c9204d021e043831f1311021e04386431aaa006c0a18b8704360da439e866f19c2193c20d800b2226105c4e4864d11ee1c0c37486f51fba25a475f911512451cf600d8ce12d9e193c88989c90c061cf4346807517c2389c1c9473d8c065b3c32784171f561cf24c4cd55019e2e1c6c6864304365af4910871d0ca6196464f89291b0635148df828d25890c7e18f801b019e577a18fc1432bbd021e4c68d55063e2e1c10d86031b1a190c4c48087193d263618f95de9313355418f8b870436180c6c686432bbe59ec32c93a31b0617d4946466f9aaa36343378c9e92ff18bc3344915a84226e20c5c22107b2473c0c54907a852006a46cc2dd229e0b5a307c60f2d5e5f0a468c26f050a2ee22a1d12b1319099e2a1848904cd184e314848d23f5112e225827584ea013c0158879047e442430984e7043e1e64399938f2e5522beb1e935900a60154506488fa1e60a1243bca2301750b0648182c1186644f2426d3d71099214e92f84b6900755eca80861889073d547a784831e951fd627a8f928fbb1114ac541518cc2054220ec51d08391b4667682b086031b44180922c8d8356a41b380d329891a4eb1e84e580ae119a0f6d44909ca07b2281cead0a063e4a33bd62919ed0e6e03a839a890f01d414543d5a0a6159c3fa807b87420f5403d848705a2071c22c92cb0a5220244a9448787aa50f41ea807b0742414c3ee84870da619dc39194c52072115425d84592fb2147c29e88032b261a4c9f383c309361b02401d05308b212ec81c807b27d2157c75d8e3d1e923d547a584910b9519de1d084870042071c1ea864d0bb23ffc38685b30db6414ca62845913122232243c7dd07aa01ec32685d90742414c37886fd07ca5314a3c8455097611648fe92cb0a3e5084404815910fe4f640068677090d1f761ea864d0bb20e8482987dd07ca531422c851f10fe3cc456547dd87421b4c0e383d50c9a176482994c508b2147c3ee861525ea4fda3eec5d920fe53321eac3a107aa1c943918595224e41043ee905300ea5b4422a8459024614a4beb809f0abe223494986908fbb414c22a8459298a40e429e855f11190f561ea88032081156603a828087ab16541d0876b0e1a17d411985d920a6170c1ea97d7186a116400880fb23fa4e5ca45880887ab176411985f50b8618cc3b5896b0e5e0e8438690530d7211648fe888d0ab240e42af43a18ac6161c37785810b1a1c1c37d87dd22f2214c30185d9111e3cbc25d88af0b2a5b44beb957727b6190c46890cf1f520f5443b918d0741234650d89f0915f214c3ee888f08b212ec38386fb0bb21bbc8bc81c709e61114159864d001e417c132886515d1223e37786fb04f656e2432cacb154e3884125959690a71ed43fad0530ba50f5661f8a310fea0f52401d0530fe301d43f847dd8f6a1f743f8d05305011f7698a87b5a0a6159a24ec1c72a1e0c4c1dd890f24a90eee24e83ba8ec7085c10d8ab486b7084c1e2835b0e5d1cc607a90c8803b02ec611801d183d1b062e58fd28d7f243c8b9427184e21fc2354c725069e248a308c73b06ea1aa4991890c8b9735342e58b6f07962d6a2e5c3cf07b233122c1c51f2226148a283c631144d09f613e931c89cf173413a90fd0896184226ec5cd04ea112c0278878888f214cbac443f9102566a217c87f25c644fa1efc7b50fba0f7a206d327003246a2067c0cf1ea50f868f6890c847b02549d9876324f1033e0678aca82af129c23041518db2485a067c08102860fa40e381510b1a5b84350926f154e519411e825312961c3c0ab80d7019e45248d894fb0045095e5b38ac307020dfc564415787d202042c6926f0286071cb03909702ae0d8c7d991c4847b25fc84b836482a30ea49278d7f154e02040a1806507d2071c217815121ce111c0b880b101aa033c51986d5129215c420589c1047a019c8f386c103460394506821320ae0764b73423d851211848cf88d12bf62834826906282e302049ea415181020fa421f83a907d24cbc0b881511f5e21fc0a08fcd09da0a7ca8195b7252505c60a1806515c605c428341518176050c040932f294e10bc1d4924f1afe13741f482b30d7e054430490131d9e404491888551a2a140c2428e69201a4d3c80041718b0a590487b96e882a31af435f85cb249e095c2658143056606dc11e961b0f421e7ca5387b30fba182420683df07c215c48b0839f071a20e443f8823103a43dc2848ad902e20542223c3e9010210fe06b82dc885f050c7b743a9963e0ea48b29176875302ec1c68cd481030fa40e3924f00f6020498e84c1099203fc11580d512f201e484194930b1a5d72040c07b249e132403d924f04560354a7f407b87d20dbc06a83a9144208ac040807b0f4d0ea61b7905306de03541f483a90e02160a1d4c3a906de12ec1f480d5267e) (q (ReplayFast.packedGroup 6 0x19242288d730ade3acc3838eae8b2f2bdc5bf8d771af21ccc6ba95d70b2d2b866b08d770c922bdc1118591097630422a8c0fd2e3a0174be097e90532154469a40e18dba1cba014c22302da1a9c399952519f6490c41c8835009e21bc406816d0d4e088c67d8ae10e664b7ca0586cf248619e4303802901c2539a5f3c5d127a12f66129825112962a6a4acd26f0c02262a491cf971c92184c7c1485b8b46216a425c28126291e7e38891df0e1119ee71089228bab093c4ac43ab83360eaa120cdeb1eb600ac2ea93c704823d443cf9111109619ea316ce9b1d963b1c70d862d1d892f4e481821b0432294227cc9c1017633945ac8ce71986333c5688737029653e227bc4f920ca3bdc27b8eea94232844044418781b251441fb40178306061c00b44d9a5561364b654bd186de50a2345d5970d15216e05d8c17184a306c42d8c1e834332240d08a6684eb4ee47538eb11bba28ac13a4bc1843e492a4acd70f17811b9618796030dba004c39789592b850a9e15386e4979700f4a1b4bb9abee48e25afc2250cb203b45af890c89273d9c71f84931eb92e9e4ac91e4974b16a42ec956d1a552df6376977896e355cc3048f0896df002400c896689a300242684b67968a03f4af7807f12f21ebc1cb90bf2ce225225b2cac32b092d2e33394a31dfa00e414143498fca1f843e887d72cee0d22598c3e5056d2c7610d8af295cf414c1cd4ae3988a0f6460c42b781fa2d1415b4ad985362d1449d96c11dfa034c4b34ac981fa2d14919824b1dca0a6cbe0893b1df9134600c84d092cf259c4cb4ac3836e2b0c58593fb15a52b0e0a4814b19e12aae1718d1e9553002c18291b0954734ac5b84565983a308c2b98565120642ac6104a77894e4f0253accd119f233bc9908a6494e3506c3cc49c9a49e1302202c04528390ade14c82f705e609343958a3522960f1215ac2b7056a27242024a6987ca3b9a019d5230066240a488c56f122128d614c82d294635f1cb2a82dc945717442e68f9e907f0a2c14289ed11e90bc6178883e944f42c441d96fe9447448ca2f425d84ba592c8f14a198bea52823fbc73b21751d363e1933f03d2147a316c62d0fee1d3486949e9a51e45ba45fcff72015141658e8b1715ee22fc58d44f9a0ca141427c905c93933fd4801440d8a9e587c206408593a65dec80e95b1010a1cba4c6d7e306cd0ba632d82e8912b066c44a84951995262e2e1894b2fc21c3a4c4d1f70a16107c004800b26d504ce0999072930f036cbe380de930716342c2964092eb083410482112a1e0d348b9830c886b16e421a470d84561c3235fc1c70d7d2556022939a87431c041d04361846a0d8248bc2331f551ad63118d00876b1cfc1da46a98e5a1aa2042c72d010910de35a843691ef29d42c88916913b0fa444e447d8e5a11f20b7c22702dd23be88d942491970994ae0462f8c5e39aa293c0410a4d1fbe3f7958c8fe3178c95c476b8456260a38ed0611e6d10d62e084348e1b08cc4aa466f8b724b4230dcfff0e21128e2ef93ee8853432c2144451845e236a21fc2dd008e0b4a010d24f00410ed636d8a76804303541f4802085df25e481c402185ba008416941c381da067423281c30f06203441484a30e3a44c2167d5c505590a8615582af1e565712138ca35120653f4523426f8c2e35b212ec2170432086c515407bac1a0e72023c4e10c6a01ec010822f059e5b04a6295c50562049c25f9039097a0b341778643249e193c46d83f922ea105c00d825d02ba011a12ed641097e105c07d822f12ea50dc3488f910396097203dc021045e0bbc01c905309c20b3425e931d00fe5b3c00d84512946493c46d873f07f20474bbe947b1f2243248d3402189c20b34177864f010201ec0108271054212ec1d094a30fe20574abe839d04de43245e58aa31652052c5a542a189c20bbc03d8271059a193c32184c10cce0ed42b382a0876b55ec2434271810200e4092811d0f5e0ed203dc4e10c9e18d411a931d00f600e48298079268e1ebc260845104e2186c44888cb087d186e82984c1024a01e403f8235015a2b9c4a494f484e30474092807900fe18d411a87250df609c425b80ad27ae412449d813b02c509c6092807f20a608d49028271217e571429d9139027e261a138c235128a05f414d936280f70bbc27082cf0c9e4c7404082cd090e01d481c82810ed617d49d1871b088a12ec83b807b04e2434430d86fb2239186e386868b14290a867b482a089c3000c9ed42ef8cde4c7403c807f20a61c0c2ef8635046a1c0437486f50c36170c7ee86890d0e2f444c588ef2e1a0bbc2d684e12d0123be33790530bbe08d431a861b1fba2f4401c845127b5186e37a86e90cde414c01c91790c365b3c228466f91de19bc2ef82350dd21bd49ed9479001e22144fe93ff050212eca5148ef8cde1ba437a861b00361164477466f8bbe4f6c33785d28e7b03f45e0466f859e40e438185df046a006c38081430dd219bc20b841f09ae12ec00493d90abe1572337cfab24cd186e2ef93da88a3006c233431f8bb20c7c30d870308a209947d6949f1ea5114699684512e864c3a30dc271010e21f406e4271a0a6043422c84551ea63dbc6f98f7b009e09c218fd041010f021c18f801b08b20c7c043861b073a0dbc829866f05a20f540e38fab050919be1b7801b0102414c03a90390a2e) (ReplayFast.packedGroup 6 0x16c437c96f90e991dce92787731ce6267481c8039263a2ed411a85bd0b5e4f841b496130f4f24c48f4891c8ee7493c2c2858d0ee6414ca45903914425edcb7d83c90e0a0fdc6fa8db28ee71634115924f29fe130498e807f00f21e9c1e483e907ce1c1c38286ff1bea008463682df010a3cda3b5c13b1f21046608c82848e8b260c7c8470d97d6503c0f28fa706563c92332c36b0e8919862ed89f68b3b113c870456186de546a2adc4571fc9154e2ed85f3275114fe2a797b7144914e675b8c6289b3269439284d88a6f14dcaff853889b31c8c26c450586de20b227cc5530b3a1cba268c5132dc9114616290fc879b47c41ea942886e712ec1b7436b9dfe344c818434588be13221a1c6f916f90c6e22284592ae90b8601c942900360a042fa93a2856f3104aa484b109850a7648695a528990956112877283db41d4230419383264c12080cc9b1966008452f810103da246c65841ed820232cc64d802114be07b46528b5f097232aa080cc9b020232d20f6ccb50042297c6508ac71106326a0cac19d1cbd05ce4f190f882030e046444021a63a06540b98021053a04040f68e0d04a907b612a82e1056e07b4be08661050a09bc3438459050a176c95b860301fa0bcc02397c10cc21994395928d097e099418d94d113620d0c38283c303aa163a1a1c7270e5a1fe495b815d072e40642d18e0286374a3425f850504425f0432980fd291640e44678a150efe46cc6d442ef8b2e21a2170c2b703da0b847a982ef2f8257cc14242ef84f65d14b7b42e183da0b841cb81ed056e0b846948d93160a07243f2886f0fa21cec34b8d9525da480497842e198ae1fec67283d71b210ade829933300f200e40f680fd04aa3f9cbe082f32fd2011c15b95e30792414c62b83db079a5eec5c48d47019625f215bc0fd1fce01e482997e9251a0adc82993330072578a15bd0531b2109567a981ed86d20dac125845082030a74010819502e60ea4080410586fe33c2080c1ed097a0adc080810501fa3d4c03a803922be2824af18d9083db0adc0808105061201d47f38d0e820b12fc25d8f2f07523e3ca618dc51b7a27346d34101856e03f41158101020a414c25f84bb291601d406580d129a2092c126876b21ca2604a8b950f027607b42ad83a91eaa41bc12a41ed84564394a8780d113021daca8b856303d60c6c6838ad706e6466a082c10101fa041417994d1248a5fa4023916f291600e48af8d5a820b093408080fd03da522c3b5810483db0934125824503da040411582b701fa01fc7f3897902420b844a68105820a40bc4e442e1845603f41098b9305c2011c38382f700ba39cc396853e85c30ea449e8c2b15720d0c63841ed820208ac07e842f05c25f04179866103d90b8611580fd085e040415b824b049a3c0c152948b00ea1dac8f9831b020a2b5c67283732d250a9611589790242337a080c2a507ce0402152c22b01fa5f04179872d054a156417084f8856f0f242b08c3b056e0f24080c101045603f438692bb2916543c49d42b7856e0f6cae642b792060f5c5ae429d804206540b9829d07920adc177834509a215841258fa316ba0f3c663456181fa5f041798047218113461e483a9068a0acc132843f01a621acbc8951f1bae1114574434587920bbc15b80fd0f9634541cb87fb04960d14be082f309a21cb4393872b008e1c3c21f913b0b1e034cad494750ac203d23e5c3c90f9601d2435c3c90f97048421f42ef81fa08ac3e580d505de337a1b9c37f06e632ea2cbcac3171d0a76010829d16ce033a14ec021053a092c27cc39706130ea47a9429d82e6065401097c109a21cb427c8397053a414cb0686c100ea185c95b429daf821cb426883970cca4a3414e83a90612165ca8f807f291a4bcca61961916362e846e388e31b81165e2ed829286135f0439684d101fa253cabd951f00fe24ec18495a889f31144010429d868a0a72228c0fd2f822d2c1794345897e08bc07e8ac904965f04268872d0cca0b84b06974b00e90b8603c807f20950a761178b3101fa3c0c1cb84bf02ba0ea414e80470c9e0bdca54957b048a0a2c090843f0e0641bc56b80bb068632ea14ec4bf01fa0d141178b311e060e5c0ae83a92ce20a7417b94a905aa0b5c46291f317c60914382857d20de13e46848ad7017621ac65d429d897e08bc14e8b4b15b2002c20c82e1059623848968fce85c312f4b8c90908043114460582e100422d42170c2e1032a0f6464442e188a2302c0ca8ac7044232cc8f787e9107a165c6588ca512420b845a8889d195d165e0ca8ac7044232cc8f787e710ae11446058ca50b2e5a0c32c8ae08b2f0654659873b158e00845a88c8902ba0dfc0a48ecf112a0f94649445188a2165c6588ca5032a2b1c1108cb3139a2b8625e8caa8b2f47ac0ca4451832a0f5c644442fa6f600f40208126852700e403a8620832b326c2cb8b7f02ba51546bb8d790e660ea457b8d6108a2355c21786090d2e375c14981951d9a3484033807a88a3114462483a91aee335457b8ae1166212fc69e8d7507a65812570c3a9073a3a82217caf7042e11446248d771af21ccc1d48d570c124e341498d711a425e6498e80fd16621fec5d5842f141201d22cbc45100423122228cd79075235dc57b84511aea088c5b88ae11aad114692783a91aee33545bf815d28aa0f7476785971ac2)))) (q (q (ReplayFast.packedGroup 6 0x5541b4801f249e190c37e86f103de1cb450f8d43054a07bc396808507ce0fa498e8e0d184d07be042801f07d229bc92796b31141021601b8155249e07bc16e8d2b06d202120f7c03702aa07d400f8b7881cb1d14b624037806e03941f48155263a007c92781ef04ca1324120c445066907be04e881881cb07bc01b83e707d205549279095072e05f41a6835129a2350c99b8eab003900de0f7801f002a1c4401b80a101ca28341cb834d12920d4495d80d728f9039607281ef0e22158c058815506d2007c9278ed1017654ec966859304aa336a01bc1ef0e22158c0aa8369249e0b54838803683df05541b4801f249e09040f787270dfa283c76882a105ee190c152c8f714050a86960916b05f2421c95d4241803e1a3438380dd0fe507be00f868d04821b4cbf0854b03dd090600f868d0de2077c120872f03de206479f95ca8483007c34696b3003e1a340f7c5890fe505560f7815507d2426416e415583de426492782a102aa5b84695926125b649aa0aac01f263a07bc150827917520e5c94d845b03d2511c01e82a50fde05544cb801f002a2ea45f783e72132493c3a6824111ba45bc155954b2aae16e49f442a58d021092150c1ef2132493c15082a51a5649ac93042a583de0a8438881d103ba4d4c98e828520f2493c84c8d2b236e169ca8f826306964562150c2a526ba4c74152827b03de07a4a238aeb03b60f9c84c801f249e0e5c120916f054216e4bb0940f06ce0844a7b42a583de07a40e781db07ce426498e801f249e0a1483c82a5008a0a141cb951f210e0d446ae977b1e6e352c930927f08d2125426284ab09150a960ed81e9050a0e5ca8f83512ef6090606c8f3724c107ce02a929a83df007c92781ef028601142f0941322260554b5989b3230507be00f8bae83af3cdc2b1801f249e19dc8b68459030d068e05092e481f7350c1a58bea810b07d42b180379da24be200fc01f0236032c090822b010a00dc0f281cd219a071c872852720f214cc4254037810a075c34f80fb006e007c08d80cb01a208ac4e8942703de0e5c1ce81f3042642540d181c724de439412895a883e7075c0f7839d072e007c01b80cb01a204844ca965312920d5437c86ed1c6a16dc2de8b4529c61cba0f7c01f010a075c34f8037262a046c06580d1024208ac145959d2172154c7a98acb0a424a4c4a490951785075e00f81d70242159a0ebc01f023603ec01b8711212a074c1f39099288e032c068812101aa08ac92781d70b7216ac2e094491292479456588cb1e061a44837936e83af4c5400f80cb01f6034408d822b2132021409084872b3a42e459d40fb810a13cc01b801f01aa493c02392290b2a03ec1e683d5098246fc294811b01960344090822b03ca073442781c7142625241cd8bf90d2202dc1bb824081f7007c08d822b01aa165404280370196034409087031e0e20b435081c724ea555c87281d701f6213c2938fb70349075e85c859d034b14cc2e940fb845649d406a8f0713761ae4a1c4085806e007c08d80d5016208ac217882b010a47c42ca942710fa0692042c037045620ac00f811b085e032c068812101aa0214388944703a6425407d894512923c0c1cd81d70b4e16a42d594491a324794509855906ee02dc6a184f70481075e042801f0196034408d80370e22425406a822b085e03ec4a4882b1e0602c420f81a59a865b1460e802119e2342466a87bb198d03ee2d78237083e350cb628962810b02142d785c10d45022e1c98f52810b00dc115882b003e046c06580d1024226ec4a48213212a068c4c0926f01ea56a48d895b70a6500de00f811b0196034409080d50456493c0db81eb03ce16142c68a0d038e25144a48c41010a00dc9a592bb1f5e022a01bc39b159655c401b4085824247cc85c934915ce174a00fc22b021a493c042814303e60f9c00f858d0e0e5ecc38286ff0de6075c96d848729161e44a7f80fd1e6e111487483bc803f07cc1f383c9010a050c115924f034a522c81c879101f603e40f7801f17de504c85b8f372a72121cb4f9554803f0694a4580fb01f208ac81c81ef010a01144dc81f302860f9c3c8801f0676255479b9351122506960428143249e00e448c931d034a08d49f08f3706d21e9a0d2c11d263a01e403f8085028607cc1f3822b249e27544518165263a24648298039034a3d4c8868acb1e6e550c80241a5a5ca06920f9c22b038e07cc042858d2f664b6c51090b70ace174a042d24f0ee602142c2858d03d20a94a45843f2f6e03f407f84751a56137e1fb926088eb158c02385950dde1c048e5940f13ce4d9c2b38fa8854b1dcc04281e9038e163498e811d054907ce84681f3176a522a042c085291642341f3822b07d21e441e480ff0ee6493caf284751e6e2afa23ad24f01fe13041f383e90b2a56b4381955707aa45fc4c2802118ba36946b0903b1b4d02163b9822b249e00e4829931d00f2047484192c907920fa40e7821302ca02140d293e112ae130455f80d9236648a42ca8474834b0f240a2836909be34ea042d31d00f208ac84183e9126e02140d280d90daa24f20d2c3e707d200e402385950e063c8438688f3270e3c92042c77304564c7403c9083039e0474964895704260f9c1f49053249e09e4260928d010a011c9148595034a11d623a80030b8502168298f3724ba56c415580851122) (q (ReplayFast.packedGroup 6 0x1be478b87ef0082425a0e7c037003e076c0e981ce83b74e0c94d828b050217d4ba541d3819e007c0e994231a55074e99f80cf006e050c1f386f90dda07940ed872f216a3cdc0d0828305da43348f341d19a3a079497241cf819e295a0b8d24f019e050c01b86f70b1a05c43828d2b24c25c3435185e324d505c60a180370dee1bac39787050b1a158c067801f249e07840f381d50a8e1f2485a81a1007658f48f39055013a41c41ad817083430a2c6ac8284830f479c2ad8eb88287007c92784c5030e17bc01b85db019e007c00a924f0cce197c4b78fdd0d0e1a2495d95b1039e1c140d082bb221a078c0a141cf806e007c00a81870bb625bc344868709f607440f290b9039d074633380cf006e007c00a81870bb625bc34492bb2b6209949278f37002a176c4b786890d0e55ec88681dd03a60c6a0c3c0cf006e007c00a924f0676198c333865f1fba07440c3933f055a3cdc0f181dda16e07720f1d33f019e1c9c3968037249e161499390b709bd061e0e880370676199c067924f030e075c95d95b11e6e44340f185630e0a035a0f1c037003e0054343896f0cce033c0eb92bb2b623cdc2f1924f03bb036493041d7930653ac43f418783a2007c00a80370676199c067826503ae1a244b785e303c6421c14581dd030e56c4b4c932521e64434222889e83c700dc00f80150676075c344896f0bc60744331865f1fba199c0678265050a0a0c1cb81dd030e56c499290e718bd077601b8689003e49ec79b831313ea11149358f0a83af074419d8667019e493c95d95b11e6e44347a981d3872e439c00ec5a30039074619d803703a216ac2f181d70342074c0f281ce83a7075c0d081df03a6007c00a80370cc6197c7ee866703ba42546fd813b1a32555c0be817b132207c20eec037003e0054331865f1fba033c25a95570f9252f20ebc0cf0cce560493d801f102d073e855801f002a00dc06786672b0249ec331865f1fba06841e481eb1b2e073a0e8c01f002a00dc06786672b0249ec331865f1fba25bc3438689215606841e481eb03ca0744a1a8d9683a31a240e7c5a309fd068606786672b02493c27d90710ac6079c0b8d10d01ad050e7d7856501af3ebc97c40cf87d2007c9278081019e050c16e82d501ae4f5c89990d1002a0e741cb87fb26e249947d98ec30991050e06781a11fce02041f482d502e201940a182b3006e0e7484382652a3e4aec9bb8d1509e65bdc7b241a180ca02040a182b3003e493c264844504d605562678f0a81cb3a9475484851d6500de0f181a101ca00dc98e815503e64f0a0aac1d7034216342b18155003e493c0e881ce83af068407281e9006e3da20e8c1a101ca079c0f4858502aa007c92781d7054a0cb42dc81d105420aac41741d18b72039409a81a103a207740aa8037263a49ec18382cf2b5e1a42196c1e703d21634a07927b28a20cb469583f718310cb693d933f0f7d0a9600f924f25760a844f38d2a8543308c6108a4f1826251c60f41d783ae068407281d103ba079c0f4858d0ac6055401b931d249e0a8415292bb21ee1a44bae82112ef620bc6118c152242543455842a5a1ce4292150c1d7034203942c681550b721b5c3588695054249ec99f82ac8543439c94a41d7834203940e881dd03ce07a42c685850ac6055401b931d003e0054b988137130613ac2dc92bb21ee0aac417869126ce00f44e5975c81cb06842c685850ac6055401b931d003e493c07287070dde1bec2ca90c9039e075c4c184e909de43dc00995c320d213220ebcf9120ee482a0e7cd09020233c460e8a671a0e030485940e581ca00dc5f540e5834203940f583c9003e055401b924f1f0e180c0eb81ce81cb00dc9d3924f003e00dc0aa81a10b1a0a8486486030176073c8388d2b03aa41d41df80e52b650a8686493a70c062e940e7cc23180a293cbbb8c248343073c01b801f263a493c0d084c9088a114c9d3845d261d06860e78037003e05545f582a1054a5b14196887f21561de460e8d0518760682196c1cf003e5a6c98e8265249e06dc45885548543073c0aa8037249e1c4457583e717d60a84196887f21ee0d8c00e8eed28dd0cb601b81cf003e05543888beb07ce0f2485584f70a4613fa152d27b07ce4b040fa41cf839e0cea0f9c45908b60a2a0e7c2a50e22076c0e79099003e4c7401b8aeb04ca0e6c01e8ba9077a0cb4081821303e6116c1c943bd87360a9438883e721324c7401b944715d60554132929507264cb4b3f828301764d847d3871d15650e6e1529099263a00dc132828b26ba0e4e06c86d5127a1402196c9b923610a960aa8037263a0cec15286fd039e076c378839305060a2c72b832d14de000cabb432da0f2007c00a835d0426040c08b8bef2156504c19696808727007c92784c90bb255dc22282a503ca0cec00f8037002a449cb00810702062fbca0991b3063d0a9600f80dd05490cee00f91a482ab055400f924f297d055601b80cf0542055401b931d249a092c57586d307ce309a152d24f003e1322150cacb006e3d4a0f7d1bf1269078e01b80ce82ab161401b931d003e493c8b684c5095e125c22a828a810b082c70682f8806f02141cb801f07d207bc1f383c9006e055492782a11a8621fc1a7834d054a23f40f184b109890a96885852325ca31b2150c08507d2493c6a581ef006e4b920f7c08507ce) (ReplayFast.packedGroup 6 0x42fa0d2c14100fe01ec3828e350e061a2411b9543034a25bc35085e31ea613b468d8d97075106960908f532c3a443479b83af2b61050671a828b1c6a582203dc7050df21c0c3768689046e1ae48739293013a050443f95f31332069433f84ef23f212ccb6685fb00f619a20d2d0e710fe0f9434486f90dda4a4c4cc86b9013a08dcaf9870303ae23749b986a112d225bca4685fb107e0e720bbcd9705dd054e42381770daa3a847a58e3d1eb23d3c0a981490479068e99280d929620bf406c932502e1061e12e817192062adc60c8c4502924a5c19b414388fe18b2098cab3120631146308c19074e3172094c68902620c3c094809d06b21be43768a1f0286119a094c68902620c4c00597910e0a033c2f1868902620c4c005823712de5fb400c946d083613cc222830f10fe439c009960b06c2050c19c812928220074a0184c50b220fac159817128560e741328187034a416c707903f1e22415c82c849507f6068a0d2cf9507fe3e4c8278df303463a5cb8f8f0e834757f478693c90f561d6c41880052e5202cc2bc41879d1639fc7438e8d1c6e171c1338e8882ff2a7c5488381151905de36a8a9503763a820b8cf5322fa1b520a1c5e30df21bb422c96f0826304c40059791028602743448131060a178c37c86ed0016500c20d844f08b205dc35d917913ba294a0a1c68902620c142f186f9046e1cb44b786e52806130c1cb845914a504c634485e3046e050c4b7831102621a8c262940309860fe420a844f08b2082c0d2802282871a2418885e30df202741d983592806212a098c3af0bc6033c34493730df21bb411b8009026245e41ac85c3013a18ec0b841318012178c37c86ed0d1208dc098947913321adc300896f2806050c142922a826308dc34486ed0df2178c1d785c30012033c9b981310c8205c6057896f0416050e26283f92f2104c6004863b0836500c1a7811788b2174a067c01d019e0f9406f40d79bc63dd40158be6819f1a2400e92dc810b0d641414037864e3d5200ec01d262a00741ce401f8dd21bd4adc401d806e0074067801f002a035c08b808524f604c40a190b703b2073402094110426295c1cb83510b120d54ad493ff111d050e06b8037003a1c0c067924f028644346a58ea1065e3d220a1c117010a49ec06b8037003a033c92785df0e061bd46a58faf0cde1942098c117006e00743818701019e007c1088a40822f007c01b801d0e021c0c0fa811701ae033c9278a570e5a1bd43f888a0822f00dc00e87030e02045c93d80d7019e493c0a186870d3e1a140984143806e007437486f50e5e5f84381870103ea045c93d9411212e177c00f80150b8625ac2fc828326020e5a08bc037003a1c0c380909703ea177c37486f5019e007c00a811681af00dc00e85df0e061ba437a8701019e007c00a80d703ea425c41781178c6a045c34487ad026a1c6c2518cbf12aa17bc2fc91152b8e0d942c4888e822f007431a80370e061ba437a80cf003e005495d85ad055e045c3978969267d045e31a85df0e5a1a0c2ea871a81af00dc00e80cf003e493c06b804129e2045c2a387c91a6608440bf8f070a6a1cb44fd4117806e035c00e801f019e493c02094f11a663c1c1aa82110e5a05c206bc117006e00742ef87030e02190c067801f249e283c06b95771e0e20b40a181718f921fcc26281872c02174a0a1c8f706d20d3c7d78a0281af021401b80d70039045e0428037003a1c0c38080cf0286021401b801d0bbe01044e781168287177c507957705ed045e01b80d78e060e5c5658fa4810b00dc00e85df0dd21bd4067801f002a4b048b5863525761a2438d89ef049e4454a98401d803e493c26480d7088a033c00e808509e605c4132801f1d56074468e89f907ce4c4c290887f0b45035e97280848143347404ec6f90dda1cba042c037003e493c47b80cf0d2e443404288ef0fd220f43ef9203187210f47f98c7d275e4ec4a8a8b3d185a1a9462c8c7302fa4a4c7418421289a31a2042d10d11ee1a5c6278a51182a314455a8c532dfe2dc4a5682e3106a310c6258c29101a4a4cb218421289a311a00ec1710286033c01b924f022e021404e80a107ce1be43978a57072e287c35c801c8143021408b81710286033c9278a5701423ebc6a540a1941e07d401b8d15019e493c84392b705f2178ca16927b1f9a028204ed24f019e443401b8861003e005437686dd0db6252c2f1809d10fe02866cb8c3b18d902767d780d72c4e3072042c11702e2050c04280a1034600240678037249e3cdc838893f03be028c04e86f92f22555cbbe8f1b1b2e3bfc9ee40a18286033c01b801f01423cdc83886f90dda42d439794950341028604280cf006e3454157408582e2050c0678037257649ec1f387f910564c940508d15055a021493b8acb0585045e0b88143019e00dc99f81cf022e34540e982af055a021441541d39e6e07948384117839e0da49c180cf006e007c9278117083a4a6c6eb96f721e1045e0e78037022e09ec13c81d30bc60de20e9c01f019e00dc0e7811704f609e492781432a3e0e5ca0692bb02e200543518bd90d0e1a1437c81319f263d8461e8564822f11140e7933f270600dc0b88265003e00540e982850106045c8f38d1b0262005468a83971e2e178c3fa8f6483a705c40a18037003e00542ed86a3256e345485a83970d06))) (q (ReplayFast.packedGroup 6 0x104c4d641d78e6e5dc20e8c14b029e2b420a6c14b029a2d6207ed5f101fa08bc25e85ef0e4e57cc0eb80d503b60744b8e81dd1fae15442d041dd807215620edc2e12d41074607e81d7019a034c08d95f3045e12f42f7872d0072077461886212dc6574c979828105be09340ed90cd03a10776af9829283b708bc0ec8021204648720ecc4f32531075e11784bd00725b04ae941d3ad4a2b947a941d192a65b04aec866881fb57ccaf881d103aa12f401c80fd0c42574c1408efd1bce3d4c78d971d04962b94224894081fb07548608039097a01d4af88fd701fa411416f95a103aa162c6fa94c1004107460ea822f097a17bc39380390b420744a3b95bf03a6133c62a41d58e4e1cb4bf096d083a75a94544888b03aa16fa0e8cdf3045e12f439587270e5a043481c94c5024e392446a80fd2c62009c7bd853d12fe3e0c7cb848d08da108c62a41cf844a4eda0b8d35700aa05c20e6c4610bc607b20dfc5031edd06ee6228ab718ce05848ce41af85ba2a8a047c08f25c905ee39786df264d004e53b840f094e001c009817b098202ac2cf95648347007406f417180a64252047c2b303a2023c7554153a5ca3c2a09ec52d027324f4219411fac82270a08cc73500da0e3c51b92d8819f2f140678b2d07a62f5a067c3d91655021603d8237003a033c2d485db0d42177c1cb9087073a05740c3834f069a01e403f8085282a047c695843f0375021603f815d046e03f408c8965010a34ac16c81ba81f308dc85f811d024a25eca1340cf80f61a240678207041203e409c86eb0dba5044189942b00321cf49388e2905b22a8a09cc13d02a604e40678207041242fc0b88187a10e499a0b8c689046e5de499d9479072e050c7ee86390e5d04e60678207041238a407c822f00f6007434486f7210e1a8c39e8d2b087e274c8fc8aa30a3a508409c4153827a033c10382091c5201ec00e8689046e21fc189830f2856002c00c8013069e1cf41b093710e5e4f2c37b81be827b033c1038209217e38a407c807b003a1a244f89071078a0b641a5890328220e74142813d0dee06e209ec6890d4613cc03d839d04ca03e438796f10a2e28f207cc0cf0412081c03d801d0d1208dc38086f50dd2011c1e2887f06265fb450f801912de120471481be819f01ec3448237039a033c37a86e9008e05c4ac18975069e49b498180f9078a504402387011c5204a621f81ac81f30d2c0238237041e04f4a1381292072567c4a98650819f1a2403d80cf2696509c1a686dd04260ee407c8129945e4c7207cc07b0d12033ca13934b069a084c1dc82d5034600744818763036642bc1a781af030e0da417e82370d2e03e44b7946d099e054a07cc01d019e543c9a5834d042640e48828689284e06cc1a790af030e455c1ce86a3050a154c949911e819f046c067807b087d033e10781a3030e01ec34481cf13e245cc0e9868910fe0074481876301fe03e4107836905fa1a5c35180cf1ca6160409441d38d12083c03d81cf22e60c4c005801d04223af20e7c0f90422068c0c38689039a01ec4e9977b0c460e5c351834f02820bc437b91f9023604e20d1c689039a01ec15990710346084408d93252ef5068e054934a830f1a240e6807b030e0acc8388d2b0086046c0d1934a839b1cf407e90ae830f0e5c1a581872632414c1ce90b9050906960a4966283470d3411b977b1d2a02a20c3c01d080a01ec21f890300f61a243518517037105c611b896f01fe0eea0a9c903188a30641ec817082831cfcb274139872e498406c8129869e1bdc99383f6819f172c0b8408580320c14158407b810a1a8403d86890e0a1be438186ed046e033c9a2831117460ebc0098129174e570c1cb845908cd033e98e80850d421a249b986f90e061bb406783e5034a0c4c094813902a6287c0a08e2905ad054e04280cf034a07cc03d40cf82621a249b98153019e061c14083571c51061e1a68e2882a704c403d815303e61164b044153810a1c0c00e83eb073e4ff427987b082870d3c1ac828082631c0c03d9053019e1c1404281292c6e069400e83c90d2e414c9928bd30345021634482370e0a1be4381867f267607340a9807b0d2e00740429053019e03640a18b490f3a04c20a1c0d9088a050c0e5931d2a86554c79b8f0a8287414c1b480d907920bf41f59325030d0216042872d0d124cec0e6807b08c2174c2568143050a46641ca41438696231c8cf94990a750216344933b013a02142e9834f072d021698e809d0d124cec0a1834f0109050e381807b20a6033c00e8bcb0d1208dc38286f90cfe054c9a2831122222d243ce839f075e00648868717072e050a0e6c5e3256d054e34483e50626002cbc8868907ca0c4c09c80190e0a5fb4187887f28220fa49b986f90e061bb411b81cf013a287c33f8359039a0acc46c928d126a054a0e7c68907ca0c4c0098019061e21fc87387052fda50441f4807b0e064adc2ed8e8120a6033ca44884702ed073671480ce83771c5c75641418d120ebc9e7801906c101ee4dd807b013a0d641a78e3508cd01ee38181410252033c03d868926e61c1437c86ed0376176c35084ed02c60734189801900265224acd88472bc629e20e6c3af073e13b47c984f50f6106ee38181410252033c38286890d4613ccb1b839f075e1ec20d2c3e5282212820a0d31d0d124dcc0a081a5069a) (q (ReplayFast.packedGroup 6 0x3f743128289040e1cfc92784f308ae14c4397863911ea0acc22282cd0396035a166d37d29dd0b0e1498587056a148403e873f04e212e415d92931be2199215dcacb072e14b48a68be2856b0fe410491810526076c2c3844f0a2214da149c587249e09c425c807d19225084404829308f622a415a429387f2082426d8587249e09c425c9421101211ec14990a5056a145485b86d5072e15fa15ac3f90412460425f80150b0e1cfc25c807d135a2bac209853d101e1792149d24f10120fe41049181097e00542c3873f097201f494990e723a6203c28a85e513590a261fc8209230212fc00a873f00fa076c3508fdd129618940a0807b056a0a4c14442b595965932149c5870e7e12e403e929321ce474c6f88654851312e403e84450daa3b241cb839d0d72474cb10836704ca18f474c8ddd1d660ae406b41db897e00542c3873f00fa076ca9942718af613620f9d5472b0907b686c8ac883d75bbc31041bb8e9e355208bc1170375074667c8cd10ec2321a08bc11708b2177488990b903a2513c30c85ef0be202740d741d18bba116420b841b0012045c30c829303a207ac2d8847f098638cc40141eb88b213220e8c3b50991045e08b81bb88b206ea08bc4590bba4ffc9a386212ec201d408b41bb8bba4d1c84e41178d1a5b42081c635059a194206ed05301ba11542e940dd82061c0c1ea80dd020f00740ae40dda0a6026c2308081088a0c7c04181030006194431987032d8a0372081c0810136000c32886330b2a020c0818f07003a414c230804700fa4cec08389b5056a443424d410789e6414c98a8265088a048c08d8c91050206ec7d7931282070f54829809b010600740ae90c92d8a1f4a06ec3a90905026e040854b0c621894270844f2d6624644d98459010601f408b81d1098a40b424f8a07041e040c08391d7103203740f6801d04d609c47258dd51c5e39147268e431666026c0f541edad66152c318844f1366281c083952d01bb2a6c37a86fd01b9074608b8081123211641ce8075039b068478341179232045a0ddc3592a3104ce227844310121482040c081010f0dbc82985670102006c04384590e060732043c0810036113c326836f0c9e414c04380850e06245c0e383971e2e567c057c1752975021e04087b506dd0206326836f0102193c222808720a604341b982b3010604cc16886f10dfa1c0ca6280af037614a428f81ed284207449ec8acb093506ee22c844f03e62a9c7f68fe12a0a37f2057c1330e06193c1b79053015e02042228087021a0dcc159808300fa05740dd8459089e107c0f9800927b2475c15d41bba0a65b145f587d282670dcc041813305120b0c22c81bb088a021cb6283a909064e2c94841bb8586116414481c70c9a0dbc327804706e6020c37a86e90376003c343930705be52a4432854100410b0e14482c3039b071c0e6836f0dea011c8298373298a422423081bb001e1a1c98386830a760bfa0e6c36f0dea011c8298373019a034c8f881cd0376003c9838683086a0bfa161c13306de414c03e90c9059d0a2609981c70c9a0dbc222808720a60dcc041807d05861164227828907a90b3e1458e388513020408682b3122e144414491a321d60aea161c2cf0a5104ce0e3836f0102011c04182c305da04cc16942ed8c9a0dbc040815d0a3e0b3e0dd8fdc826704cc28a83d485870dbc02390b7079a0b4a15dce1104e62cca0ddd0530dea1ba40f640839dc6007404183a102b9020e38080830e0e3b8c25d81bb038e414c37d86ef008e0e8484481ed001e193432793a705760a044328f528577221400741eda8f2266423041bb9dc6414c2e440af85a240e2041cee320a61c042b38ee3003a0e840ae8ee3003a1c1c3808083008e01f41d0858f24e643244de91ab07523f4a041c04700fa0e842c7927308b2501c864887680fb12fc1b7807d0b12178400e84e12aee152c771801524521784283873f0e5e037c2d08207010602bc74287f1035902be38188f524da4a8a041c0df0bc2107ca09800b035a1aa447a407d83da06ec25f836f002a007439f80df0ba63b8c2d0820704164c7400184e11232020c03e86512cfe48f431980af2366008c9658daa8377007425f836f03da1c0c38080df09c2174c2828919035a20bc8d981ba83db12fc4e3931504ca12fc1b785d9088a4f6c771912703da11648d9831f09e60abe36a82a591e610ca150c5cb1ec5036e02180df01b62f44be342678bf625da12dc03b05b908f6a008f76846f1c5c767411581d604548e086e0843f142c96d41f1807e139404441ed897e15820f5c805279907a637a872e83a34bd4798414d829a074454941e79112096a0f2d6df1595078e1c38d6e83c305b4a9a41df82da087c03784a483bb085c1c39540812b2e645bd8095172a221c54a409596f62a545cc873703ba02545c88221207a05b459e83f5171e288c34b87e5028a208c97d84cb0b0e148a0eecb99152a0e1c5ad409596f62e6454a838d0e6e08841fa8095170e54545cb40959732077c51f8095172a2dec54a838d12362e5a04acb7b03be51745cc8737152a0e341fa87e710ae1fa43ef8a3f09722e34076852b11d62e5c0ee865927a6481c9f9944d04aa18a43028607084210ac04a92930ffe1ff45b488070b4a532430841df952a2e6425f8b95110e2dea0eeca3f172e1cec4568b8c83b7) (ReplayFast.packedGroup 6 0xc7c34f86a102c9040e081801a82cb1f5c9278095163a1cfc460926f11c21c3c92b898b161e2bb4129819d2426445c14682fd0d560d9c562816501d61d2a0e7c31f0d2e0c54927809515e62b4c1ec8a2d162a2c4c1b487f70fc21f5c8a387e90eda2c7413283e515da066c14881cf01390a46350869f0d2e28b45798b1311862304329896912de5bac4ed8ac514fa171c3f6804d05224ec218fc315249e0254579858715a60f641cb8b1306d21fdc3f087d70e7e1a3457583b50e121c445348b0f0d9a2bb40ce83ad07560a3417e831f06ce08241fc431f81f6428416b431596222bcc1b491e885930f6c05e82c8861b03b44eb924f012909666b58af31abe096464b41b995863b22081c1171232040c14591d882071784186807d2226105c87081171232161c1fc924f037207d459a8207030e1a3408188f4861b026c2f090e1022e0c3413284c9021a011cb45430d822e183a0dcc01d0e0606e404a41f5837207d404a42fb803a0faa0aac155059b0484769415582420554222935882ab048498e82cd01be0accb2a90f306de09940aa42cd8242595422d90f2816f0ca4a33402d953e0dfc5c24013802643740098041016e0b741598045059a00b4a69834c859b0e74009402d805a0b340098041016e0acc01e80450016001c13d96e3253e0c3417d958a861b13cc0228f64859b0114159803d003a0574149c4f304c35bdcb4f8f64816f004c022801a8027004c01e80b7050201041aa800b0012464c186929f04960c7a009c03d016e0a2c14085f504ca01041aa802d008a0034130824b05260c5406c83f700265a92149cae52ae90986016803d016e0a2c00382810bea098c87b933100820d54022974b06760a4c3ee89c0816f00f41ad827300820d54016800b016e1d1c94f40b780820d54022803d06b609cc05b85f5000e00b4166833b04c243dc99882930706001c01e80450fb90d6e1ad803d008a5bdc0208045005a0d541c1957486b700b4310435586aa00f401681ea86ab011401e96f7001200940208045007a0acc1aa8273051600b45e48be1008a01041ad832b064e19cc381960e86b7011401e8025001a002c00497e50c664f64bb7849f095248441958317047e0c9c3cc8f5f0e860d6c6fc8de90bbe1bd4876867a86b70d6c3818fa086b74f343818f7e86ab09cc6f58f4b1eae5aeca0c8de30f322d543a197e527b25ec47a6402d803a00b21a6c0d902c100b6020835502ba020c16b802d0b024f5a016c04500820d5404183f7088a0acc01e86d5069a3d646f58f4b1e9e18a40164355808a0104004835501b246cc1b993d886ab020422282b3007a0114020816128a6054a1a7d2b3190d0d3602281608677516c7d34335887e2792196c49101ed0c7e2dc902a86231ca470a8e7906c505ee254817a847b08f44f5831128023dd2188d40110663db45388e4084570574115937a861f2d9404a43078d1613ba182d54d02750bfe132833485a3006c16842f1803a02520e7c6a5039d049e866895f1276049a01bc0371ec50bbe868863f14950bb6bca85b483d31ba40f442d3817e030448142d181061c1c3808b4f2cfe3da405d4237829a4c5a0bbc0951126240a098c15d2cc9038e38b95888153038c05440f9803a240a054ca570152038c07c8369263a34ec3d38131087a10e40339243235e05940a490bf12f2240a098cd3f1576313c63f8b6b18f903e61b480a920a643c4071c12101c64b92054c12120a6038c0988fe7003a23ec1cb873f02ba08bc25e80a92a964b9442d40a9823a3f9c98e834d01520eec07c94a92b2d04c609080e30e7e007411b931d00fe00e49f0807907d6243c0bb88f502621e7c2c382d31e6e0bb20bbd31d00fe007416980e30072414c09084bd21a223ec8af817707ee37d4a794177a0a623ec8af931d00fe00e49f08079003a08dc1f5890f024212f486895210e7e0b4c11780e30e0a119c42394a3023a5df40bb4237a63a01fc00e82d301c6414c47082d1046e4f5c09088fb003a038c17789030e2e3b3c6858ae285df038c69542ed8e2e443476442d18832106c2f180c8846f038c838931d00f201fc35f801d05a608dc47d8716846f3b3c76483271379038e98e8079008e01fc2ca801d01c60b4401c93e105060bb435f82d3045e048408e882f284e08dc3808b34846f23eca1d823685db011c1f5890f217e4a0447a42d1a63a01fc00e80e305a63dac16842d3845e047486a42d18b2a038c176804720a65b3c16988fb05a10bb698e8079008e01fc39f822f023a1272169c0470e0204840d642d1803a24ac21d40e3823a049409082d101c6414cb678595003a22ec1b4804723fa007445d931d00f201fc35f882f284e3ebc69d42d19ea6038c00e90532d9e011c8868121023a049441788bb23f9038e071801d02ba00e443e93a681c7007407185990b1e3e4a071c0471fce52a436d801d24524c7403c807f10fa0e5c16881b310220f141e383050e0e1bf449d895b076611cc07142d182ba0fac76889bd1ec10b3e2b38f5282df05bcb7f41eb83d64e8a166c5db0c390b0e343939d0a1a13c42e186370ee10ad625c84f8852724f47a596931fde5ab2144d0d71ea5035e16186d501ae4a4c2b541db8daa29d40a48af3162a28b440f8b0881af0b0c1498587056a14841fc82092302076c03e84bf002a1a844a5814100f6))))) (q (q (q (ReplayFast.packedGroup 6 0x9946d58b3d1b4602b42cb815d072e3accaa585d12212091402582e8820b04140c58d85097e08b462e96c71ac236a40c58d8514fe00ccbc484b91b31062e6d481d714fe358439d810300de08b404a821b06d24c146788203031508b6927810483af041492785971ac2040c1108da90e76086c1b483f50fca21bc98e8dab2b9e075c34b806700e9086e6b08103020a33c41bf924f02c907560fe8102820b040c6b0810523d2369a056c59707410296332913b01b1016605280ad096d015602c828480a74ffc08b808706de014c00e86f50e06005438086150bb6099402a89fd052242d438d84f301be46cc152882f29610156043836f03a9014e30183068077117c1a2827d055a0ebc18e89ff007600e4b1e9359043601540298171045a4b4c16a976126ed0c7613e834500721c9c45791cd26b109f615683af007209f487984c3251a0c720e8c3f7067602541a681d0855b00e48799495098600e413e928d075e4cb40338603055a3cdc93583b2855b09f4946803921e65d8415643b381c6311460490a714a90ebe1a2807d2baa27141a2807d0bb200e439f93a309a617c41d68a6f0b422134105880309850eb67718b4e86db067405f931b191a1e0c38a88290a990d862e5923086330b7416a97612de25c2c36e928d26ed0c1e179826927fe3e52179c1171f2909a60438588847327d494d8ba90f85086ebe08a1082670d840e240dd85e6155c17a408781ba1ed40438047010a1c0c37483c10e02007410d90530976026c9148f07105a1184030813325ae06d4221853121d504ce82987030e02165491481c7026640e44c9413389763c1c829809b043611840308595010a0e5c09983530d7225cc88c4133a0a6026c10d84610e0212ec914801d10fa0e5c8738132836b4eec0da421b84361c0c04d80dd20a601d400d9040843703742ec9053088a011c086830704361bd400e808504ca09ec8c494a90976026c22a80810d5e0f442798ded1eba09a498f82391c310c1e06e905300ea086e1ce80dc83e717c49d1412f9232121a088c12f08d5038e0718c75157a03e40db811118a230941ad89a28223044455e95a318a10446637817d022223ec52d411181f206dc6328abd01c631d410d811118b612e46288c6b01da095439b8c80822301bc59f877d216204420bec30718f9038e55e801d184a038c63e890318a20dfcac740e39206085c07188fb01ae314452d8c5b06fe0d6c1f6806f0fd2062c3b6928a81c705f4617836d072e038a0bed49d03e605f435c815d18de1cfc481814918a20fac1bf86dd074e1cbc63c857d03665484984831914b6240c63280df0436100c7124319845e463c18c4307957a3094628837f060e00745528902860f30948cd801d06b5086e16980bd18c905de0bb972104350b26837832b05910c16182830687572a2c080438b8716182c41083f50e3e4eb21d0c15d1bc10e4e5df856307250e6e33e921b05cd0e4e5db838922410e3e2f885ef01390e0e49993d686f35e641cb4373898a590c2644361a0ce3d4a1adc3d907ae240a08fc50d023d0d1601c834486ab0acc5d2417190b205c207ec4bf01f90d3610b8b1c8607006455441518c9a054215fd61b060503c615f80f0857b0af4223433793fa52da18fc3c916d90c66393847c838715bc0e1418b86fe062a18ac5db116d0c3631a862e85fb010442742c99dee3f2c18c906e85235c34b9a421b91f229920e7c2d314ba031452241c597da073c600924f166e2f7cbce8bdf039e300492781c51806086c52694af2f1212e45f9421b839e12fc60041c597be300c39d81cf1802493c59b821b061a0fcc3f4878b17da0b2417e8bfb0ac615f45ff829103890bf618681cf1802493c59b82fd17ca0b245fd857708163fec90597450e210c360e78c01249e2cdcbce8bde85fb0bf45fd8bdf18061cec0e78c01249e2cdc5f68577155e22d405d42fd87922fb4164cbdf1806073c600924f166e47d43f4876d155e0b245268f2902210b260e788fb18010a460a58aae839f2a9c5ef801d166e02ec3c48bec8373202400989148207040c55b8af3162606e49278095290a1fa43c583db163a0b242c381cf16060a4439d83f9166a28b406f80bd13ae08040e081450eea045c745860916290b260818ab715e62c2c16482fd16210b26585829102062adc5798b13249e02541ed830d0ada2c3c1da8643248e2c2425e8b1302062adc579809507b6491c58494850fce215c3f187bd0e7628b41649329051a46fc562430d82062adc5798b13249e0254a4287e907b60c3451680bd22690c369278095045e0c340ce88db161d0c360818ab715e62c4c9278095290a1fa43c58b1d16161ea456941cf839e06e217ed19505e10a4634b8103156e2c4c579873b15a60f5c0dc924f012a47d43f287e710de215c58a86d5039e2c0c30486c30e3e39d20e7caf31626040c55b873b097e28b425c830d161106e65798103156e2b4c1eb91eb1621040e081839d020647620b2c09502ba06e2081d2a515e62c4c1b48315249e02543fb87e710ae2c5408184bd097e2c2458186591ce9040e1cb8a2d162a2bcc5898369062a493c04a87f70fc2451c3f287cd15a60f6408181cf16162b0c34c8757066e2c3417e97992a9649645624103862a493c04a8af315a60f64516810316260da43fb87e111c22c3c1d38b0b0b0e) (ReplayFast.packedGroup 6 0x11c35f94270072006c9f086a1024202a47a989171fb22b2a094c11d024a007445d81210422011c380870302510846090801d01524c7403f905324a2047409288bb021a10fc38280d9037e012a0fac84703e908161fe824683571cbc0d5855e83af020c26441d1803a44120bfc0db05b900b67dd817f070e00b20dec0a5046605f60528f5302fa116422f8455014a176c82f805328a6111400e8f7b1f2e37cc7b785cf009e21549868e491d5a01049a0941d1f2e3dbc7a08f93062e123c7d6417d814a41a45534175840a1f1417440dd93be2542052c0a50036347400d80dd088a176c50581bd02fa5da40ba8eef09725a9c785926b2276133a0bec1bd02ea0374222801b04ca3c2c7b2926b099e13cc25c81d082eb037422280a5003a006c2ed81751a3a05f450581bd1dde5a9c7cb8f0b1be63c14323926b25aa21b20dec45901b905d606e845901ba11541ce827b088a05d413283970672131424f8f0508523dea0bac0dd08aa0e7430a827b04fe0994052833500360b5422281c7003a0da42ed86970c06021408d915119223ebc05d8fad0d8e0dac4398875107a1fac3628d1716c62b7410b894b0a66336c4a9962506162dd20a9c2b3288103762ed86190bde17c4b859761014a071c00e801b10c20c5427980dd251a188413281530e7e2cd40a092570632045c06f818b03ad054e05285db0c3217bc2f9970b0036054c16a889722a202142644153814a18842ed861910c213ccbb081c70bde0c5400e801b1a3a09944818f611f263e5c0de95791d5a10747b740dd89825d8405281c70bb618642f783150e7e54aa052c5db014a0e3c30c40a58e0a037400e80a501be111400d81170686099406c8152814b12ec08b834304ca111403d801d00361c1410885b90d3e0574052817484231c143768117068609ec1328039088a03742ed807b003a006c99d873d072e0facaa582112776162cb46943904de015437384770d690846382903911ea187c15141758b463eb2009c01321a903761cb85db00f60e7413d82a50596037471a86152a963bbc00e82ad06ce0834104821102f205d417b8d37013a1be416183070e0a16840b1855c860f0fe47ee865f09890bde71a85bd002a12ecb69809c855b1c9439690b5073a38d408b84f321510a9600d839d04f61c1416b82a507ca23c408b8846854b0e741328e35088a0acc6f181171edd0a8e332815281c3196407042338bb600ec84e41d1a27616e499d40e18e6619d202dc5f500b61862032c5f500b6186404080e1054a1e6c119894b00ca180c3968aeb084a0f241568263197e0d7435c814303a20a8c1658e5b05ee0c1c25d8471274a48949aa858e860f13140558e2885ef0ed494442ad81c20a9412894f483a30b5c31f81d0854b09ec070d05f00b7016c13d839c80b73d4c0708acb154e092c2ec82a50b5616a446c8019253e0b5c02d937107921774032860303a1048e85e8f8281c32b2c156811b054a16ac02d8123284e033406982cb0bb246c43968aa705ee185c07042ad8bb20ab4183830d0496038607089c0861b1884183c5ab0b5208cc1378aa6855b16ac2d48233055a09bc1bb42ad854a0b2c2fa806526ae130c155d1bf04c50a9602d85d90b524c7416e82d526ee092c565931d04f63d4a031cf910041016e2d583e50bb210942d4823300ca59bc16e82d50f36018c137920d0f82016c9ab81232a26159c50c40638bb259bc1f282dd0bea16ac15290850e2216a48608a6904661324091811b01a6284ca25890f00c6225a152c6dd07ca263a070c79b022e038413d94dd2d490386070879b088a08cc08b873f0c420a9412896a5240a43dcb6f8efb2326254c26440e18f36045c07082a5a6c62b2cb4940e1888a18843cd811704a20a44b5292052dae0384b6f4291888a1884128879b0d721f7213ecaf715de0f3c54c4243a1fe090a134c3e524ad093e90f84c6845b15d42c9421b80363d4a0f4c01d02ba3a7475641cd8ff60e5a0e4c24f2519006e0e4801a81ff07dc0f44055a3f248241f5401b803601542644049992a47a4651401b873a021c10d80530092006c3d79745122e0a12024c1cd073a086c02985df008e021c02a84c1237e03fc00e810d04ca24149148701105a3c1c38195770dea02148c484b707a20e5cbf18bd92a964abc2208ff91bfe403c8d995f7009257720e6c39d0436014c0438121120e073210dc39d00ea1ebc054405580aa17dc001405584361944927873f00aa0c341e88f60843701540408907087e1a349ff839d00aa0204483801b087e482cb678285122e1a3202ac39d00aa020400d96cf0cba1c0c03a40558e0e2cd40e484c30ca218cc3838703249e0fac8fc93db0e7e1bc42ca890507d65f84319839d1e020e5c93686b906a6233447a84f1041e214c02a959a83af0aac71f8f5d1ec61c7419641c9813609a20c5c6dd07a104160ae89b71d91040635685ed0a5d02e61ef9034815b02e4080804b263a00740828d2d0ff602b40768d98820b542410d40b9803a012c07580ac81670f948ba40ad84360da46b0804b044a33c404a83d907da1fa43c5818b1b0a0414040931d04ca2764081859702ba0c3c75983e51a92066c10281c102d2059c05980b90e821e649cf404ba63a041453f801d0436062c6c2905300ea02146b08369020636a40e487e1228e1a5c01080810566)) (q (ReplayFast.packedGroup 6 0x26bc2ba8e091eea37dc32c80fd143a11340b98cd2809300a400e8b57182a33740438cd10c924b9a014c02900922c9c6c094e1107220dc3bd8785003a2e7c5c197d52995012601482232a4a20dc3c28189009201cc111952510721dec5b892ef003a2e12024c2232a4a20ec42b88370f0a03e401480130046062402484bb009e35ac6af80e1167245043018fc52c1a0ae412c404f8c9249240a6813b009d01260098d5507c649240a680490277194c473839c80e7088ca9288370f0a03e4014807303122dc46b581c507c6492409d8c9c8313007436a9559005903e60148397213e06240a680f8831336041718d2481f32aac6b5402981c61ce40148c29299e03e2014c33901c6088c011810d221a314c5b894e1188620ec25d8857188e038459c8603176e58341118c471672538441a880d228e20e43bd8b71123e301c7da91970ece2004bab802882e712ec45c414d810e520a09dc65311cd021e00d802302761764043909c827b006c2e9413b8436008c043800d2dee2702097c01b262904a64698102824f36dc8f48d68805f038c0099103005d046e006836a81fb192445240d5a9d2318a068c0d116422bf459286a7276d0346a618af9295a2c0204fd0510c263a3a027d43f22823262006c1171f2a008c6f9800d089e04347df804f013e3d4c19d8eb5003a101204fc0230acd013e2f1800d089e021c08b8023021a013c83a92e52315013e0868023022e0034043844f1f2e12ec222809f21a23e546f98f7b0b8e013c6f9969f1d56442204fd0b70a2e3e4c288809f0026007404290eb0b461b8a065c10302920252006c09f0046159c065809f022e4c64a2789010bc61074ba2841b001a0e74009801b0982008c132960d01a20b5c1c1892281a3008c55186f90d3e1bb44b781a10e5d032e1cb809f8046045c2e940219ad232a46cf8dbb04424ac2009c013004640e411784bf097a00840b981172d4a027a010c023263a0084145409f897e27040108f5280eb48bc4009196804312fc011839d00ea0294009822f097a027c59a944f0196008470340cb897a12fc1ce802300ea1a5c04f80cb00262cd4a27801b045e0fdc1fc8d1511b611e2065c1031b0e355459e8d8e813f12fc011839d00ea12f41cb8085200d008681c8e0a80274c7425f84bd004600848a980d501fa004c04f88e71db25c740e9401381aa004c25f89c4813f008c010828101aa17d404f80d10082004c3018021097e12f4011909d2e96032c1aa90c901c6240c8868c1b182a1d8c45e40cb802612fc06a9761285a17d4ba5809f000e098c0688041004600848a984bd07921cfc1da80cb1c5206d470a83b12b6a0b2414887b6819708341ab88f4813f03542fa8013045e049c2d4942d013e4b5c75e8263041a0a241ab88f506aa443204fc013024e03542ed85f5097e008c01091532b3a046c11784bd0196284c04f94d72ade26040d490c904ce0aec218412781aa008c01084bf21390356011828b004312f425f802300ea029400982852e3a4c6400d8397030e0d4417e80210e0a2cd2010ce071f5e347460b40138046008403a80a5050a12f425f971d0042008c03a9319014a1a5c00d836901aa0acc08d822f0026381c13a814d04c1008601180210515031e4e08f52804312fc09382e10bea03f40119153023608bc094812f05aa5d7c2fa80d3019a5d2c9bb82df12ce093481180c7004104be165873f166a1bcc8f2872f0e0a0192094c4bf024e0b842fa974b14d1049e0118280824b071c4a9843e82471e64315927c824311941b64045808a1f6208ec3ef0fca21bc2dd40f78f564aa200bc189002d02ce6bf8b27005a095c1478a3280ff01fc84e40a98bea186403fc8cb063501e61c08b18809703ac4df404783c62b5201ccb810292336a017cc3921e22dc40238c4e8047008c09080a9005e006c16b402fa63a00e49f0801d01520acc011812900f201fc1328121023a0494829810d087e0b5c14186f10dfa04bc168864f0c9a43548bc969b2f3e170c02588d70d6648cc710809112e212a48d9802e80c7578c7b2404b85ae0acc132826305be46fc260804b004208ac6fa404b89e6018c025849880c73ccc219404ba34209c449a4047ad12545461c4023823a049400e931d015222ec11a812900f201fc02382df0536008c09d804b0a4a018a025c125263a011c829915f07f213043fd81cd29e9011e059811d024a007498e8121008e02a445d8235025201fc8299371009604ec43f893b2b8a03dc09183f71bea4ed2091c2b309e654cc260849f07ee350c11e40f78836457c10f85a707f2511cb7c8896809702cc9b8811d024a007498e8121008e02a445d82b320a604a403f80390096106c8af85c50b560fe4a1384c1093e4e9c6a183691c92048c154404b821a14947c883f7009502ce0548235263a01e403f811d024a25ec059829f16ed031e11a8023024e1daa017c02f027a031c10b821101ee387a10bce631cf63ad4213421181ee3964a198e76827b00bc3af4129a0a64c7408e8125003a22ec03c807f024204a434f86a1042204f47f38085072e1cf4aa582170dda1c1405495db05ae0f949b8895b0836447a10bc121087e02a209ec21102521a8434f84f320a64c7408e807f04ca048420d80a9129e10fc16b870507ca04f49b88e6c842304a434f811d024a1c0c98e807f00f2) (q (ReplayFast.packedGroup 6 0x378c247862b052a000404c80970f2a37cc0c09108830b4844b0d8f191bde3a947b9823f0c561e6486282950002026404b880b030321e40c281810f25061e9ef84e281f7099406f82b3036a006c7ba97df02aa31348ae828481f3111498e8155050a285c072c0df263a074c6488155050a484413282b300360ce40c3835301ca03e415180fb057e09e43a842a3a922027213cc48f292223f404e96c51e863dc207cc2791bc6586c78c91c301f10396b0d80e504f2378c78c916717cd09e66f18f7481cb1994072870512860afc13c84850ea109e65008f8a815f09e4474400d801a02ba14fc00d298d0196006806483e300340f841d7801a075a0a9c00d02a505fe006817e852700344c340b3801a02ca148c00d2b31093e006824e851300341d64105801a041211cc00d047109fe006830484df00341b941cf801a131a0bdc00d039d005600a817a837700340dd40db801a036a0edc00d03b505de006817682170034085408f801a023a133c0150cc109860068bd284bb003415b4259802a2562128c00d0a71093600a8bd8848f00345184033801a00ca121c00d04b908f600694be846b00541374233802a262a118c015121d08be00a85428457005418a4223801a21ea10fc0151359086e00a94a4842f00345424211801a557a0fac015110107b600689b683d70034912400f802a003a0f1c00d2e6d074e0069716839b003451941c7801a4d5a0e2c00d2c79070600a896e837b003487941b5801a4e920d7c0151295037e00680de8353003411841a3801a299a0d0c00d14c1065e0068a62831700345354189801a28a2044c00d011105e60068a4682e700345244169801a293a0b3c00d14b1057e0068a5c829b00542e1413f801a2a1a09dc00d14d904a60068a80824f00345324125801a28e208ec00d1475046e0068a72821b00345414107801a131200ac00d002903f60c5870e81f30ae412187ce808f2b541bf804681c304a405640a19a6212546a7408d811a038496380a081c30074069c00d26b1023601d800d03e2119c02b929b037e3d4c06990f3011a00540708acb0daa0ea412997dd2365038600681f101b21b52069c00d00761a4a050c00d011a09944fa801b04fe028401e8239125a057c69584f300c5028600d800d011a0384879873f0b42081c104820b0142238406940a1801a023413c82f9003a006c879807b072e2634a9380a105ae18fc46c40e180361cb439381af0b4208241cb807b2c41034e937932703e9034600684c2819b0c7c7a440c3801a4a6a057c2d3018a290a050c9d311e9021e00684c8810b00340d140758e623a8a039c0bf179d014e075872121ea1f1c19e867c803f014c00f4065abc626aa027c0bf005901262d98253214900e600d93ff1232174a017c053051500160b38169000900a68af828a804722fc7674013803607aa006c013010e00340148039072e0e7401780650046013c04e915706a2094416e812505fa38a4024813f0a423452011c023005200e405281a10739019601c801300520294159800d00460a4c01c802f002600a405282b30046043468a91d52315013e01c839d005202940118284805f004c01c839d072e00a40428023168a239c125802f21b5012600980cd01a600a401c8085010e008c04e81c7005e1b047148251121e4de201cd315005206f4011828a805300e4009804900520da455381ed001a008c1458065050100e6014802300262a9c1b4959d009200bc0f68039010e0034a32836506c6013c181907b12a64a7a027c01d03725572024cacb005100e601483a9003a05740068df4805f05e405740138072004c014c023059d004e34b80290026008c01c802f088a12ec024926102061d7447787e90fc21f9c3ef914710ae013c8f4817d19ee36e46ce8b6107ae2cf408e8be91a5e583403a8ca6809f00e40098126809300e434b80290092013c890801d0aea2ec44438a9c809f038c01c802900262c8c68b8dd107ae2cf41f78dcb0fd21e2c00e80132a76038c0148d1707ae2c8c1108edf175a03143648909038237342b181e9032e47fa024c039005e12ec34b8029010e004c024804f27d61f843f3914710ae01cc324978d2dea486433886531b7e32b43058bf111ce0e5c7ac407380521cec25d801300462aec6348c7f04420e2c0708bbf0c06547c14288c9181d013e0248029002600741ad9544809300e401784bb0052021c890811b0aea007402483c91d760f42024c2291206273454b8887173900e60148013003a35fcbb9802d00722482017cf530d2e0da41cb801d00e6004c797802923d200bc260808700924a4c25680a08093004c797802923d200bc5ee88ef0fd21e2c3f2877b134e03440278b3d1a1a01246d6407380263cbc01491e9005e2f7447787e90f161f943bd86a50d724ec44d380d1009f02ec6dc8049818a532a01cc35b005a0f6c6a54029802600a457e801d007235f462780871ace192475980130052313c6be8d670c92007433580871c12393a014c02902060124083804900522ad457f86490e72021c00e8145159e2ad45488e0907ba15d40628e910f1a588a024c029156a2bfc3248acf010e00340098023009200747978a91135e15d432c80fd15ea12ec0618af080932ad457f8649010e3aca014c02900923344014801d16ae305466e8223010e003400980230c92) (ReplayFast.packedGroup 6 0x2c468f80ad037e043a08cc0691ad2347c08d84b91aaa07546b5410f9a721f6c00b406b80d2493c08780ad05be040c04a834d1ad21d9440687690fa21dec03582651a3e14ac034811b02d6052c8b88d550972357ca26953f25da35aa087cd6902020254081806904e235940ce834d0eca347c08d816b0e9603b46af84b91aaa07f46b54101a49e01a2045c4b91abd01ae1b8808a80d335ac08181191ac605b46b3811b010e35a439c82270b3620ec8588835101a20e43e888230ef6043c1328069088a4c440988d1f06f654a497083470d9e013408084cd00d604ac97f820523b904c60878069192e1fec0834119820601a464b8d671ad6041c137928d13e6347a087cd6702362f6c08181191ad501a66b4811b1ace26a4081865b01d6089ca92808311fe50fcbbb802f106a2104034806b228e458c33e862b012604c4018c19f021e00c2098d78b0e964f2400287aa821f03ac0cd8199073501de3158093004e01dc20087550eb2431442182bd06021dda04cc095002e053c2798b46802f07d405d8cdd0e6607e40b18cd5034200745ab821903ce127c0078cdd0cb203b466881e3017e15dc2f5857d11c2305413483c919822b3ca2a815d021e066c7128017013204c20fcc1e7093e03420b1c1e7093e078c0b181f5803a2d5c0d08cd1017e079c66e80ed19b61ce411641e799a6079c25c8cdb19a6079c05d81a1159e0464a708bc7107220d4411914703ea0ce41cb885e83eb2f1c6698cdd034232e40fa87fb2e06320a0fac44519a632e421493112c86335a0f9c6090e6607cc4318875225e39d20f9c76f0f022f0410192a083cf337405d8ccf03422b3c4d081fd190632e43fd931c83c7068466c8cdd19a2334c5a0880d106a511466d88150ede493c0398b5683af03b448841c5833a450a0b1c0bb034209c466b8acf19ba437c5e3816319a612e466789a103fa320c3fd8cb882c71604567827119ae1a9c0b681a101da19641fc820723ae058c23184cb104906fe1f28a34835b0a6416a4185888a021a0c0c1890afa040c56d807323821c4a0bdc17b1b8503e60ae80f882f70f2c1ec8b7280870f2c1ec837f151d00fe01f804282eb02944254073843201ca0b8c01b05b1033639180cc82df006c16e415b803a324209ec4d7000504ee00d8f9682733fbc09c413791fe05ba00ac015102504be3a981e68087010c3a441058496093207dcb5f08dd033639583108187006cb37409b84620a9a03ec33f068205d201cc01b2a0643dcb2d85ff29b2286a017ca2703f1007e0e6810480270234145400f800601f40098057003e006c7c3813d0036007c0078fa904720b2200fc057003a007c40480c3005d007e381801f0e02177c9ed80850359007e01c864d0bbe006c00f800301a2003c38086f50b420824798809b1596081c381801d2c5a033204dc6e90dea177c25681f5066d003e007801b29e9003e007805780fa000a007c003013604f407d805706b2000c00d809b263a030c12993a70d12003c78340fb8006026c00d84668137006c9d181f30bea0d9410482891a21020e47696fe806705ec04a8c67017a04fa001c0870106007407d80df013604bc132803309e6006c00184e10ca218cc8d982ae8137026c043412390e208042c94033810e075c04d801d00661fd491e81bf026e00bc01e815a805f006c01793148067007407d808500663922009c03b002503ee040808681eb4d9417640e581d61e3a057c4fb04b1025e05786dd014a00d400d801d0526071c0da80df04b659bc16a839d050a061c1e19265041e039454d873f012e041a072c2852cde13ecae889c321cd02be01a801b010a00740e381b501ea02bc07297c705aa0ac42d8839504be552a072c0af010a00740e380a5006a006c072873f048e5f1c16a828524e2229a07cd4551b863b3a072c0af010a00740e380a5006a006c13782472f8e0b54368828481a7118404340af803a06d407a8378812f12dc2168086806b007401a405d82e2071201ac3c9016206d40e980df0566324498e809901a6025c148947721c24c6404882850b564f146a180352d46017405d80af01ca027466e40e58e6e220c9138ac0815f04ec04ec6091f2900d6a3b8285048a4c64756826501620da46a1803500ba32146678719032d025e04c80d3263a099464880df0566006c1b480f90246060407d80af0d2e09d404b8f751f3e37dc7be8ef52fbe13740a58b58812f03e409180e501f20264069931d024602bc04b8285038e098cae885fd013903ee04c931d0246034c07c8285192206d40e380fb012e061a057d31d024602ba0c0c099263a048c06980f9050a074c0728a7a824703e404c80d32ded03e664880df0132034c98e82b3038e006c05280f92d4a09942eb961b047e1e843d98df5081e3dbc267841081f34c7405280af99220bfa04cd31d04ca324404c80af014a0902057c117013302640e381b503a6037c648931d03c60a4404880af02aa0a140c38ead01be0acc148809104ca113c01acdf3006a168c7a0823b1ef502be13282b300360b7c05780f90302377474c8eb1024643f20c0ca2b006a08fc3cc90c529023c7207ccf231d663e24515803510b90266222931d01be06d400d80f9015e3e5c04bc2df0162074c06f82b319224c7413281851bc65f7c2478df5012e1c1478f4097a422586c11f8799218a)))) (q (q (ReplayFast.packedGroup 6 0x51400e807b0e063bd416282b906423c4c0e98e3a80d300741598069015250840ae95a7001a146c007851d01b224f40818387011d02a60348ec901520c5c1938e9f00f63b3a054cbeb00d3006c159803300d22a82019c01d007e00ca047c1cd21f602ec00e8b85017a05241ee82b31c923d84a358eac811346fc0e74085848a343a033c0250cc9019601280d900364a42031c22107ea1f943bd819280c3176cb78403ba7ae07ba00ac0150e0a1c0400e8061020e129c0328207041a512c177808920e213cc28b803b04d6018a032c061003a06a40308107094e007403c87050e0214fc03288df0456019c0bf824701a5019e00a807900c2041c253853f0e0a019446f822b04d6007438080df1a560e4c141828525d20214930406580c2007438287010ac64f5c2c7907105aa45cc28b808e80c301e48ab857d0b3e5edc03284a700c202ac1094065802a1c04382857d27ae0b5401d801d01be41c403c82f501524ba47b0806500ce00ec135801d01be09842318ebb0182172c0428282815309acb51828511a22eec0128460807700ec0ba406589720192044d56b020d005637b86eb22f201e4b8691570e0a1c0400a86a10b02161c28b858d17aa041c2538087088a1a8427984af20e20b5406f8089235a0312044c157014a443405440158dee1bac8bc807922ae1c143808015216a02240438107003a02d4064835913d2091c0ab40c98e0a01e437b86eb22f20054044801d016a42d43808e65019227a412382dd038e025ca1840c98112041c25380790dd61bdc0fd8e64816b1bac38287010ac6472c83882d5011f037c1e8849301a9022668a807922ae1bdca2586eb22f215f42cf93d708f2040483c835d055501e625480792c3d00562f1979303ee002400a4085803649aa01fc15b003a00fc0ae40798afa041a01fc01b0a3a146c01f80d90a3a058201fc01b25c9009608c8025011e0bcc03c848d1f063e644c4890b124e3e347bd8679007e0b14042403f931237cc01f845b2806021c2d4859f2896451404440858bce171c22884e726fe1e6203cc117010a3922012c117010a39240479793004a178c28b841725d2045c04282f30b8e190c246844f25ca5a7c6f980791f063dec9cf864513120fec2f395050f32210c7c680b509a9023e08b808500aa3922042c07f006a007406d407f80fe116c2e9407f83e2174a034c2b30109015624a8f92808b0b7400e8ed100670574006c0c9003a037c0228069246a00341e4805500fe00cc0438445000613cc0478f9501c60b043058f930a323d92019c087088a037c2798033073239447238e4b0cf2146434d8e4080ff051408d890301c60b0403f803302be31ec0e28c7e8237000c047407f8c06021c48180e305821ccc0838455095e01fc128816718ee303c075819480ff038c3c693f50cb63032022c0c9010e11140018f97246a007406f800d00aa01fc7248033070a0cec195899f01ea0b040228f9c81eb2e2c472407f810e000c06f8e3d006659fc01d807f0c2e4c52064c01d0e7e161c007879e80d3006c7cb8055003a0324034851301b2392407a8f9280d3015400e8069064a3d0c24a80f58582025410b8569017a0432064c0550a1e350c034d15504de4442006cf69001e1c4414f85630192007407a8f9706d23cbc08d800d11de1fa441e8d2b1206038c4f08250801b01a4006821082370b1c1ad821100d103d672883311c7d01562c086db00aa3a14001871080ab003c07a805502360bec1cf84f328d61ec208dc58113364c2417d40558b0201547b4801b0e21015636d858100aa385c9a840f581ea046c88740f58b02350c7688beb169203d400d834b076a249408382fb010e06cc209822f022e242c819411b8b0210242944119801e3e5a06ec3d901b9045600e8b74822303ac01740c58bfa483a060c179177a04545d940a7802200640539021042501e66f984e71ef50036060800d018a463408e4047808e2b5403c8af4809f013c0e6410f9d1a3a1c72a8e7f02223a22080d44b14965d3c10940998e761e8a045c98501b202b2035d31d00d2493c04a806b1ac635ac081816d011635ac6b4873300d6358c081816d00d2493c04a834d0d4e046c97d84cb01325d046b2819d020212e46af80ed0cb24a1c2a490f4820301a40358d63020635ac97d84cb01325d047c084211ad2046c6aa81bb03be07f46af8d1f0212199c50393d7259d0266034820701320fe40564099840e01ac6b181031ad601a435381e111b63592045c8270f02077400b406b811601ac04c408b97b6040c6b48d6b2d5e022a035c103021e02b46b5806b21ce132c08080950296047c08c8787103a142434c80168233046408fc0690e7e043c056806b2526015c08080950d72158c2b685a11aca081c36d83b511c206ac03d9798823335ac08780ad020202540a5806b00d2439c08c801702ba384c778857d023d046604a834d1a72172c8c8410f81ae01a204ccd691ad6040c035811b1aaa06ec0f983691755022e034811b103607cc045406b80d2493c6b4809500d6347c034810f015a02646b58d650e66040c0dd889b00ae1a5c1da410f80d2035c0dd4099812a046c0358c9701d6347c0818f3302d6063a045c08b1aa901ae080806b1aca01a41388099015901ae034811901a2035c08c8101012a046c035834d1abe03b408980bd188a) (q (ReplayFast.packedGroup 6 0x12e4004800f28aa00647a9802d008e0e041c683db03022ac40d682568033010c7a940158012004c38293a6802700240058019002602b400a87051be90056009800b249e0c3c00a802100d602541ad83db183100860048103001602b4927809506d212e42be856302e201f4035828d01860694069834f00410056007800b012d004e98e80190012493c005859f004a003c00a849902aa11840e384b90afa1cfc1cb960d04fe042c87395eb0b6621842a281d90025009600c84b9001215f42cf8035093201e415a80ab08f63cec0534019804a113c00592db06d20064927800900d2003c2be85630016054c77080c11bc23bcc34b85cd08950066004924f00d20da4007857d0ac6002c38280bc80271c2c36690c103d202b400c81b528c63b0400940158012005403c842505690066685900903d21c2c20386cd0666004e5ae81a31a0a075c67e4009801e0064004925700261cfc38786d92586002400782dd0031004e00c80090016004c470892b027a193c068866701fd004e00c80090e7e004c014813d0c9a193c0688667251a56540978929007100a6004873f0e1e1b5c92b84fb0e2200a400980190016493c35190b50bc600ec9eb829b048e0b7413981b503d6033c0338075177100ee004871100161cfc38786d70d46178c93780290026006492782db160e2a9c5f1816480530e74009c0190012493c009801b0e22091c05291248027006401d815100121cfc92780130102422c38884fb048e099c1454013803200ec0a880090e7e03440e486670c36099c0094019801e0024005873f249e1c44470870f24de495c43086d70466178c07e8019001a06c4150401981be3ff2004c00f0012002c863924f006a58cc0708eac801300240058f5300324b6c08b8287154d00660288f5300161cfc00c802901920ea2014cf530012540c56540199ea6002403d835f1595002600494f48023516405d40098e7e595c39f801106c601ec38486d90dae03340049315046a01fa004c01106c601ec39f8709019a002c1da9641003200a420b80d10832169c003800904be4c9c02f8a0680530d8c03d88b3155a3d4a00cc01106c601ec00583b52c82006439f8253043e002c92785e500b6037c0454019801646f40144011a62a09141e4800b249e092c008801f0486095c59380eb0cb619f43e291470eda1f8408991ef009e01aa008caeb0022178c00c80518016431a00cc26506b23b247cb96671eaa2cbc7a5401195d61acc351800ba49e161c00886a1001612e41fc800f042a082400c83690daa2b2c0e68aa7009e011c02886ed00f60d7c7988363048a092c396825705d61d945e74051802200645538acb06d20fe4104800f0d42161c0a0926f2b7606ba00cc00b07f2085406b84b900221a5c9278019012a01ac08180c50fca1dec437805100b236c46d78cf31b3604a402a86c70e6e032c07689d70c0e112a02ccb3d02da36ec09f80fb1b4101566d78d9b053a04a2028c10303b6064200cc00b07f2081c008800f01ae12e42c3924f1ea60064028938500aa06d401a955080ab003c2c380d880a3148464894211ca50066008800b1ea60e7439f8587072e02941fc8207001e12e4350869f089e1444ba08019006a13ec08280ae80331444227845b0a3a029409d80551d163a246ec8e871c4639f42e384892bfa04b473f88ab272211e404880190d520d4c3128e5500a238b2005c0651ea600442c3800b00b2003c13496370e7e1684104808d00ca1a849278acb009e270405490f71e620d8c902976124de381c02e9722811b0194952400b80b2019400886a10d3e161c279924f21c2405c9a3800f001609a418992a5018e003c480811701a2127c04684a71ea6013c087408d9a46013c7a940658022029434f86a101a207042c3873f011a0e741cb8105050901662c3924f01be0034121910d00ca0162008c5870e7e003c92780110f3d016603580c501c63154a8a8c668023003c9278587014212e439f85a10416082438486d70db209a4a238aeb124a004402d80db0202087c29d85e510fe13440128d431f2a33e499a8ce08023493c2c380a109721cfc38486d70db209a4492928d00222d0c2c3873f0b42082c92780590132088c148877480b30e5c0de884a8023511c44680d505ae2364004801119c60162080d205096e11fc3dc94210a45036e2d384370bfe160c3dc84b68143161c39f87090dae1b643888925249e034423c83f901ae082c446811708b6104c20a80d501b6006416b83b7224a253c95281cb154e028409940db89e2056429140d5836a324444c40c98e121a3c4594043805a43ec02180c881a7049c086837f074d03261e78acc812f493c04a834d00d606d483980df02062b0c36a8ec9018a00d43f2830f034a1dec2e5915b14d2025c67940c5a7565a246dd40c18daa02f608180ad249e0254035807d1dce0f240c681ff0e7636ea05ad24f0daa059204cc79f0e221c24a2382d705f20eda03ec0ad020602540a5806b0b9606346dd813f1aa60262029c65b01d601f4029407f888a003403f91ba8153086c1af85871a29028e2a780a3269e0b349af863f26ea525a047d633020501a62c380e0801b003400e82b302ee007415980df1c9100360078069003a0acc047800d1d3a3e5c32480ca811f01a40478329003a0acc1978f490036037c695408f80d2) (ReplayFast.packedGroup 6 0x146c09c8037064e55e47ae401380163da4000400ba63a00740058013000206e4019401380160574279800b00120a04024828b04ca0034000800f22023e5c09c832b0026111403d80f480275d2c7cc400b80f6002a004c0090002004c00f803f1ea60c9c7b0401f8012006600080179ec20cbc7564015816e3d4a009c0090002004c007815b0089004e00480119da20002004c00908b60042004c00d039600442228009007a005401f80132fbe13cca69866c8027004c0048015007e3ee40004015802600047a983171e81004e0088445001a072c004803d125e346a004c011088a00340e58f6f2fbe00246f14011802208e42d18000802301ec11c800ba46a0002004cead09fa015c267926b0a06028c7c64005813e41aa001c797004500060048005000202ec00b88870311000600e80bb002e00144438103000a00440018001001604441138495287d002e5a68575190d000600880170006001405d8887001600048598ac08017000c00b8011000a44846938227001a00845a640018176000c00b8011001a001405f8c87044e196c41091b5002a349c8908835107620f41e78375228e215c00040038016158c00c80050006005c98e8087047a041c2228b6f125204248df80bb110e023c00c801d0ac6004c00680050006074c148871106c200942ba8b5c8017002c0028011236a21043f58017154e2432005c01f000a005c890836900150096350869f129d007e0128005002246d442087eb003a2d4c00c8003002e349cbd283c9003d0096002801722420dd405d4019801a352a009c01d004a001400880170452458442087eb0032004c0928b4d121a0da405d837d06ea2ca40058b52804b00142b8801305e1006600280190ae2004c0088017004a03ac114865b2406020c9f6943f005e20d401385c7228e03c48b14025803a049200cc0110cb6004c00680050006005c1149121231a5a748b083c9106a451c00c8021004a498c17240258c06001400b82290022196c122826d02e6009405d90fb2ae65e8c0cb402586d20a1a010d161106a451c41e88410cb6471cb4e87392166012c92d91630cfa02e41d183a501ca212402981830d7a0e443ea93c88033001400880170452458441a914722420da4006816900320e22009c0130175000639c865b10ce50fc30386bd1092189c3258851218a1e940108297000203bcaf682e880430b9c17280f30491006632d804b2eee485433e40158c0a195c9fa4013800a005cbd4801706fa57a400b8015000a0874008857322c221043f581b70026008495f83c9003206dc059402186d2005c002800323d60f241e7800b003f06b465b4013802e0df487d8005043a00442b99161107642c4006816929622acc03980130ff6306a00cc5cb024e257409b8c86802700142b980110e720a3c05f8a05002624e409180e701d200ac0a381850801005600280152f52005a00ac375002d00460088016802702fc116401195be02ec44380059afe0012005c7fb049641a40e74005801a308c0088d170316005c39d890d000a322c00582550402080c0768cff251a46fc90f87fb048a0a346648cbd022a0d22005c18b19ee02fc00e8b62800b004c0c58d17002e24343f388570fc21f5c8a387e90eda08940068c230022099400584451ea625b432d80eb0fda4acc433867d290e009c14680930c56171c2f4804d016205c400a807700321d2c0b5800501ed006633e804d0126009c0184015831602fc1f48b628027000c7cb40118316345c5e680170e762b7403680628017005c6748d1700162f34306818b00221cec112807104ee0214645400b801600447a98d170316005c39d890d07c222b498280b119fe080410180eb1916093c94680890ff63324122816f051a32f41e483488023062c674806f15b9002e0068c22801300242cf884500121cfc0098011003e002c38286eb00c20064767400b8042004400f8ec9002a00240098117001e002c39f8f91081a009468586d4804b0024007857d0016493c06f81b514d207942754021803e005400880090026045c007857d0b3e002c39f924f0e5a42d47c8977d23525edc0da8d0b0169007e0098117002a02946fa4015801e004c008800b015a005408b801f006a1b2a00fc0150026003c008800b073a09ec1cb80a50c06493c7738ecf01f22d0c13e8d5102f6258468140158022002c1d48ec880230054008800b061100460088013022e007c0be8f90803f002c0098117267a37d200ac013014a0da400884b9249e002c0f68e9d001201a408b86030afa1cfc12194550efe2d7c329865b075600547c88cfd162e05245cd4015ac820de4aa44011a49e002c74e80130c0600242be859f0e7e034400883f10756196c00a836904861dfca2a4015a49e002c74e800901a2167c2be873f00220fc41d5865b2c820974009860321ee3a74121945515961dfa008c00b249e08dc0f6800900d2004c08b856328aa00446eb88831f222c7c57b8ad71532090c06e40138016493c0098ead046e3a7404e8010802700242be85630016493c25c8013002a007c00c830f1d9e0044a2a8f53004200b409080468033493c005801f097200242be80190176004476486d5005a011c1ec81c31af50066927800b003e12e4004857d00323b2436a802d008e070c0108017070e2bea010c381071a2b6a00cd24f0016))) (q (ReplayFast.packedGroup 3 0x1e7a08003a63a000c08b8009034e0a2a001c003000e00fc000800b002d001e000800b000d000e98e800b0002000c004828104963da43d68014800f3d841988f9880074c74000800f0036002c004801309e6000c14280a5003a002414280a50021000e2798001118e0d2c34e92b7000604d468d8007030d007609a8f390089004e0078013007e04d4000801b0016074402240138002003c0058013014a3b42009c009001a0994000800f00160a144f68e072fbe004c1978ea48027003498f400f803a4c7400580090516003c14085f504ca000400986890bb638c40a6814328ca0054a08809b1f2e01040ae800d09e6) (q (ReplayFast.packedGroup 2 0x2001c001000a000c6a180a51f8d00260019350800b00140008003001200fc8c240098032001601a800b007e0014301801b0002099400180091f2e11a47dc96f710a9001601a800b007e00240008007064637e400581450b9a00341b48001000e0c8c225803f00360994823890b0009002e00080030b45) (ReplayFast.packedGroup 0 0x131d0002000c7a98317000d000e001803f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37059 : (runProg 6 (evenMask 217) (s37059,get4 s37059 0) p37059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h44 h76 h82 h88 h90 h96 h102 h108 h120 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u18 := (R (R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88) u108 108)
  have u104 := (R (R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37059 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R (R Z7707 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z732 15),Z4658,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5308 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6840,Z2645,Z2645⟩⟩,⟨⟨Z180,Z3885,Z180,Z180⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4870 u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1923,(R (R Z5415 u120 120) u124 124),Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z7012,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4190,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1254,(R (R (R Z5010 u76 76) u96 96) u124 124),Z1254,Z1254⟩,⟨Z2153,(R (R Z5564 u90 90) u124 124),Z2153,Z2153⟩,⟨(R u126 Z3220 126),(R (R Z7308 u24 24) u88 88),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z567,Z4438,Z567,Z567⟩,⟨Z1407,(R Z5144 u96 96),Z1407,Z1407⟩,⟨(R u126 Z2380 126),(R (R (R Z5750 u96 96) u120 120) u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3439,(R (R Z7540 u24 24) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z7744,(R u65 Z32 65)⟩,⟨(R u15 Z764 15),(R Z4716 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1765,(R Z5335 u90 90),Z1765,Z1765⟩,⟨(R (R Z2698 u120 120) u124 124),Z6893,(R (R Z2698 u120 120) u124 124),(R (R Z2698 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4026,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1058,(R Z4921 u76 76),Z1058,Z1058⟩,⟨Z1990,Z5466,Z1990,Z1990⟩,⟨(R u126 Z3008 126),(R (R Z7083 u24 24) u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4272 u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u18 Z1296 18),(R Z5043 u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2184 u108 108),(R Z5601 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7408 u24 24) u88 88),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4504 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,Z5174,Z1452,Z1452⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z5794 u102 102) u124 124),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3495,(R (R Z7565 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R (R Z7787 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u18 (R Z888 u17 17) 18),Z4761,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1815,(R Z5360 u120 120),Z1815,Z1815⟩,⟨Z2750,(R (R Z6949 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z263,(R (R Z4086 u76 76) u102 102),Z263,Z263⟩,⟨(R u18 Z1093 18),(R (R Z4952 u76 76) u90 90),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z5521 u90 90) u96 96),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R Z3092 u44 44),Z7106,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4328 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1351,(R Z5079 u102 102),Z1351,Z1351⟩,⟨Z2295,(R Z5659 u96 96),Z2295,Z2295⟩,⟨Z3317,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z692,(R (R Z4542 u96 96) u120 120),Z692,Z692⟩,⟨(R Z1495 u95 95),(R Z5206 u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2538 113),Z5839,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3536,Z7611,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R (R Z7843 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z967,(R (R Z4815 u90 90) u96 96),Z967,Z967⟩,⟨(R Z1868 u108 108),(R Z5385 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2847 127),Z6980,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4138,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1141,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1141,Z1141⟩,⟨Z2116,(R (R Z5542 u90 90) u102 102),Z2116,Z2116⟩,⟨(R u127 Z3163 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4392 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1389 u95 95),(R Z5110 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2347 u111 111),(R (R Z5718 u96 96) u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3378,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z712,(R Z4602 u102 102),Z712,Z712⟩,⟨(R Z1526 u62 62),(R Z5268 u102 102),(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u113 Z2573 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3614,(R (R Z7655 u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R (R Z7718 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z743 79),Z4676,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R Z5318 u102 102),Z1712,Z1712⟩,⟨Z2664,(R (R Z6858 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R Z189 u76 76),Z3982,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1021 u88 88),(R Z4905 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1932,(R Z5424 u90 90),Z1932,Z1932⟩,⟨(R u113 Z2947 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4216,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,(R (R Z5021 u76 76) u102 102),Z1277,Z1277⟩,⟨(R Z2159 u44 44),(R (R Z5569 u90 90) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3224 126),(R (R Z7357 u44 44) u108 108),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z582,Z4456,Z582,Z582⟩,⟨Z1411,Z5150,Z1411,Z1411⟩,⟨Z2387,(R Z5756 u102 102),Z2387,Z2387⟩,⟨Z3455,(R (R Z7544 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,Z7755,(R u1 Z37 1)⟩,⟨(R u15 Z768 15),(R (R Z4737 u76 76) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1788,(R Z5341 u96 96),Z1788,Z1788⟩,⟨(R u49 Z2706 49),Z6921,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1070,(R Z4927 u76 76),Z1070,Z1070⟩,⟨(R u104 Z2006 104),(R (R Z5478 u102 102) u120 120),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3025 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4286,Z406,Z406⟩,⟨(R u18 Z1302 18),(R Z5059 u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2188 u108 108),Z5610,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3253 127),Z7434,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4519 u96 96) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1465,Z5183,Z1465,Z1465⟩,⟨(R u113 Z2526 113),(R (R Z5799 u102 102) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3501,Z7577,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R (R Z7803 u44 44) u108 108),Z88⟩,⟨(R Z941 u17 17),(R Z4770 u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1822,(R Z5366 u96 96),Z1822,Z1822⟩,⟨Z2769,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z272,(R Z4098 u76 76),Z272,Z272⟩,⟨(R Z1100 u24 24),(R (R Z4964 u76 76) u124 124),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R Z5528 u90 90),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R Z3096 u44 44),(R (R Z7113 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z471,Z4354,Z471,Z471⟩,⟨(R Z1366 u31 31),(R Z5085 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2312,(R Z5673 u102 102),Z2312,Z2312⟩,⟨Z3324,(R (R Z7501 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z696,(R Z4554 u102 102),Z696,Z696⟩,⟨Z1500,(R Z5225 u90 90),Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R (R Z5850 u120 120) u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3553,(R (R Z7625 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z146,Z3848,(R (R Z7847 u44 44) u108 108),Z146⟩,⟨(R u18 Z973 18),(R Z4820 u90 90),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1886,Z5393,Z1886,Z1886⟩,⟨(R Z2855 u120 120),(R (R Z6987 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4154 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4987 u76 76),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2130,(R Z5547 u90 90),Z2130,Z2130⟩,⟨(R u126 Z3208 126),Z7150,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4404 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1394,(R Z5118 u102 102),Z1394,Z1394⟩,⟨Z2352,(R (R (R Z5722 u96 96) u102 102) u120 120),Z2352,Z2352⟩,⟨Z3394,(R (R Z7521 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨Z716,(R (R Z4610 u102 102) u120 120),Z716,Z716⟩,⟨(R u126 Z1546 126),(R Z5281 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u49 Z2598 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3618,(R (R Z7673 u44 44) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R (R Z7725 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R Z4684 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1737,(R Z5327 u90 90),Z1737,Z1737⟩,⟨Z2670,(R (R Z6874 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨Z194,(R Z3996 u90 90),Z194,Z194⟩,⟨Z1038,(R (R Z4910 u76 76) u96 96),Z1038,Z1038⟩,⟨Z1942,(R Z5445 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2956 113),Z7032,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4254,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1285 u90 90),(R (R Z5025 u76 76) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2170,(R (R Z5575 u90 90) u124 124),Z2170,Z2170⟩,⟨(R u126 Z3228 126),(R (R Z7383 u44 44) u108 108),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4478 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1418,(R Z5159 u102 102),Z1418,Z1418⟩,⟨Z2454,Z5761,Z2454,Z2454⟩,⟨Z3462,(R (R Z7556 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3747,(R (R Z7761 u44 44) u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4747 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1798,(R Z5350 u124 124),Z1798,Z1798⟩,⟨(R u113 Z2731 113),Z6935,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,(R Z4052 u76 76),Z247,Z247⟩,⟨Z1075,(R (R Z4938 u76 76) u90 90),Z1075,Z1075⟩,⟨(R u104 Z2013 104),Z5490,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3056 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4298,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u18 Z1306 18),(R Z5064 u102 102),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2229,(R (R Z5623 u102 102) u124 124),Z2229,Z2229⟩,⟨Z3264,Z7445,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z659 79),(R Z4526 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1479,(R (R Z5190 u120 120) u124 124),Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R (R Z5805 u102 102) u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3517,Z7584,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R (R Z7811 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z951,(R Z4788 u96 96),Z951,Z951⟩,⟨Z1847,(R (R Z5370 u96 96) u120 120),Z1847,Z1847⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6958 u24 24) u88 88),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z284,(R (R Z4110 u76 76) u120 120),Z284,Z284⟩,⟨Z1122,(R (R Z4969 u76 76) u90 90),Z1122,Z1122⟩,⟨Z2090,(R (R (R Z5533 u90 90) u96 96) u102 102),Z2090,Z2090⟩,⟨(R u63 Z3137 63),Z7125,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z480,(R Z4364 u124 124),Z480,Z480⟩,⟨Z1375,Z5095,Z1375,Z1375⟩,⟨Z2328,(R Z5691 u124 124),Z2328,Z2328⟩,⟨Z3335,(R (R Z7506 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z704,Z4576,Z704,Z704⟩,⟨Z1505,(R Z5236 u96 96),Z1505,Z1505⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z5869 u120 120) u124 124),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3575,Z7635,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z160,Z3861,Z160,Z160⟩,⟨(R u18 Z984 18),(R Z4840 u102 102),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1911,(R Z5401 u124 124),Z1911,Z1911⟩,⟨(R (R Z2882 u24 24) u40 40),Z6993,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z4162,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1171,(R (R Z5002 u76 76) u96 96),Z1171,Z1171⟩,⟨Z2135,(R (R Z5552 u90 90) u102 102),Z2135,Z2135⟩,⟨(R u126 Z3212 126),(R (R Z7163 u44 44) u108 108),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4410 u90 90) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1399,Z5130,Z1399,Z1399⟩,⟨Z2359,(R Z5732 u96 96),Z2359,Z2359⟩,⟨Z3412,(R (R Z7527 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z720,Z4624,Z720,Z720⟩,⟨(R Z1629 u31 31),Z5288,(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u113 Z2622 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3633,(R (R Z7681 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3701,Z7733,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4704 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1760 u102 102),(R (R Z5331 u90 90) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2694 u120 120) u124 124),(R (R Z6887 u24 24) u88 88),(R (R Z2694 u120 120) u124 124),(R (R Z2694 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4014 u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1051,(R Z4914 u76 76),Z1051,Z1051⟩,⟨(R Z1946 u40 40),(R Z5456 u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2981,(R (R Z7068 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨Z380,Z4262,Z380,Z380⟩,⟨Z1291,(R (R Z5034 u76 76) u124 124),Z1291,Z1291⟩,⟨Z2180,(R (R Z5582 u90 90) u124 124),Z2180,Z2180⟩,⟨(R u63 Z3234 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4494,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z5163 u102 102) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R (R Z2478 u40 40) u47 47),(R Z5789 u102 102),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3488,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3760,Z7768,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z882 18),(R Z4754 u90 90),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1809,Z5355,Z1809,Z1809⟩,⟨(R u113 Z2739 113),Z6942,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,(R (R Z4068 u76 76) u90 90),Z258,Z258⟩,⟨(R u18 Z1083 18),(R Z4945 u76 76),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u104 Z2061 104),(R (R Z5510 u90 90) u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3063 127),Z7097,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4315 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R Z5074 u90 90),Z1341,Z1341⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z5654 u96 96) u102 102),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3272 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z688,(R Z4534 u96 96),Z688,Z688⟩,⟨Z1490,Z5198,Z1490,Z1490⟩,⟨(R u113 Z2534 113),(R (R Z5812 u102 102) u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3525,(R (R Z7592 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R (R Z7834 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z962,Z4795,Z962,Z962⟩,⟨(R u104 Z1856 104),Z5378,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2814 63),Z6972,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z294,Z4122,Z294,Z294⟩,⟨(R Z1126 u88 88),(R (R Z4973 u76 76) u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2110,(R (R Z5537 u90 90) u96 96),Z2110,Z2110⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7132 u44 44) u108 108),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4384 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,(R Z5105 u90 90),Z1382,Z1382⟩,⟨(R Z2342 u111 111),(R Z5713 u96 96),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3353,(R (R Z7510 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z708,(R Z4595 u102 102),Z708,Z708⟩,⟨Z1512,(R Z5258 u96 96),Z1512,Z1512⟩,⟨(R u113 Z2568 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3591,Z7644,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z173,Z3868,Z173,Z173⟩,⟨Z1004,(R Z4859 u102 102),Z1004,Z1004⟩,⟨(R Z1918 u102 102),(R Z5409 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),Z6999,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4174,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5006 u76 76) u96 96),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2143,(R (R (R Z5556 u90 90) u102 102) u120 120),Z2143,Z2143⟩,⟨(R u126 Z3216 126),Z7168,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4428 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1403,(R Z5138 u96 96),Z1403,Z1403⟩,⟨(R Z2374 u62 62),(R (R Z5736 u96 96) u124 124),(R Z2374 u62 62),(R Z2374 u62 62)⟩,⟨Z3433,(R (R Z7533 u24 24) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z726 15),(R Z4640 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5295 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,(R (R Z7692 u44 44) u108 108),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3661,Z7708,(R u1 Z9 1)⟩,⟨(R u15 Z735 15),Z4660,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5310 u120 120) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R (R Z6843 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z183,Z3886,Z183,Z183⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4871 u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1929,(R (R Z5420 u90 90) u96 96),Z1929,Z1929⟩,⟨(R u113 Z2940 113),Z7014,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4194,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1259 u17 17),(R (R Z5012 u76 76) u102 102),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2154,(R Z5566 u90 90),Z2154,Z2154⟩,⟨(R u126 Z3221 126),(R (R Z7309 u24 24) u88 88),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z573,Z4442,Z573,Z573⟩,⟨Z1408,(R (R Z5145 u96 96) u120 120),Z1408,Z1408⟩,⟨Z2381,(R Z5753 u102 102),Z2381,Z2381⟩,⟨Z3451,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7746,(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R (R Z4722 u120 120) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1770,(R Z5336 u90 90),Z1770,Z1770⟩,⟨(R (R Z2699 u120 120) u124 124),(R (R Z6896 u44 44) u108 108),(R (R Z2699 u120 120) u124 124),(R (R Z2699 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1059,(R (R Z4923 u76 76) u90 90),Z1059,Z1059⟩,⟨(R (R Z2001 u40 40) u47 47),Z5469,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z7084 u24 24) u88 88),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4278 u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u18 Z1297 18),(R (R Z5051 u76 76) u120 120),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2185 u108 108),(R Z5604 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3248 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4506 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1455,(R Z5175 u120 120),Z1455,Z1455⟩,⟨(R u49 Z2518 49),(R Z5796 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,(R (R Z7566 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R (R Z7788 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4764,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1817,(R Z5363 u96 96),Z1817,Z1817⟩,⟨Z2753,(R (R Z6950 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z265,(R (R Z4087 u76 76) u102 102),Z265,Z265⟩,⟨(R u18 Z1094 18),(R (R Z4955 u76 76) u96 96),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R Z5522 u90 90),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z3093,Z7107,Z3093,Z3093⟩⟩,⟨⟨Z455,(R Z4334 u102 102),Z455,Z455⟩,⟨Z1355,Z5080,Z1355,Z1355⟩,⟨Z2300,(R (R Z5660 u96 96) u120 120),Z2300,Z2300⟩,⟨Z3318,(R (R Z7497 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z693,(R (R Z4544 u96 96) u120 120),Z693,Z693⟩,⟨(R Z1496 u95 95),Z5215,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2540 113),Z5843,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3538,(R (R Z7618 u44 44) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R (R Z7844 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z969,(R Z4816 u90 90),Z969,Z969⟩,⟨Z1871,(R Z5386 u102 102),Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6981,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4142,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1142,(R (R Z4980 u76 76) u96 96),Z1142,Z1142⟩,⟨Z2119,(R Z5543 u90 90),Z2119,Z2119⟩,⟨(R u127 Z3164 127),Z7144,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4394 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1390 u95 95),(R Z5111 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2348,(R (R Z5719 u96 96) u102 102),Z2348,Z2348⟩,⟨Z3380,(R (R Z7518 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z713,(R Z4604 u102 102),Z713,Z713⟩,⟨Z1534,Z5273,Z1534,Z1534⟩,⟨(R u113 Z2575 113),Z6747,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3615,(R (R Z7662 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,Z7722,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),Z4678,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1723,Z5320,Z1723,Z1723⟩,⟨Z2665,Z6859,Z2665,Z2665⟩⟩,⟨⟨(R Z191 u76 76),Z3986,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4906 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1933,(R Z5427 u90 90),Z1933,Z1933⟩,⟨(R u113 Z2952 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,(R Z4218 u102 102),Z349,Z349⟩,⟨Z1280,(R (R Z5022 u76 76) u102 102),Z1280,Z1280⟩,⟨Z2167,(R (R Z5570 u90 90) u124 124),Z2167,Z2167⟩,⟨(R u126 Z3225 126),Z7360,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨Z586,(R Z4470 u96 96),Z586,Z586⟩,⟨Z1412,Z5153,Z1412,Z1412⟩,⟨(R u126 Z2390 126),(R Z5757 u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,(R (R Z7545 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3735,Z7758,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z786 79),(R (R Z4740 u76 76) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1789,Z5345,Z1789,Z1789⟩,⟨(R u49 Z2707 49),Z6922,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4038 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1071,(R (R Z4928 u76 76) u102 102),Z1071,Z1071⟩,⟨(R u104 Z2007 104),Z5481,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3031 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4288,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u18 Z1303 18),Z5061,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2189,(R Z5615 u124 124),Z2189,Z2189⟩,⟨(R u127 Z3254 127),Z7438,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4520 u96 96) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1470 u31 31),(R Z5185 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2527 113),(R (R Z5800 u102 102) u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,Z7578,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,Z7804,(R u1 Z89 1)⟩,⟨Z948,(R Z4775 u102 102),Z948,Z948⟩,⟨Z1828,(R Z5367 u96 96),Z1828,Z1828⟩,⟨(R Z2778 u62 62),(R (R Z6955 u24 24) u88 88),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨Z275,(R Z4100 u76 76),Z275,Z275⟩,⟨Z1110,(R (R Z4966 u76 76) u90 90),Z1110,Z1110⟩,⟨Z2083,(R (R Z5529 u90 90) u120 120),Z2083,Z2083⟩,⟨(R Z3097 u44 44),Z7114,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z472,Z4356,Z472,Z472⟩,⟨Z1369,(R Z5086 u124 124),Z1369,Z1369⟩,⟨(R Z2318 u47 47),(R Z5676 u102 102),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3325,(R (R Z7502 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z697,Z4564,Z697,Z697⟩,⟨Z1501,(R Z5228 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2544 49),(R Z5857 u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3564,(R (R Z7626 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z152,Z3854,(R (R Z7848 u44 44) u108 108),Z152⟩,⟨(R u18 Z974 18),(R Z4822 u90 90),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1892,(R Z5394 u120 120),Z1892,Z1892⟩,⟨Z2860,Z6988,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),(R Z4155 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1155 u31 31),(R (R Z4989 u76 76) u124 124),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2131,(R (R Z5548 u90 90) u120 120),Z2131,Z2131⟩,⟨(R u126 Z3209 126),(R (R Z7158 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4406 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1395,(R Z5127 u96 96),Z1395,Z1395⟩,⟨Z2353,(R (R (R Z5723 u96 96) u102 102) u124 124),Z2353,Z2353⟩,⟨Z3395,(R (R Z7522 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z717,(R (R Z4612 u102 102) u120 120),Z717,Z717⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5282 u102 102) u120 120),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2609 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3619,(R (R Z7678 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R (R Z7726 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4696,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1752,(R Z5328 u90 90),Z1752,Z1752⟩,⟨Z2671,(R (R Z6875 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z200 1),Z4002,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1045 u17 17),(R Z4911 u76 76),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1943,Z5447,Z1943,Z1943⟩,⟨(R u113 Z2958 113),Z7033,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4258 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1286 u90 90),(R (R (R Z5026 u76 76) u102 102) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2171,(R Z5577 u90 90),Z2171,Z2171⟩,⟨(R u126 Z3229 126),(R (R Z7398 u24 24) u88 88),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R Z590 u44 44),Z4482,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5160 u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u47 47),(R Z5771 u120 120),(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R (R Z2475 u40 40) u44 44) u47 47)⟩,⟨Z3464,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R (R Z7762 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4749 u76 76) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1799,(R Z5352 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2732 113),Z6936,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z249,(R Z4054 u76 76),Z249,Z249⟩,⟨Z1076,(R Z4939 u76 76),Z1076,Z1076⟩,⟨Z2015,(R Z5491 u120 120),Z2015,Z2015⟩,⟨(R u127 Z3057 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4302 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,Z5068,Z1307,Z1307⟩,⟨Z2230,(R Z5636 u124 124),Z2230,Z2230⟩,⟨(R u63 Z3269 63),Z7464,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4528 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1480,Z5193,Z1480,Z1480⟩,⟨(R u113 Z2531 113),(R Z5807 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,Z7585,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,Z7813,(R u65 Z115 65)⟩,⟨Z952,Z4789,Z952,Z952⟩,⟨Z1848,(R (R Z5371 u96 96) u124 124),Z1848,Z1848⟩,⟨Z2806,Z6960,Z2806,Z2806⟩⟩,⟨⟨Z285,(R (R Z4112 u76 76) u120 120),Z285,Z285⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z4970 u76 76) u90 90) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2095,(R (R Z5534 u90 90) u96 96),Z2095,Z2095⟩,⟨(R u63 Z3138 63),Z7127,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z484,(R Z4374 u90 90),Z484,Z484⟩,⟨Z1376,(R Z5102 u90 90),Z1376,Z1376⟩,⟨Z2329,(R Z5700 u124 124),Z2329,Z2329⟩,⟨Z3341,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z705,(R Z4584 u124 124),Z705,Z705⟩,⟨Z1506,(R Z5238 u102 102),Z1506,Z1506⟩,⟨(R u49 Z2549 49),Z6713,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3579,(R (R Z7638 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R u18 Z985 18),(R (R Z4850 u96 96) u102 102),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1912,Z5404,Z1912,Z1912⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6996 u44 44) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z317 15),Z4164,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z5003 u76 76) u96 96) u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2136,(R (R Z5553 u90 90) u102 102),Z2136,Z2136⟩,⟨(R u126 Z3213 126),(R (R Z7164 u44 44) u108 108),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4414 u90 90) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,Z5131,Z1400,Z1400⟩,⟨Z2361,(R Z5733 u96 96),Z2361,Z2361⟩,⟨Z3417,(R (R Z7528 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z721,Z4626,Z721,Z721⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5290 u124 124),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u113 Z2623 113),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3635,Z7683,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3703,(R (R Z7736 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R Z4710 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1761 u102 102),(R Z5332 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2695 u120 120) u124 124),Z6889,(R (R Z2695 u120 120) u124 124),(R (R Z2695 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z4018,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1052,(R Z4917 u76 76),Z1052,Z1052⟩,⟨(R Z1948 u40 40),(R Z5457 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2986 u62 62),Z7070,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u104 Z383 104),Z4266,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1292,(R Z5038 u76 76),Z1292,Z1292⟩,⟨Z2181,(R (R (R Z5584 u90 90) u120 120) u124 124),Z2181,Z2181⟩,⟨(R u63 Z3237 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4498,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5165,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u47 47),(R Z5790 u102 102),(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R (R Z2479 u40 40) u44 44) u47 47)⟩,⟨Z3489,(R (R Z7562 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R (R Z7771 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u18 (R Z885 u17 17) 18),(R Z4757 u96 96),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1812,Z5356,Z1812,Z1812⟩,⟨(R u113 Z2743 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z260,(R (R Z4078 u76 76) u96 96),Z260,Z260⟩,⟨Z1084,(R Z4948 u76 76),Z1084,Z1084⟩,⟨(R u104 Z2063 104),(R Z5514 u90 90),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z3068 u124 124),Z7098,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4316 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z5076,Z1343,Z1343⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5655 u96 96),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3273 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,(R Z4536 u96 96),Z689,Z689⟩,⟨Z1492,(R Z5199 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R (R (R Z5814 u102 102) u120 120) u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3527,Z7596,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R (R Z7835 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z964,(R Z4796 u120 120),Z964,Z964⟩,⟨(R u104 Z1857 104),(R Z5379 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2815 63),Z6974,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4126,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1127 u82 82),(R (R Z4974 u76 76) u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2112,(R (R Z5538 u90 90) u96 96),Z2112,Z2112⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7133,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4386 u90 90) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1383,(R (R Z5106 u90 90) u102 102),Z1383,Z1383⟩,⟨(R Z2343 u111 111),(R (R Z5714 u96 96) u120 120),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3357,(R (R Z7511 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z709,(R Z4596 u102 102),Z709,Z709⟩,⟨Z1514,(R (R Z5259 u96 96) u102 102),Z1514,Z1514⟩,⟨(R u113 Z2569 113),Z6729,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3595,(R (R Z7647 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z174,Z3875,Z174,Z174⟩,⟨Z1005,Z4861,Z1005,Z1005⟩,⟨(R Z1919 u102 102),(R Z5410 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),Z7000,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4176,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1181 u95 95),(R (R Z5007 u76 76) u96 96),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2144,(R (R (R Z5557 u90 90) u102 102) u124 124),Z2144,Z2144⟩,⟨(R u126 Z3217 126),Z7169,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4432,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1404,(R (R Z5139 u96 96) u102 102),Z1404,Z1404⟩,⟨Z2375,(R (R Z5745 u96 96) u124 124),Z2375,Z2375⟩,⟨Z3434,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z727 15),(R Z4644 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5296 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6817,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,Z7693,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3663,Z7710,(R (R u1 Z18 1) u17 17)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z4664 u120 120),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5313 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,Z6846,Z2652,Z2652⟩⟩,⟨⟨Z186,(R Z3974 u76 76),Z186,Z186⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4872 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1930,(R Z5421 u90 90),Z1930,Z1930⟩,⟨(R u113 Z2943 113),Z7015,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4206,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R Z5014 u76 76),Z1273,Z1273⟩,⟨Z2155,(R Z5567 u90 90),Z2155,Z2155⟩,⟨(R u126 Z3222 126),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z576,Z4444,Z576,Z576⟩,⟨Z1409,(R (R Z5146 u96 96) u124 124),Z1409,Z1409⟩,⟨(R u126 Z2384 126),(R Z5754 u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,(R (R Z7542 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3721,Z7747,Z35⟩,⟨(R u15 Z766 15),(R (R Z4724 u120 120) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1771,(R (R Z5337 u90 90) u120 120),Z1771,Z1771⟩,⟨Z2700,Z6897,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1063,(R Z4924 u76 76),Z1063,Z1063⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5474 u102 102),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z3018,(R (R Z7085 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u104 Z397 104),(R Z4280 u102 102),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1298,(R (R Z5052 u76 76) u124 124),Z1298,Z1298⟩,⟨(R Z2186 u108 108),(R (R Z5605 u96 96) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3249 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4516 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1456,(R Z5176 u124 124),Z1456,Z1456⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5797 u102 102),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3498,Z7567,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R (R Z7789 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z917,(R Z4766 u124 124),Z917,Z917⟩,⟨Z1818,(R (R Z5364 u96 96) u102 102),Z1818,Z1818⟩,⟨Z2756,(R (R Z6951 u24 24) u88 88),Z2756,Z2756⟩⟩,⟨⟨Z267,(R (R Z4088 u76 76) u102 102),Z267,Z267⟩,⟨(R u18 Z1095 18),(R (R Z4957 u76 76) u102 102),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R Z5523 u90 90) u102 102),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R Z3094 u44 44),Z7110,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,(R Z4336 u102 102),Z459,Z459⟩,⟨Z1356,Z5081,Z1356,Z1356⟩,⟨Z2303,(R Z5663 u102 102),Z2303,Z2303⟩,⟨Z3319,(R (R Z7499 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z694,(R (R Z4546 u96 96) u124 124),Z694,Z694⟩,⟨(R Z1497 u95 95),(R Z5223 u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2541,(R Z5847 u120 120),Z2541,Z2541⟩,⟨Z3542,(R (R Z7623 u44 44) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3842,(R (R Z7845 u44 44) u108 108),Z139⟩,⟨Z970,(R (R Z4817 u90 90) u102 102),Z970,Z970⟩,⟨Z1873,(R (R Z5387 u102 102) u120 120),Z1873,Z1873⟩,⟨(R u127 Z2850 127),Z6982,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,(R Z4146 u96 96),Z300,Z300⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z4981 u76 76),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2125,(R Z5544 u90 90),Z2125,Z2125⟩,⟨(R u127 Z3165 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,(R Z4396 u90 90),Z512,Z512⟩,⟨(R Z1392 u95 95),(R (R Z5112 u90 90) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2349,(R (R Z5720 u96 96) u102 102),Z2349,Z2349⟩,⟨Z3392,(R (R Z7519 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z714,(R Z4607 u102 102),Z714,Z714⟩,⟨(R u126 Z1535 126),(R Z5275 u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2593 u82 82),(R (R Z6765 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3616,Z7663,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R (R Z7723 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),Z4680,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1735,Z5322,Z1735,Z1735⟩,⟨Z2666,Z6861,Z2666,Z2666⟩⟩,⟨⟨(R Z192 u76 76),Z3990,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1023,(R (R Z4907 u76 76) u90 90),Z1023,Z1023⟩,⟨Z1934,(R (R Z5429 u90 90) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2953 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,Z4240,Z353,Z353⟩,⟨(R Z1282 u90 90),(R (R Z5023 u76 76) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2168,(R Z5573 u90 90),Z2168,Z2168⟩,⟨(R u126 Z3226 126),(R (R Z7365 u44 44) u108 108),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4472 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1413,(R Z5157 u102 102),Z1413,Z1413⟩,⟨(R u126 Z2393 126),(R (R Z5758 u102 102) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3458,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R (R Z7759 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R (R Z4742 u76 76) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1796,Z5348,Z1796,Z1796⟩,⟨(R u49 Z2719 49),(R (R Z6927 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4040 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1072,(R Z4930 u76 76),Z1072,Z1072⟩,⟨(R u104 Z2009 104),Z5484,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3035 63),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4290,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1304,(R Z5062 u96 96),Z1304,Z1304⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5618 u102 102),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3257 127),Z7440,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4522 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1471 u31 31),(R Z5187 u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2528 113),(R Z5803 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3506,Z7580,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R (R Z7808 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z949,(R Z4782 u124 124),Z949,Z949⟩,⟨Z1834,(R Z5368 u96 96),Z1834,Z1834⟩,⟨(R u126 Z2788 126),(R (R Z6956 u24 24) u88 88),(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨Z276,(R Z4104 u76 76),Z276,Z276⟩,⟨Z1111,(R (R Z4967 u76 76) u90 90),Z1111,Z1111⟩,⟨Z2084,(R (R Z5530 u90 90) u124 124),Z2084,Z2084⟩,⟨Z3124,Z7115,Z3124,Z3124⟩⟩,⟨⟨Z475,(R Z4358 u120 120),Z475,Z475⟩,⟨Z1370,(R Z5088 u90 90),Z1370,Z1370⟩,⟨(R Z2319 u47 47),(R (R Z5677 u102 102) u120 120),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3326,(R (R Z7503 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z702,Z4568,Z702,Z702⟩,⟨Z1502,(R Z5231 u90 90),Z1502,Z1502⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5863 u120 120),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3566,Z7629,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z158,Z3858,Z158,Z158⟩,⟨Z979,(R (R Z4823 u90 90) u120 120),Z979,Z979⟩,⟨Z1894,Z5399,Z1894,Z1894⟩,⟨(R Z2880 u40 40),Z6990,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4156 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,(R (R Z4993 u76 76) u102 102),Z1167,Z1167⟩,⟨Z2133,(R (R Z5549 u90 90) u124 124),Z2133,Z2133⟩,⟨(R u126 Z3210 126),Z7159,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4407 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1397,Z5128,Z1397,Z1397⟩,⟨Z2355,(R Z5725 u96 96),Z2355,Z2355⟩,⟨Z3397,(R (R Z7523 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z718,(R (R Z4616 u102 102) u124 124),Z718,Z718⟩,⟨(R (R Z1627 u24 24) u31 31),(R (R Z5283 u102 102) u124 124),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u49 Z2610 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3620,(R (R Z7679 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,Z7728,(R u65 Z26 65)⟩,⟨Z758,(R Z4698 u120 120),Z758,Z758⟩,⟨Z1753,(R (R Z5329 u90 90) u96 96),Z1753,Z1753⟩,⟨Z2683,(R (R Z6876 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z201 1),(R Z4006 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1046 u17 17),(R (R Z4912 u76 76) u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1944,(R Z5454 u96 96),Z1944,Z1944⟩,⟨Z2961,Z7036,Z2961,Z2961⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4259 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1287,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1287,Z1287⟩,⟨Z2172,(R (R Z5579 u90 90) u124 124),Z2172,Z2172⟩,⟨(R u63 Z3232 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4488,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z5161 u102 102),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u47 47),(R Z5772 u124 124),(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R (R Z2476 u40 40) u44 44) u47 47)⟩,⟨Z3465,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3758,Z7764,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4751,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1800,Z5353,Z1800,Z1800⟩,⟨(R u113 Z2733 113),Z6938,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z251,(R Z4058 u76 76),Z251,Z251⟩,⟨(R u18 Z1081 18),(R (R Z4941 u76 76) u96 96),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2019,(R Z5492 u124 124),Z2019,Z2019⟩,⟨(R u127 Z3061 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4306 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u18 Z1308 18),Z5069,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2235,(R Z5648 u124 124),Z2235,Z2235⟩,⟨(R u63 Z3270 63),(R (R Z7479 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z669,(R Z4530 u96 96),Z669,Z669⟩,⟨Z1481,(R Z5194 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2532 113),(R (R Z5809 u102 102) u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3522,Z7587,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,Z7817,(R u65 Z116 65)⟩,⟨Z960,(R Z4790 u102 102),Z960,Z960⟩,⟨(R u104 Z1850 104),(R Z5373 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2808 63),(R (R Z6966 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z287,(R (R Z4114 u76 76) u124 124),Z287,Z287⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4971 u76 76) u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2099,(R (R Z5535 u90 90) u96 96),Z2099,Z2099⟩,⟨(R u63 Z3140 63),Z7129,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z492,(R (R Z4378 u90 90) u96 96),Z492,Z492⟩,⟨Z1377,(R Z5103 u90 90),Z1377,Z1377⟩,⟨Z2330,(R (R Z5708 u96 96) u102 102),Z2330,Z2330⟩,⟨Z3351,(R (R Z7508 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z706,(R Z4592 u102 102),Z706,Z706⟩,⟨Z1508,(R Z5245 u124 124),Z1508,Z1508⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6717 u24 24) u88 88),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3581,Z7641,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z164,Z3864,Z164,Z164⟩,⟨(R u18 Z986 18),(R Z4855 u96 96),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1913,(R Z5405 u120 120),Z1913,Z1913⟩,⟨(R (R Z2884 u24 24) u40 40),Z6997,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z4166,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5004 u76 76) u96 96),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2141,(R (R Z5554 u90 90) u102 102),Z2141,Z2141⟩,⟨(R u126 Z3214 126),(R (R Z7165 u44 44) u108 108),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4416 u90 90) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,Z5134,Z1401,Z1401⟩,⟨Z2363,(R Z5734 u96 96),Z2363,Z2363⟩,⟨Z3418,(R (R Z7529 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z722,Z4636,Z722,Z722⟩,⟨(R (R Z1631 u24 24) u31 31),Z5293,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u113 Z2624 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3637,Z7689,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,Z7742,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4712 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1762,(R Z5333 u90 90),Z1762,Z1762⟩,⟨(R Z2696 u120 120),Z6890,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4022,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1053,(R (R Z4918 u76 76) u120 120),Z1053,Z1053⟩,⟨(R Z1950 u40 40),(R (R Z5462 u96 96) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2990 u62 62),Z7071,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4270 u96 96),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u18 Z1293 18),(R (R Z5039 u76 76) u120 120),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2182,(R Z5598 u96 96),Z2182,Z2182⟩,⟨(R u63 Z3238 63),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4500,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R Z5170 u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u104 Z2494 104),(R Z5792 u102 102),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3491,(R (R Z7563 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z7772,(R u65 Z63 65)⟩,⟨(R u18 (R Z886 u17 17) 18),Z4758,(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1813,Z5358,Z1813,Z1813⟩,⟨(R u113 Z2744 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z261,(R (R Z4080 u76 76) u96 96),Z261,Z261⟩,⟨Z1085,(R (R Z4949 u76 76) u120 120),Z1085,Z1085⟩,⟨(R u104 Z2065 104),(R Z5517 u90 90),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3080,(R (R Z7102 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z449 65),Z4322,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1349,(R Z5077 u96 96),Z1349,Z1349⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5656 u96 96),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3274 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z690,(R Z4538 u96 96),Z690,Z690⟩,⟨Z1493,Z5200,Z1493,Z1493⟩,⟨(R u113 Z2536 113),Z5819,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3528,Z7604,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R (R Z7836 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z965,(R Z4797 u124 124),Z965,Z965⟩,⟨Z1860,(R Z5383 u102 102),Z1860,Z1860⟩,⟨(R u63 Z2826 63),(R (R Z6977 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4130,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z4975 u76 76) u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2113,(R (R (R Z5539 u90 90) u96 96) u120 120),Z2113,Z2113⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7135,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4387 u90 90) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1387,(R Z5108 u90 90),Z1387,Z1387⟩,⟨(R Z2344 u111 111),(R (R Z5715 u96 96) u124 124),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3372,(R (R Z7512 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z710,(R Z4598 u102 102),Z710,Z710⟩,⟨Z1517,(R Z5261 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2570 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3602,Z7648,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z177,Z3880,Z177,Z177⟩,⟨Z1006,(R Z4868 u102 102),Z1006,Z1006⟩,⟨(R Z1920 u102 102),(R Z5412 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2927 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4178 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,(R (R Z5008 u76 76) u96 96),Z1235,Z1235⟩,⟨Z2145,(R Z5559 u90 90),Z2145,Z2145⟩,⟨(R u126 Z3218 126),(R (R Z7293 u24 24) u88 88),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4434 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1405,(R Z5140 u96 96),Z1405,Z1405⟩,⟨(R u126 Z2377 126),(R (R Z5747 u96 96) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3436,(R (R Z7537 u24 24) u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z728 15),Z4652,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5303,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,Z7695,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7711,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R Z4668 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5316 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,(R (R Z6851 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R Z188 u76 76),Z3978,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1020 u82 82),(R (R Z4874 u102 102) u124 124),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1931,(R (R Z5422 u90 90) u102 102),Z1931,Z1931⟩,⟨(R u113 Z2946 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4210 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R (R Z5019 u76 76) u124 124),Z1274,Z1274⟩,⟨Z2156,(R Z5568 u90 90),Z2156,Z2156⟩,⟨(R u126 Z3223 126),Z7354,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z579,Z4454,Z579,Z579⟩,⟨Z1410,(R Z5148 u102 102),Z1410,Z1410⟩,⟨(R u126 Z2386 126),(R Z5755 u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,(R (R Z7543 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R (R Z7754 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R Z4733 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1772,(R (R Z5338 u90 90) u124 124),Z1772,Z1772⟩,⟨(R u49 Z2705 49),Z6899,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1069,(R (R Z4926 u76 76) u96 96),Z1069,Z1069⟩,⟨(R u104 Z2004 104),(R Z5477 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3024 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4282,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u18 Z1299 18),(R (R (R Z5054 u76 76) u120 120) u124 124),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2187,(R (R Z5606 u96 96) u124 124),Z2187,Z2187⟩,⟨(R u127 Z3250 127),Z7412,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4518 u96 96) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1464,Z5179,Z1464,Z1464⟩,⟨(R u113 Z2525 113),(R Z5798 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,(R (R Z7573 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3769,(R (R Z7790 u44 44) u108 108),(R Z87 u82 82)⟩,⟨(R Z940 u17 17),Z4768,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1821,(R Z5365 u96 96),Z1821,Z1821⟩,⟨Z2765,(R (R Z6953 u24 24) u88 88),Z2765,Z2765⟩⟩,⟨⟨Z270,(R Z4096 u76 76),Z270,Z270⟩,⟨Z1096,(R Z4959 u76 76),Z1096,Z1096⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5525 u90 90),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R Z3095 u44 44),Z7112,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z466,Z4344,Z466,Z466⟩,⟨(R Z1364 u31 31),Z5084,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2304,Z5665,Z2304,Z2304⟩,⟨Z3320,(R (R Z7500 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z695,(R (R Z4548 u96 96) u124 124),Z695,Z695⟩,⟨(R Z1499 u95 95),(R (R Z5224 u90 90) u96 96),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2542 49),(R Z5848 u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3543,(R (R Z7624 u44 44) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R (R Z7846 u44 44) u108 108),Z141⟩,⟨(R u18 Z972 18),(R Z4819 u90 90),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1885,(R (R Z5388 u102 102) u124 124),Z1885,Z1885⟩,⟨(R u127 Z2852 127),Z6984,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4148 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z4982 u76 76) u102 102),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2128,(R Z5546 u90 90),Z2128,Z2128⟩,⟨(R u127 Z3166 127),Z7148,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4400 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1393 u95 95),(R (R Z5113 u90 90) u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2350,(R (R Z5721 u96 96) u102 102),Z2350,Z2350⟩,⟨Z3393,(R (R Z7520 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z715,(R Z4608 u102 102),Z715,Z715⟩,⟨(R u126 Z1536 126),(R Z5278 u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2597 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3617,Z7665,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R (R Z7724 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R Z4682 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1736,Z5323,Z1736,Z1736⟩,⟨Z2667,(R (R Z6869 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R Z193 u76 76),(R Z3994 u90 90),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1025,(R Z4909 u76 76),Z1025,Z1025⟩,⟨Z1941,(R Z5443 u96 96),Z1941,Z1941⟩,⟨(R u113 Z2955 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4242 u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1283 u90 90),(R (R Z5024 u76 76) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2169,(R (R Z5574 u90 90) u120 120),Z2169,Z2169⟩,⟨(R u126 Z3227 126),(R (R Z7372 u44 44) u108 108),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R Z588 u44 44),Z4476,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1414,(R Z5158 u102 102),Z1414,Z1414⟩,⟨(R Z2396 u102 102),(R (R Z5759 u102 102) u124 124),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3460,(R (R Z7553 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R (R Z7760 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R Z4744 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1797,(R Z5349 u120 120),Z1797,Z1797⟩,⟨(R u113 Z2727 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,(R Z4042 u124 124),Z244,Z244⟩,⟨Z1074,(R (R Z4935 u76 76) u124 124),Z1074,Z1074⟩,⟨(R u104 Z2010 104),Z5489,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3037 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4294,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u18 Z1305 18),Z5063,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5621 u102 102),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7442,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4524 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1478,(R Z5188 u124 124),Z1478,Z1478⟩,⟨(R u113 Z2529 113),(R (R Z5804 u102 102) u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3510,(R (R Z7583 u44 44) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R (R Z7810 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z950,(R Z4785 u90 90),Z950,Z950⟩,⟨(R u104 Z1845 104),(R Z5369 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2797 126),(R (R Z6957 u24 24) u88 88),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨Z281,(R Z4108 u76 76),Z281,Z281⟩,⟨Z1112,(R (R (R Z4968 u76 76) u90 90) u96 96),Z1112,Z1112⟩,⟨Z2089,(R (R Z5532 u90 90) u96 96),Z2089,Z2089⟩,⟨(R u63 Z3136 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z478,(R Z4360 u120 120),Z478,Z478⟩,⟨Z1371,(R Z5091 u96 96),Z1371,Z1371⟩,⟨Z2326,(R (R Z5678 u102 102) u124 124),Z2326,Z2326⟩,⟨Z3328,(R (R Z7504 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z703,Z4572,Z703,Z703⟩,⟨Z1503,(R (R Z5233 u90 90) u124 124),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R Z5864 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,Z7633,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z159,Z3860,Z159,Z159⟩,⟨Z980,(R (R Z4824 u90 90) u124 124),Z980,Z980⟩,⟨Z1896,(R Z5400 u120 120),Z1896,Z1896⟩,⟨(R Z2881 u24 24),Z6991,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z314 15),Z4158,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1168,(R Z4995 u76 76),Z1168,Z1168⟩,⟨Z2134,(R (R Z5551 u90 90) u102 102),Z2134,Z2134⟩,⟨(R u126 Z3211 126),Z7162,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4408 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1398,(R Z5129 u102 102),Z1398,Z1398⟩,⟨Z2357,(R (R Z5730 u96 96) u124 124),Z2357,Z2357⟩,⟨Z3399,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z719,Z4622,Z719,Z719⟩,⟨(R (R Z1628 u24 24) u31 31),Z5285,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u113 Z2621 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3632,(R (R Z7680 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,Z7729,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R Z4700 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1759 u102 102),(R Z5330 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2689,(R (R Z6877 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R u1 Z206 1),(R Z4008 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1048 u17 17),(R Z4913 u76 76),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z1945 u40 40),(R (R Z5455 u96 96) u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2965,(R (R Z7063 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4260 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1290 18),(R Z5029 u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2179,(R (R Z5581 u90 90) u120 120),Z2179,Z2179⟩,⟨(R u63 Z3233 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,Z4490,Z618,Z618⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R Z5162 u102 102) u120 120),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R (R Z2477 u44 44) u47 47),(R Z5783 u120 120),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨Z3467,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7765,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4752,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R Z5354 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z256,(R Z4062 u76 76),Z256,Z256⟩,⟨(R u18 Z1082 18),(R (R Z4943 u76 76) u102 102),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R Z2029 u111 111),(R Z5509 u90 90),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3062 127),Z7096,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4314 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1311,(R Z5071 u124 124),Z1311,Z1311⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5653 u96 96),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3271 63),(R (R Z7481 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z671,(R Z4532 u96 96),Z671,Z671⟩,⟨Z1482,(R Z5197 u96 96),Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R (R Z5811 u102 102) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3524,Z7589,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R (R Z7833 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z961,Z4792,Z961,Z961⟩,⟨(R u104 Z1851 104),Z5375,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2811 63),Z6970,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z290,(R (R Z4116 u76 76) u124 124),Z290,Z290⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4972 u76 76) u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2108,(R (R Z5536 u90 90) u96 96),Z2108,Z2108⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7131,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z503,(R (R Z4380 u90 90) u96 96),Z503,Z503⟩,⟨Z1381,(R (R Z5104 u90 90) u96 96),Z1381,Z1381⟩,⟨Z2339,(R Z5710 u96 96),Z2339,Z2339⟩,⟨Z3352,(R (R Z7509 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z707,(R Z4594 u102 102),Z707,Z707⟩,⟨Z1511,(R Z5247 u96 96),Z1511,Z1511⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6721,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3589,Z7642,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z165,Z3866,Z165,Z165⟩,⟨(R Z995 u24 24),(R (R Z4857 u96 96) u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1917,Z5408,Z1917,Z1917⟩,⟨(R (R Z2885 u24 24) u40 40),Z6998,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z4168,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5005 u76 76) u96 96),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2142,(R (R Z5555 u90 90) u102 102),Z2142,Z2142⟩,⟨(R u126 Z3215 126),(R (R Z7166 u44 44) u108 108),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4426 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1402,(R Z5135 u120 120),Z1402,Z1402⟩,⟨Z2366,(R (R Z5735 u96 96) u120 120),Z2366,Z2366⟩,⟨Z3432,(R (R Z7530 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z723,(R Z4638 u120 120),Z723,Z723⟩,⟨Z1659,Z5294,Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,Z7691,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R (R Z7743 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R Z4714 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1763 u102 102),(R Z5334 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2697 u124 124),Z6891,(R Z2697 u124 124),(R Z2697 u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z4024,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1057,(R (R Z4919 u76 76) u124 124),Z1057,Z1057⟩,⟨Z1977,(R Z5464 u102 102),Z1977,Z1977⟩,⟨(R u126 Z2997 126),(R (R Z7082 u24 24) u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z390,(R Z4271 u96 96),Z390,Z390⟩,⟨Z1294,(R (R Z5040 u76 76) u124 124),Z1294,Z1294⟩,⟨(R Z2183 u108 108),(R (R Z5599 u96 96) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3241 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4502 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1447,Z5173,Z1447,Z1447⟩,⟨(R u104 Z2495 104),(R (R Z5793 u102 102) u120 120),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3493,(R (R Z7564 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R (R Z7782 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4759 u102 102),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1814,Z5359,Z1814,Z1814⟩,⟨(R u113 Z2745 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z262,(R Z4084 u76 76),Z262,Z262⟩,⟨Z1086,(R (R Z4950 u76 76) u124 124),Z1086,Z1086⟩,⟨(R u104 Z2074 104),(R (R Z5519 u90 90) u124 124),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3086,Z7104,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R Z4326 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1350,Z5078,Z1350,Z1350⟩,⟨(R Z2241 u111 111),(R Z5658 u96 96),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7492 u24 24) u88 88),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z691,(R Z4540 u96 96),Z691,Z691⟩,⟨(R Z1494 u95 95),Z5204,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2537 113),(R Z5833 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3531,(R (R Z7607 u44 44) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,Z7839,(R u65 Z128 65)⟩,⟨Z966,Z4806,Z966,Z966⟩,⟨(R u104 Z1863 104),(R Z5384 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2846 127),Z6978,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4134 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1129,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1129,Z1129⟩,⟨Z2115,(R (R (R Z5540 u90 90) u96 96) u124 124),Z2115,Z2115⟩,⟨(R u127 Z3162 127),Z7136,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4388 u90 90) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1388 u95 95),(R Z5109 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2345 u111 111),(R (R Z5717 u96 96) u102 102),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3375,(R (R Z7513 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z711,(R Z4600 u102 102),Z711,Z711⟩,⟨(R Z1525 u62 62),(R (R Z5266 u96 96) u124 124),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u113 Z2572 113),Z6735,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3613,Z7650,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z179,Z3881,Z179,Z179⟩,⟨Z1016,(R Z4869 u102 102),Z1016,Z1016⟩,⟨(R Z1922 u102 102),(R Z5413 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2929 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4180 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1236,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1236,Z1236⟩,⟨Z2146,(R Z5562 u90 90),Z2146,Z2146⟩,⟨(R u126 Z3219 126),(R (R Z7307 u24 24) u88 88),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4436 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1406,(R Z5141 u96 96),Z1406,Z1406⟩,⟨Z2378,(R (R Z5748 u96 96) u124 124),Z2378,Z2378⟩,⟨Z3437,(R (R Z7538 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),Z4654,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5305 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3645,Z7696,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37059 ok37059)
