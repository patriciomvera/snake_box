import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 13153894436) (lf 57349)) (node (lf 270359) (lf 1008916280780783688) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 8264979106917989695528) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 12819300408) (lf 876647) (lf 876647))) (node (node (lf 79791760605869319544422404) (lf 3506497) (lf 1062947375842476080) (lf 79791760605869319544422404)) (node (lf 8486322024707362447522) (lf 783705504295010320) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12101424440460528091144) (lf 119858981978166) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16846250187) (lf 666607514057605128) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361882121) (lf 3244397) (lf 9002893911361545863218) (lf 44531361882121)) (node (lf 35737416622121) (lf 900812289282998296) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020456222141603906) (lf 9150593976835685220424) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461525) (lf 9395535884) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159239) (lf 107212853215260) (lf 9003002007648207601732) (lf 12282159239)) (node (lf 8120639543) (lf 95667980976156) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357895706) (lf 909808494965243924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 7674692292762348781588) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1204363) (lf 3490073) (lf 16375513124) (lf 1204363)) (node (lf 1237135) (lf 16913031292) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 117659019165736) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1004418178778546244) (lf 1990819) (lf 1990819))) (node (node (lf 5033271307) (lf 3244363) (lf 12616958000) (lf 5033271307)) (node (lf 26940786647049) (lf 927820693310537744) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328519691862294538) (lf 138550948364346) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 1098953083654012936) (lf 1957999) (lf 1957999))) (node (node (lf 936828446616682632) (lf 3416479) (lf 9002857885863061717048) (lf 936828446616682632)) (node (lf 1089973376620322978) (lf 1135007169977434136) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206032956583854226) (lf 138552827412566) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 108861046964236) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 927833893154439208) (lf 129755928952906) (lf 3959660571)) (node (lf 136901614297257) (lf 900805692213428252) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605909) (lf 1826852) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 115458653700116) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 103365233573926) (lf 4630814725)) (node (lf 6510092321) (lf 756683904919994384) (lf 6510092321) (lf 6510092321)) (node (lf 47834058006599) (lf 927837185984954414) (lf 47834058006599) (lf 47834058006599)) (node (lf 134156258156740) (lf 1098989372571549770) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 15944059559941) (lf 3227987) (lf 990900775847247920) (lf 15944059559941)) (node (lf 32438747488267) (lf 116557896908816) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405666967755) (lf 16912449600) (lf 131405666967755) (lf 131405666967755)) (node (lf 15973843152) (lf 7305739390291907379208) (lf 15973843152) (lf 15973843152))) (node (node (lf 14161207443) (lf 900827137522073616) (lf 134152767569976) (lf 14161207443)) (node (lf 3825508373) (lf 1008916274136809496) (lf 3825508373) (lf 3825508373)) (node (lf 134705007206611) (lf 9150593986731289870426) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283577) (lf 990873288056274964) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944730714125) (lf 1008906383028650038) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 119857237147676) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 12819185706) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 828755793682972708) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 101166478721066) (lf 11208351879)) (node (lf 56628540203047) (lf 85771570872336) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489772093634) (lf 8265096203806836424750) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196222757368004648) (lf 15839256684) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5301985295) (lf 3440993) (lf 14764703792) (lf 5301985295)) (node (lf 129754989936780) (lf 8265123208911926280208) (lf 129754989936780) (lf 129754989936780)) (node (lf 1513254010252492816) (lf 1135043453861691456) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16309182643) (lf 108860778528776) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670533) (lf 10939269144) (lf 134153036005436) (lf 117108525670533)) (node (lf 101717107957927) (lf 1135024762163740696) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672326) (lf 1004423672310235144) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846315707) (lf 990873288056373268) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 113260637044800) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389107771) (lf 9298275991627431346204) (lf 8389107771) (lf 8389107771)) (node (lf 1827023) (lf 846774592856358962) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 882803388063301668) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 1098986069003108388) (lf 155655)) (node (lf 778267) (lf 13826023502) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241712) (lf 963862685005905960) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 106994141370981130044981282) (lf 882810542942093372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454789) (lf 3195205) (lf 891813885987192880) (lf 92918464454789)) (node (lf 1384489) (lf 7822203192758487072784) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 9298122883533751631926) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 7453151213295266594824) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072140) (lf 3482023) (lf 9002947954557074407474) (lf 82209907429036952849072140)) (node (lf 1369129474381430824) (lf 1116985074618007576) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 120410953392339) (lf 117661569302606) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004498644) (lf 828739301008605196) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13745439023113) (lf 927848736091652124) (lf 8707773038774536716358) (lf 13745439023113)) (node (lf 31339772715033) (lf 8264925057125391384604) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139083) (lf 14966489108) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527069) (lf 107762072190996) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3440925) (lf 828753594659766310) (lf 1597587)) (node (lf 1826959) (lf 1135020368882270286) (lf 1826959) (lf 1826959)) (node (lf 11953940559313576148996) (lf 138549740404776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 1098986074036666436) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3359055) (lf 1098981670956531760) (lf 9597722763)) (node (lf 57727112224777) (lf 1008885487811166224) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 927851479636181056) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958119) (lf 828737101985349640) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 3383707) (lf 882806689014251576) (lf 1204243)) (node (lf 4094107699) (lf 1135009369000722456) (lf 4094107699) (lf 4094107699)) (node (lf 64327672045651) (lf 136354475212896) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 120955675049996) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957988797898440714) (lf 1116985077504344104) (lf 13959495760) (lf 85232590957988797898440714)) (node (lf 136351858475176) (lf 963856087936139292) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555767837) (lf 12818645028) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 9932963860) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 8707755006783841157158) (lf 10000375941)) (node (lf 123156108116112) (lf 9663873040) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217821732469624815622) (lf 1135002771931004974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 14094426194) (lf 7047274535) (lf 7047274535))) (node (node (lf 1206980094170578948) (lf 3391829) (lf 13556596784) (lf 1206980094170578948)) (node (lf 11745452171) (lf 136349106503696) (lf 11745452171) (lf 11745452171)) (node (lf 131405532717255) (lf 1135020364117164096) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 7305757404690416893960) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 963859940119330832) (lf 108864268189756) (lf 7748434236364146507923)) (node (lf 7852236837) (lf 14227767320) (lf 7852236837) (lf 7852236837)) (node (lf 134704470319253) (lf 1826879) (lf 134704470319253) (lf 134704470319253)) (node (lf 140754200477880) (lf 7453232284685629177876) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51131384569869) (lf 102265520652346) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260109979) (lf 8265069172313467502620) (lf 138001260109979) (lf 138001260109979)) (node (lf 9298167940976811344028) (lf 122608163455024) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1958111) (lf 101158828245028) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 7453376411968333201450) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 8264843985735028801552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 9298167915131978907694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757233557544) (lf 16375513183) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13892722831) (lf 3539297) (lf 120953259130928) (lf 13892722831)) (node (lf 26941189349415) (lf 9298167898639304491024) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206735) (lf 119860189937736) (lf 15101206735) (lf 15101206735)) (node (lf 68727597867093) (lf 8117504215927661133832) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558232961156) (lf 1597464) (lf 891820485338775620) (lf 116558232961156)) (node (lf 135802102669479) (lf 1135030259721961496) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 105012755988492) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 6936777493816350752788) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682637) (lf 123151745286179) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311901) (lf 95668786282536) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695248) (lf 1004413779524010034) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162371) (lf 97863514603556) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3440913) (lf 13959299108) (lf 1138821)) (node (lf 1319063) (lf 14228676692) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 109962437656616) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 14966816828) (lf 1876163) (lf 1876163))) (node (node (lf 756683911430455428) (lf 3342661) (lf 101162049536048) (lf 756683911430455428)) (node (lf 57727112241189) (lf 100065222246416) (lf 57727112241189) (lf 57727112241189)) (node (lf 114362699792520) (lf 954865381221597242) (lf 114362699792520) (lf 114362699792520)) (node (lf 200119438647402) (lf 9002677715489687502856) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 114908697059469) (lf 3424633) (lf 134152364916786) (lf 114908697059469)) (node (lf 3959873587) (lf 927837185984806936) (lf 3959873587) (lf 3959873587)) (node (lf 120410819158163) (lf 138552290541646) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147495) (lf 990868890009862156) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330320810210796666888) (lf 1008913529384468508) (lf 120959567364166) (lf 10330320810210796666888)) (node (lf 4362543129) (lf 100066027552796) (lf 4362543129) (lf 4362543129)) (node (lf 8191345281055680184474) (lf 122608163455012) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 108861583835156) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 1062940778772693030) (lf 1409359877)) (node (lf 2214830097) (lf 1008923975214694486) (lf 2214830097) (lf 2214830097)) (node (lf 117111478853765) (lf 9298122875837170237480) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 14966898758) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3490127) (lf 13153894448) (lf 11476787339)) (node (lf 57728185999369) (lf 7600959357463881646096) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 1117002666804314176) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 9127198728) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570224147) (lf 107212047581200) (lf 111063023042616) (lf 5570224147)) (node (lf 4094058533) (lf 116553870213144) (lf 4094058533) (lf 4094058533)) (node (lf 64327135158293) (lf 9298122896727891165262) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 81367081975828) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698127515) (lf 1008901984982138926) (lf 134154512400466) (lf 14698127515)) (node (lf 33539064487979) (lf 109961632350236) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890978005) (lf 122606686961702) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105595) (lf 1098959680724336660) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1105927) (lf 3195179) (lf 11140923430) (lf 1105927)) (node (lf 352291) (lf 1008885487810838544) (lf 352291) (lf 352291)) (node (lf 113812943986823) (lf 113261375242286) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911015) (lf 1098993770618060882) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720901) (lf 3539287) (lf 13959299120) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 7896161305839299887120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125265038) (lf 1008923970718318656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 846751503716155400) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946361877) (lf 1008913528579162128) (lf 114361826410556) (lf 1946361877)) (node (lf 11363716799950966112292) (lf 16643981336) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 134704470204565) (lf 122604673695752) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615707) (lf 8707628896098669903892) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 1008908582051905594) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 9150539909450900865052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 516144) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 111055640854564) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13745036271621) (lf 3391803) (lf 134151828045866) (lf 13745036271621)) (node (lf 100616656707719) (lf 756683906530738192) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 12214337590) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 1099008064269221996) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 3342691) (lf 134148204068912) (lf 13892706439)) (node (lf 91277957943849737030778894) (lf 85766202163224) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085524113) (lf 8043708267617806041160) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566549) (lf 134149546344456) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910035) (lf 138549404860440) (lf 8117504248913009967172) (lf 1677910035)) (node (lf 9076653869361651925158) (lf 7822176177757792567324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 12818939916) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419772) (lf 97866467393556) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730837) (lf 136350381572160) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 819747495453573160) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450596896) (lf 14966734898) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3252619) (lf 101162049536036) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 990907372917112868) (lf 1138823)) (node (lf 1269911) (lf 15033720928) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 9150485872852442087464) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 909834889686761540) (lf 1892547) (lf 1892547))) (node (node (lf 900812294115631238) (lf 3342663) (lf 891816085010481200) (lf 900812294115631238)) (node (lf 31338833174537) (lf 8264979093723850162192) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033081278475) (lf 9298059835337991585850) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941739) (lf 828737101985251336) (lf 1941739) (lf 1941739))) (node (node (lf 114909770817677) (lf 3187075) (lf 7674692312553558081592) (lf 114909770817677)) (node (lf 133603213631667) (lf 1135002771930857496) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361344659) (lf 136353669906516) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 7674692288364302270476) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345582600) (lf 819747502097350696) (lf 1098987168515031110) (lf 10330428900450345582600)) (node (lf 35737953443865) (lf 7600896313666168111132) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 115455096930340) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 8707773011286746021908) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 6936804525309719674918) (lf 2483134469)) (node (lf 4362346521) (lf 1135026963804553306) (lf 4362346521) (lf 4362346521)) (node (lf 1026930679425286276) (lf 8043618181331607306286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 13556768842) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3244369) (lf 1098986069003108400) (lf 13624500363)) (node (lf 11342758024) (lf 8265042144118633463824) (lf 11342758024) (lf 11342758024)) (node (lf 100949364644900102929465358) (lf 14362001472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960209) (lf 97865662087176) (lf 16040960209) (lf 16040960209))) (node (node (lf 10403094675) (lf 819744752043212816) (lf 9002956965054864048184) (lf 10403094675)) (node (lf 7852154917) (lf 136347495432216) (lf 7852154917) (lf 7852154917)) (node (lf 64327135043605) (lf 9150593983432754987092) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466164280) (lf 891794094777729044) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698111115) (lf 100066497396790) (lf 16375513192) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 9150485866255372320796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733455517) (lf 14966636582) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105535) (lf 846767993437601828) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9597689991) (lf 3522863) (lf 93465468076074) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 6420169578360718196752) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 136351119769646) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720617126) (lf 14967079004) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 702640716170477700) (lf 3244381) (lf 1098992666072973360) (lf 702640716170477700)) (node (lf 15906349197) (lf 8043744265628499492880) (lf 15906349197) (lf 15906349197)) (node (lf 44535523123217) (lf 1117012562409111616) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880275) (lf 8117450172732132589576) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329093) (lf 1135014318145765392) (lf 115461338054716) (lf 1946329093)) (node (lf 93694038668630720082395158) (lf 1135020364117164056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 1004418174752014344) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599019) (lf 882786895388868628) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 524323) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575931) (lf 8265123215508996046876) (lf 4362575931) (lf 4362575931)) (node (lf 778319) (lf 129757338239024) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 6979715108) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 891810587452260400) (lf 40134926016521)) (node (lf 127005875364007) (lf 8043537100045640073232) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 109963377180726) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 6789032397843495747592) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 3309929) (lf 9002839868166017318962) (lf 26939175854093)) (node (lf 1071961176664260774) (lf 1134992876326060056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 9298113886230101524552) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 7231790286609372577804) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838659603) (lf 878297595318222876) (lf 9002956971651933814852) (lf 5838659603)) (node (lf 1515577) (lf 9297915703657241051164) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 105013292859412) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 7231952420594004721684) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939732) (lf 13423108168) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 9150404808059149271080) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 882810542673657912) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 990895278289027108) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 990899676335603748) (lf 90117)) (node (lf 778273) (lf 1117002671837872200) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 900812289283194920) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 12348809272) (lf 942187) (lf 942187))) (node (node (lf 92918464454791) (lf 3522881) (lf 1098976173398310960) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 7379481334988652527632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614661) (lf 123157516910646) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846250155) (lf 666607514862911496) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398541) (lf 3309933) (lf 9002902918560800620594) (lf 44533509398541)) (node (lf 26941189333009) (lf 11274616856) (lf 26941189333009) (lf 26941189333009)) (node (lf 102157552558725185994768402) (lf 9298167929425630068808) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298276040563618513108) (lf 990868890009763852) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642887) (lf 900827138327379996) (lf 1062957271447568452) (lf 14429642887)) (node (lf 35737953558569) (lf 7600842270470639566876) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 945837291984273428) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 103364025614356) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335435) (lf 3244315) (lf 129749620686884) (lf 1335435)) (node (lf 1564823) (lf 1008919577168183374) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 119858042454056) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 13154115652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885902347) (lf 3260747) (lf 990895278289027120) (lf 2885902347)) (node (lf 57727649128485) (lf 954842291477413904) (lf 57727649128485) (lf 57727649128485)) (node (lf 129207314800843) (lf 9298113878533520130106) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927727) (lf 6789149491433807593480) (lf 7449927727) (lf 7449927727))) (node (node (lf 936836693155233932) (lf 3506557) (lf 7305793459875714990136) (lf 936836693155233932)) (node (lf 1089971177395601554) (lf 102258876825624) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929206034056095482002) (lf 123159932829786) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 114358605185036) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 963862690173468712) (lf 134153975529546) (lf 6107144219)) (node (lf 12416630952) (lf 10469507100) (lf 12416630952) (lf 12416630952)) (node (lf 51133398294557) (lf 120959097602084) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 8117513229723985657876) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 846767996390572070) (lf 9463472261)) (node (lf 10805813393) (lf 837748699420622864) (lf 10805813393) (lf 10805813393)) (node (lf 47834057990151) (lf 954858784151830574) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 1099000918181838922) (lf 1892455) (lf 1892455))) (node (node (lf 9887580933094851559428) (lf 3277139) (lf 108858631045168) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 117657408552976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300559) (lf 963883575726948416) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753462198480) (lf 7674674271766769500168) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 12013756563) (lf 10939924496) (lf 107764756545596) (lf 12013756563)) (node (lf 7852204069) (lf 1117002666804314136) (lf 7852204069) (lf 7852204069)) (node (lf 121510330785941) (lf 9298167939321234718810) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200477940) (lf 81370840072212) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 33537050976269) (lf 1008913531129298998) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393243) (lf 123155772080156) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 14966669354) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023663) (lf 846770192460890148) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 9002839863767970807850) (lf 13355835527)) (node (lf 56628003266567) (lf 7600761199080276983824) (lf 56628003266567) (lf 56628003266567)) (node (lf 7896134315035445444742) (lf 8265105211006091182126) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282128667113555558440) (lf 15838576735) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9731956875) (lf 3473761) (lf 852016) (lf 9731956875)) (node (lf 129754989936780) (lf 9150566924451595370512) (lf 129754989936780) (lf 129754989936780)) (node (lf 1513262256791076880) (lf 113263120072776) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9224480056519836713138) (lf 891787499989942280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771907383428) (lf 4496818200) (lf 990895279094595644) (lf 85771907383428)) (node (lf 101717107957911) (lf 1008926169741606936) (lf 101717107957911) (lf 101717107957911)) (node (lf 12617996332616565440534) (lf 105012488110088) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846250203) (lf 81370840170516) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638229) (lf 113262784528448) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 6715398561528040243240) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 882810542271004722) (lf 1843297) (lf 1843297)) (node (lf 2105593) (lf 891810587452260388) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 13288128548) (lf 286739)) (node (lf 188431) (lf 14227767331) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 1008898681950699560) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 1004413780195098684) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3227973) (lf 909828284765110320) (lf 110510650499205)) (node (lf 26940786663461) (lf 9150368766067990708240) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362699792580) (lf 9298167919530025418806) (lf 114362699792580) (lf 114362699792580)) (node (lf 1639378441399517284) (lf 81372987424776) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 82209907429036952849072136) (lf 3277173) (lf 115460666966066) (lf 82209907429036952849072136)) (node (lf 1369121227842846736) (lf 95661806960664) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 133605092925651) (lf 119860592590926) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135041812513980628) (lf 846753699786522636) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 18143619751945) (lf 954870333855924252) (lf 114362497499206) (lf 18143619751945)) (node (lf 66524279136297) (lf 9150368772665060474908) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855819) (lf 105014769303588) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527037) (lf 8117450179329202356244) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 846767993437683750) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 981901280086278228) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 97926681115941660810297348) (lf 8265069178910537269288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1099000917779185732) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 3408207) (lf 891820483057057840) (lf 10403029131)) (node (lf 31339370061833) (lf 1116971880478670864) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053955576127045770) (lf 954873077803057216) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958095) (lf 846751500763267080) (lf 1958095) (lf 1958095))) (node (node (lf 1812111379) (lf 10939293760) (lf 9002893914660080746552) (lf 1812111379)) (node (lf 3825623077) (lf 109955995140120) (lf 3825623077) (lf 3825623077)) (node (lf 51132995624981) (lf 138553498501216) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 9396092940) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 1134999476013858856) (lf 134154378182736) (lf 10537361555)) (node (lf 136351858475176) (lf 1008892084880932892) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057693) (lf 129755190755364) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 129752305074196) (lf 974959) (lf 974959)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 8707773021182350671910) (lf 13221601413)) (node (lf 1335331) (lf 927820693310210064) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 109962840309806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798663) (lf 14093639762) (lf 7986798663) (lf 7986798663))) (node (node (lf 1206980094371930116) (lf 3359063) (lf 111057654333488) (lf 1206980094371930116)) (node (lf 15772016811) (lf 138548129792016) (lf 15772016811) (lf 15772016811)) (node (lf 113813078204559) (lf 1008922871206674496) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 7674692286165279014920) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 963877532305375248) (lf 8117459208518689669180) (lf 1220629)) (node (lf 7852236821) (lf 14362001432) (lf 7852236821) (lf 7852236821)) (node (lf 134705007206597) (lf 860264503768612872) (lf 134705007206597) (lf 134705007206597)) (node (lf 140754200461496) (lf 91269397528596) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85835946946058649289785356) (lf 900822190994817082) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260044443) (lf 9150512887853136592924) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232520860) (lf 107764957872176) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958079) (lf 103358119936036) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 8707773023381373927466) (lf 7305658333200028598407)) (node (lf 100617059377319) (lf 9150287701274697891856) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 9298276001523035996206) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 16376389748) (lf 1925227) (lf 1925227))) (node (node (lf 11745222795) (lf 3162467) (lf 1062970465587003440) (lf 11745222795)) (node (lf 91276186993368266130636814) (lf 9298275985030361579536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085573265) (lf 123158724870216) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389599349) (lf 936823496263729160) (lf 8389599349) (lf 8389599349))) (node (node (lf 954848892909928580) (lf 123156241842200) (lf 9002902928456405270596) (lf 954848892909928580)) (node (lf 100617327796375) (lf 756690503600504860) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 76972189581324) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 7231925398996240449556) (lf 2072701) (lf 2072701))) (node (node (lf 121508719763613) (lf 123156241842240) (lf 121508719763613) (lf 121508719763613)) (node (lf 8389107741) (lf 7822203205952626606120) (lf 8389107741) (lf 8389107741)) (node (lf 12986944728738600452128) (lf 945860937054306354) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3187075) (lf 1098976173398310948) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 990906273405468708) (lf 1204357)) (node (lf 1319055) (lf 14362894422) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 7600959370658021179432) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1004423675799896124) (lf 1876131) (lf 1876131))) (node (node (lf 900799099506311300) (lf 3162439) (lf 1062950674377408560) (lf 900799099506311300)) (node (lf 31339370061863) (lf 837748699823554576) (lf 31339370061863) (lf 31339370061863)) (node (lf 114362699776136) (lf 1008908577555349562) (lf 114362699776136) (lf 114362699776136)) (node (lf 1639378441399517284) (lf 747672307484622856) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 114908697059465) (lf 3449251) (lf 1098976173398753330) (lf 114908697059465)) (node (lf 3959840787) (lf 963865983540641816) (lf 3959840787) (lf 3959840787)) (node (lf 133604958691475) (lf 117661971955796) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147479) (lf 97865930522636) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345598996) (lf 1116982328255512604) (lf 13288407110) (lf 10330428900450345598996)) (node (lf 8120705081) (lf 837755296893321244) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675162) (lf 107764957872164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 8707754996888236507156) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 1098969576328527910) (lf 2483101701)) (node (lf 4362346525) (lf 1008923977362178134) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182341) (lf 9150593959243499175976) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 1098987173548294214) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3539279) (lf 990899676335603760) (lf 13624270987)) (node (lf 101716168335497) (lf 7822320286348798918672) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 1135017065582231616) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 990866690986606600) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 734172510832263184) (lf 8707773031077955321912) (lf 5570256915)) (node (lf 4094058517) (lf 117653516058648) (lf 4094058517) (lf 4094058517)) (node (lf 64327672045637) (lf 9150593980134220103758) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 801722100888141844) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 1008913530592428078) (lf 9003002015344788996178) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 7822320292945868685340) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103322218715) (lf 1004410480183771174) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 91262686642212) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 846770192460939306) (lf 2617319431)) (node (lf 1368227) (lf 1116971880478343184) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 116559910174766) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 1099000918718709842) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731940485) (lf 3359067) (lf 990906273405468720) (lf 9731940485)) (node (lf 12684976269) (lf 8043735258429244735504) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092016033906830) (lf 1117010363385823296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 7305793433487435923464) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 1116982327450206224) (lf 8117504244514963456060) (lf 46731190542357)) (node (lf 11363716799950966112276) (lf 16912449560) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1098999269653364932) (lf 860285394489851912) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615675) (lf 801722100888240148) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 1135009371618508858) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 9298113862040845713436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 1564720) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 114354578391076) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 40133852209157) (lf 3506491) (lf 828760191729549360) (lf 40133852209157)) (node (lf 127005875314855) (lf 7379454313390888255504) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874311) (lf 1008906378532094006) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181262891) (lf 5460866824533992112136) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892968591) (lf 3178857) (lf 1099008059235991600) (lf 13892968591)) (node (lf 96218744414351) (lf 900805692213133336) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027399313) (lf 8265069196502723313736) (lf 14027399313) (lf 14027399313)) (node (lf 112434676557187077582389332) (lf 1098953083654569992) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677910023) (lf 756694358065217564) (lf 936856481612562500) (lf 1677910023)) (node (lf 9076653869361651925142) (lf 7895963154052764991516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 9396019212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658288700) (lf 801722104512135188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730829) (lf 136352529055808) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091037) (lf 7379517376979811090472) (lf 16980091037) (lf 16980091037)) (node (lf 123709890896033) (lf 990896933328093234) (lf 123709890896033) (lf 123709890896033)) (node (lf 3285391) (lf 1098979471933243428) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 14764703780) (lf 1204359)) (node (lf 1269903) (lf 15033983072) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 9298059825442386935848) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1004413780731969604) (lf 1892515) (lf 1892515))) (node (node (lf 900812294115631236) (lf 3424585) (lf 909830483788398640) (lf 900812294115631236)) (node (lf 57728185999399) (lf 9297996761853464100880) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328519692063694914) (lf 116560715481146) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 9127100424) (lf 16980484325) (lf 16980484325))) (node (node (lf 114909770817673) (lf 3219847) (lf 103366441533496) (lf 114909770817673)) (node (lf 133602945163411) (lf 100059853537304) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056162730178) (lf 138552693194836) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 103363488743436) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 92369916002344) (lf 114362765934666) (lf 1269787)) (node (lf 66524816023593) (lf 7896044218846057807900) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555817045) (lf 122609640030244) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872510601273245884) (lf 114359142055956) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 101166210285606) (lf 4630618117)) (node (lf 6509830169) (lf 1117015863829921888) (lf 6509830169) (lf 6509830169)) (node (lf 8412670170696942895236) (lf 9297996778346138517550) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 14966931530) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3293521) (lf 909835981346619440) (lf 7453250302387237781643)) (node (lf 101166412513416) (lf 9150485859658302554128) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 14630469696) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248919761) (lf 9002812823478508863496) (lf 17248919761) (lf 17248919761))) (node (node (lf 12013707411) (lf 837759150552727568) (lf 120958627840056) (lf 12013707411)) (node (lf 7852154901) (lf 138546787123224) (lf 7852154901) (lf 7852154901)) (node (lf 12544308434414017740820) (lf 9298276022413756923988) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872528070710259417144) (lf 936830091722522644) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698373275) (lf 900819991971561526) (lf 134156257230956) (lf 14698373275)) (node (lf 103916399648939) (lf 113260167282716) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 1004423674323501094) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 11140382756) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 6789203553321033809962) (lf 10134560903)) (node (lf 1368103) (lf 6862891436130552741904) (lf 1368103) (lf 1368103)) (node (lf 118211393151111) (lf 138550143057966) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500738633) (lf 1564776) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1171471) (lf 3318163) (lf 14093533232) (lf 1171471)) (node (lf 12617859212) (lf 8265105194513416765456) (lf 12617859212) (lf 12617859212)) (node (lf 53331750412305) (lf 1135026961187029056) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 882780300735184904) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704491029) (lf 89620666875928) (lf 120958896275516) (lf 5704491029)) (node (lf 93696104730989123407855654) (lf 1008922871206674456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 12818907144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599003) (lf 891794094777827348) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 1335360) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 9298140883638609985564) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 134153237332016) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 134148203610148) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 936846584397054000) (lf 40134926082057)) (node (lf 127005338427527) (lf 8264898028930557345808) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 6936606350433440595976) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 3342697) (lf 103366038880306) (lf 26939175854089)) (node (lf 1071961176664260750) (lf 783718697226534936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 50033618231379) (lf 8265105225299742343240) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 7674512144379207122956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838921751) (lf 819744752848519196) (lf 120959433146436) (lf 5838921751)) (node (lf 4362543159) (lf 6862972507520915324956) (lf 4362543159) (lf 4362543159)) (node (lf 67626072694859) (lf 860280997248581652) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 7748461254658811691028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414157133615939724) (lf 13423370312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 837761893963087912) (lf 516151) (lf 516151)) (node (lf 1153045214564843680) (lf 891817741928415288) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 1062952873400696868) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 107759119400996) (lf 286725)) (node (lf 221207) (lf 1135017068199903304) (lf 221207) (lf 221207)) (node (lf 70922862567473) (lf 11274813480) (lf 70922862567473) (lf 70922862567473)) (node (lf 942147) (lf 14966784056) (lf 942147) (lf 942147))) (node (node (lf 110510650499207) (lf 3547567) (lf 846777889042399280) (lf 110510650499207)) (node (lf 8486322021408760414342) (lf 95667175669776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514274869385) (lf 136351656640566) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 6567707497755597504520) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398537) (lf 3342701) (lf 111062620389426) (lf 44533509398537)) (node (lf 35737416622097) (lf 954855485616750616) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438002440724053245970) (lf 9298276015816687157320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 91268860657676) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429905047) (lf 10940022812) (lf 1098986069003403332) (lf 14429905047)) (node (lf 35737953558553) (lf 7822203199355556839452) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139091) (lf 12819005460) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 9002857866071852417044) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597579) (lf 3375389) (lf 134148204068900) (lf 1597579)) (node (lf 1826967) (lf 1008919579315667022) (lf 1826967) (lf 1826967)) (node (lf 11953940565910847266882) (lf 123156577386536) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876069) (lf 14966882372) (lf 1876069) (lf 1876069))) (node (node (lf 5033385995) (lf 3293515) (lf 103361072824368) (lf 5033385995)) (node (lf 31338833158153) (lf 963849490866372624) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416439435) (lf 9298167921729048674362) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 747672311913824264) (lf 7449731119) (lf 7449731119))) (node (node (lf 936836693155233928) (lf 3539325) (lf 7748515317645549535288) (lf 936836693155233928)) (node (lf 1089973376418857106) (lf 12482723864) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 136354072559706) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 8117504218126684389388) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644179) (lf 981877088682983464) (lf 115462680232016) (lf 3959644179)) (node (lf 136351858475176) (lf 927827290380304412) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605853) (lf 120952655151140) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056831) (lf 9002956945263654748180) (lf 1056831) (lf 1056831)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 9002857875967457067046) (lf 10000343173)) (node (lf 15100813469) (lf 79169132363792) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768226848834) (lf 1008901980485582894) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986815079) (lf 13959422032) (lf 7986815079) (lf 7986815079))) (node (node (lf 1206973497100812292) (lf 3293523) (lf 1062958370958917680) (lf 1206973497100812292)) (node (lf 10994736881380117200906) (lf 119856431841296) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967751) (lf 1008919572671742016) (lf 131405666967751) (lf 131405666967751)) (node (lf 17181819088) (lf 101164197019656) (lf 17181819088) (lf 17181819088))) (node (node (lf 14161240211) (lf 13087408144) (lf 8117450201319434911804) (lf 14161240211)) (node (lf 7852204053) (lf 1135017065582231576) (lf 7852204053) (lf 7852204053)) (node (lf 134704470319301) (lf 9298276029010826690656) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410315284664) (lf 1098959680723779604) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237020685) (lf 1116999922186387510) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 136349911810076) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520916) (lf 1098983323848310826) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023647) (lf 11408850980) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 9002857878166480322602) (lf 11208417415)) (node (lf 56628540137479) (lf 7822122127965194256400) (lf 56628540137479) (lf 56628540137479)) (node (lf 8486430125394151096454) (lf 8265123225404600696878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 15839518828) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956871) (lf 3490145) (lf 15838576688) (lf 9731956871)) (node (lf 15839232140) (lf 9298140877041540218896) (lf 15839232140) (lf 15839232140)) (node (lf 123709085573321) (lf 116561655005256) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 9002902895471056437256) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 13086752792) (lf 7674737355146901635140) (lf 954848892909928580)) (node (lf 135802102669491) (lf 1117012562409111576) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248672278) (lf 1099000913752653832) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 1062930883168043028) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 117658683621440) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575901) (lf 783718698434543656) (lf 4362575901) (lf 4362575901)) (node (lf 70925010313297) (lf 1004410480989077554) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249018081) (lf 936846584397053988) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 1098987168514752548) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 14228414548) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288176160) (lf 1116985074618204200) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925349) (lf 1004418178241675324) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111941) (lf 3260741) (lf 936849882931986480) (lf 110512261111941)) (node (lf 31338833174565) (lf 9297942718657935556624) (lf 31338833174565) (lf 31338833174565)) (node (lf 936859236700815496) (lf 900822184887844922) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1639378441399517284) (lf 8117233999950018412552) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 82209907429036952849055752) (lf 3252619) (lf 120958225186866) (lf 82209907429036952849055752)) (node (lf 1369129474381381648) (lf 900815587817930776) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 118211795902611) (lf 123159127523406) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982748884) (lf 882782497342357516) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 31337759285257) (lf 981874339434151964) (lf 936857581124190278) (lf 31337759285257)) (node (lf 66524279136281) (lf 9297942725255005323292) (lf 66524279136281) (lf 66524279136281)) (node (lf 120410684874907) (lf 122607492284452) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 9002893894868871446548) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1089541) (lf 3490077) (lf 11140464678) (lf 1089541)) (node (lf 1318945) (lf 1008922877850550356) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 9150539916047970631720) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 13289119814) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3440975) (lf 909834881834975280) (lf 11476770955)) (node (lf 57728186064937) (lf 1134986279256588304) (lf 57728186064937) (lf 57728186064937)) (node (lf 1053962173196812426) (lf 963880277192015936) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1958063) (lf 882780298319101960) (lf 1958063) (lf 1958063))) (node (node (lf 3422724115) (lf 123156241842243) (lf 108863999754296) (lf 3422724115)) (node (lf 3825623061) (lf 524312) (lf 3825623061) (lf 3825623061)) (node (lf 64327135158341) (lf 138555109113976) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 134149814779916) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 900827139535339566) (lf 9003002014245277368400) (lf 10537361547)) (node (lf 16644513960) (lf 1116978477548437532) (lf 16644513960) (lf 16644513960)) (node (lf 68725718556701) (lf 134153237332004) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 134150351650836) (lf 974943) (lf 974943)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 114360350015526) (lf 13221666949)) (node (lf 303139) (lf 954842291477086224) (lf 303139) (lf 303139)) (node (lf 118211393167559) (lf 8265042160611307880494) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 14966997074) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731940491) (lf 3424599) (lf 1062960569982206000) (lf 9731940491)) (node (lf 12550758539) (lf 9150512881256066826256) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 1117009263874179136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 103363220307976) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496403) (lf 981874338628845584) (lf 891816087292264508) (lf 15944596496403)) (node (lf 7852040213) (lf 14630469656) (lf 7852040213) (lf 7852040213)) (node (lf 121510330671253) (lf 860268901815189512) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 8707610881700160389140) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 12483584058) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 8043735265026314502172) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135028616763703452) (lf 122609103093808) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445859000902036996286) (lf 107756703318052) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1122313) (lf 3522871) (lf 114360618450986) (lf 1122313)) (node (lf 96218610196615) (lf 9297861653864642740240) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453701) (lf 102266795671606) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255283307) (lf 1099000919389798492) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892706443) (lf 3195235) (lf 1098999263142838320) (lf 13892706443)) (node (lf 91277957943850287122169870) (lf 783712100156669976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 136352864600136) (lf 14027448465) (lf 14027448465)) (node (lf 8121131093) (lf 120955406614536) (lf 8121131093) (lf 8121131093))) (node (node (lf 116558702747780) (lf 136350381572120) (lf 111063828348996) (lf 116558702747780)) (node (lf 135801968418983) (lf 7379454319987958022172) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 122604942032908) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366109) (lf 7305712375291212873748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386137229) (lf 123151745310784) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 8264925063722461151272) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450695200) (lf 1004418177570586674) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 846777889042399268) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 1098992666072973348) (lf 1335429)) (node (lf 1564833) (lf 14631067738) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 7896107275837910876200) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 891820491177246788) (lf 1925351) (lf 1925351))) (node (node (lf 7379454313395251101828) (lf 3211591) (lf 1098979471933243440) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 102264245534736) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 109963645616186) (lf 1663051) (lf 1663051)) (node (lf 200119438647396) (lf 74770012209160) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 88520417976457) (lf 3506553) (lf 7231970454783723536440) (lf 88520417976457)) (node (lf 7718002739) (lf 1008901980485435416) (lf 7718002739) (lf 7718002739)) (node (lf 133605361377491) (lf 119860995244116) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 7674674273965792755724) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428896601853558792) (lf 1134996726765027356) (lf 134153707094086) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 7379535384781250838556) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029609626) (lf 122608700391460) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 9002902902068126203924) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 6789203551122010554406) (lf 4630585349)) (node (lf 6509830173) (lf 1117010368419266646) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276696404162) (lf 9298167911833444024360) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 1004418179181199434) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3178833) (lf 107759119401008) (lf 11476885643)) (node (lf 101166412513416) (lf 7896107262643771342864) (lf 101166412513416) (lf 101166412513416)) (node (lf 43435743043599) (lf 13825065024) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 74773770403848) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 878287698908119056) (lf 114361557975096) (lf 5570453523)) (node (lf 7852236851) (lf 119852807749656) (lf 7852236851) (lf 7852236851)) (node (lf 51132995510293) (lf 9298167932724164952142) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515496) (lf 846758097832935444) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111123) (lf 1116999921649516590) (lf 14764802140) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 7896107269240841109532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977949) (lf 1004413778718703654) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 801731996492808228) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764803079) (lf 3326251) (lf 11408900138) (lf 4764803079)) (node (lf 1400995) (lf 1134986279256260624) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 119858445107246) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 14765514844) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537279629) (lf 3391835) (lf 114356189265968) (lf 10537279629)) (node (lf 15906349227) (lf 8265096187314162008080) (lf 15906349227) (lf 15906349227)) (node (lf 1712209) (lf 1135024762163740736) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 7674728314962298044424) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677893637) (lf 1116999919636250640) (lf 936852083566051388) (lf 1677893637)) (node (lf 11363716799950965997588) (lf 963883575726948376) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 990909030104334484) (lf 882810539452432392) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8255266907) (lf 828743699055116308) (lf 8255266907) (lf 8255266907))) (node (node (lf 86322065875085) (lf 109962102112320) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 8265105201110486532124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 778288) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 393252) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 22541666230281) (lf 3522875) (lf 846774590507466800) (lf 22541666230281)) (node (lf 127004935774343) (lf 92368640737296) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120453641) (lf 1116992771199598646) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 630578717038575624) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 6936804531906789441586) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 10469212184) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206673) (lf 8265096218100487585864) (lf 15101206673) (lf 15101206673)) (node (lf 139104933028083) (lf 666609713080860684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691192343) (lf 783712100156727324) (lf 115461874925636) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 8043537106642709839900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 14966423564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 9002812830075578630164) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6936696433977169445004) (lf 138549404860480) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138551150198940) (lf 100066832859176) (lf 138551150198940) (lf 138551150198940)) (node (lf 1153045214564942032) (lf 105015306682418) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293443) (lf 936852081955274788) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 852004) (lf 1335431)) (node (lf 1564827) (lf 16912769148) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 113260972589096) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 936856487451033668) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3162443) (lf 936852081955274800) (lf 1138699)) (node (lf 57727112241161) (lf 900799095143661584) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175256455500754599946) (lf 123157785346106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941733) (lf 990866690986508296) (lf 1941733) (lf 1941733))) (node (node (lf 720655664502898824) (lf 3375485) (lf 8117414170323392626744) (lf 720655664502898824)) (node (lf 133603213598867) (lf 12214255640) (lf 133603213598867) (lf 133603213598867)) (node (lf 8043744303020015894674) (lf 119861129461846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 107761535320076) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378259) (lf 900812295390167080) (lf 120959835799626) (lf 1946378259)) (node (lf 66524816023577) (lf 8264979100320919928860) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 1564708) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 8117504222524730900500) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 828753597881057318) (lf 2483200005)) (node (lf 4362346513) (lf 1135030262339436640) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 900815587818078254) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 1004423676739420234) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3162451) (lf 936857579513495600) (lf 1155085)) (node (lf 12349415560) (lf 9298059812248247402512) (lf 12349415560) (lf 12349415560)) (node (lf 100949364644899552838074382) (lf 15033172032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753462198480) (lf 6936804508817045258248) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14161191059) (lf 89619861864464) (lf 12348883000) (lf 14161191059)) (node (lf 4094107685) (lf 13422362648) (lf 4094107685) (lf 4094107685)) (node (lf 12544308438262509764628) (lf 9150593984532266614870) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710125199416) (lf 945837291111481364) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 8043618171440365453450) (lf 13087719478) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 116558702215196) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218709) (lf 882810541734133802) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056431) (lf 91266444738596) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 6936777505910978658346) (lf 11208302727)) (node (lf 30239724216359) (lf 702640711002193936) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486173319) (lf 8265069182209072152622) (lf 127007486173319) (lf 127007486173319)) (node (lf 66527500509225) (lf 852063) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3154255887) (lf 3375457) (lf 990907372917112880) (lf 3154255887)) (node (lf 15839232170) (lf 9150548910053085855760) (lf 15839232170) (lf 15839232170)) (node (lf 53331750363153) (lf 1117015860944044096) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315731) (lf 9002893888271801679880) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980732527781374738436) (lf 92369915805720) (lf 12617318460) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 1117009263874179096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 9127583752) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980598971) (lf 909808493555744788) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 548928) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 9150593952646429409308) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 134155384815664) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 828760191729549348) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 79791760533807327459983364) (lf 3440961) (lf 11945787440) (lf 79791760533807327459983364)) (node (lf 127005875298439) (lf 9150341744470226436112) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 9150485880549023481910) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 76974940848136) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 3178861) (lf 9002857882564526833714) (lf 44531361898505)) (node (lf 1071961176664227982) (lf 819747494782369816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63228026216531) (lf 9298122893429356281928) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028053) (lf 81373255860236) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159251) (lf 837759151358033948) (lf 13154189380) (lf 12282159251)) (node (lf 3825655849) (lf 783712101364776988) (lf 3825655849) (lf 3825655849)) (node (lf 104575551798932480008470554) (lf 105013292957716) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245789) (lf 101165002326036) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414155484147122316) (lf 963880282359513160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 7379535391378320605224) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1004413779926663224) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 1098981670956531748) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 1062957271447273508) (lf 90119)) (node (lf 221199) (lf 13825761358) (lf 221199) (lf 221199)) (node (lf 96716463925156082222497824) (lf 954855485616947240) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 942115) (lf 105015709335608) (lf 942115) (lf 942115))) (node (node (lf 110512261111943) (lf 3178821) (lf 882806686598234160) (lf 110512261111943)) (node (lf 8486322024707295297670) (lf 7600842263873569800208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 138550679928886) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 7231790284410349322248) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82209907356971112272592904) (lf 3285391) (lf 114361155321906) (lf 82209907356971112272592904)) (node (lf 35737416572945) (lf 1008898681950502936) (lf 35737416572945) (lf 35737416572945)) (node (lf 102158438020455122562727954) (lf 116562057658446) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863572) (lf 801717702841729036) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 963870385950048390) (lf 13087506460) (lf 111063962566726) (lf 963870385950048390)) (node (lf 66524816023607) (lf 7895990175650529263644) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439131) (lf 9932890132) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719037) (lf 7748515297854340235284) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1335443) (lf 3391773) (lf 801731996492890150) (lf 1335443)) (node (lf 1564815) (lf 1117005970372755534) (lf 1564815) (lf 1564815)) (node (lf 11953868501719538221060) (lf 136350717116456) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315726437) (lf 107764958167108) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033517067) (lf 3342667) (lf 1062952873400696880) (lf 5033517067)) (node (lf 57728185999397) (lf 981863889644290064) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173398212802) (lf 13422362688) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1958123) (lf 801715503818473480) (lf 1958123) (lf 1958123))) (node (node (lf 936836693155217544) (lf 3359103) (lf 107764488110136) (lf 936836693155217544)) (node (lf 8929061901273685835922) (lf 1008908577555300376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995625029) (lf 138553095848026) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 115458116829196) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 1008898686447255592) (lf 120960238452816) (lf 6107389979)) (node (lf 16644513974) (lf 954848888547180572) (lf 16644513974) (lf 16644513974)) (node (lf 68725987057749) (lf 122610311200804) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 120956211920916) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 7453376409769309945894) (lf 13221568645)) (node (lf 15100813457) (lf 900799095143333904) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 1116988373153087534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 14966980688) (lf 7047274567) (lf 7047274567))) (node (node (lf 1206980094371930122) (lf 3342675) (lf 1098987168514752560) (lf 1206980094371930122)) (node (lf 12550791339) (lf 123154966773776) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 1117005965339246656) (lf 114912858267791) (lf 114912858267791)) (node (lf 17181802704) (lf 828737105206640648) (lf 17181802704) (lf 17181802704))) (node (node (lf 14161436819) (lf 954870333050617872) (lf 7674737350748855124028) (lf 14161436819)) (node (lf 4093943829) (lf 13825064984) (lf 4093943829) (lf 4093943829)) (node (lf 117112149942421) (lf 122608163479612) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708437688) (lf 747678905225494548) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51131384569877) (lf 1135007172595253302) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109995) (lf 138548935098396) (lf 138001260109995) (lf 138001260109995)) (node (lf 1008927827197329564) (lf 122607492284464) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023615) (lf 97859890708516) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 107763548586026) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 7895909104260166680592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 9150593962542034059310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196222757367775272) (lf 16376127604) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11745239183) (lf 3514795) (lf 16375513136) (lf 11745239183)) (node (lf 1433647) (lf 9150593946049359642640) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 117661166649416) (lf 14027448521) (lf 14027448521)) (node (lf 8389566579) (lf 114358336749576) (lf 8389566579) (lf 8389566579))) (node (node (lf 116558702747794) (lf 1335320) (lf 108864805060676) (lf 116558702747794)) (node (lf 101717107859607) (lf 1117015860944044056) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248573974) (lf 860268902083624972) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 1098959680723877908) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 119857706909760) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389140541) (lf 7379481348182792060968) (lf 8389140541) (lf 8389140541)) (node (lf 53332555735073) (lf 891817741525762098) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105569) (lf 11945787428) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 13556596772) (lf 1106053)) (node (lf 1319067) (lf 14227767363) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268019740704) (lf 1134999473396121640) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990885) (lf 12819333180) (lf 1990885) (lf 1990885))) (node (node (lf 110512261177481) (lf 3293509) (lf 12348489776) (lf 110512261177481)) (node (lf 22542605918217) (lf 819734301314039824) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514207752328) (lf 12482773050) (lf 110514207752328) (lf 110514207752328)) (node (lf 200118431989860) (lf 8707529810309797806088) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 79724190736521) (lf 3375481) (lf 11946229810) (lf 79724190736521)) (node (lf 1466419) (lf 11677319192) (lf 1466419) (lf 1466419)) (node (lf 133605361361107) (lf 136353267253326) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147507) (lf 9395634188) (lf 8121147507) (lf 8121147507))) (node (node (lf 84626873552489231146975240) (lf 1008895937198424092) (lf 115462009143366) (lf 84626873552489231146975240)) (node (lf 4362543145) (lf 819740898383806492) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675210) (lf 105015977410596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 7453376399873705295892) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 872488965) (lf 3522845) (lf 91266444820518) (lf 872488965)) (node (lf 2214830105) (lf 1135023667417153620) (lf 2214830105) (lf 2214830105)) (node (lf 125908377215173) (lf 8265105207707556298792) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 13288333382) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3457359) (lf 936856480001851440) (lf 13624254603)) (node (lf 57727649128457) (lf 109960827043856) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058124478159274122) (lf 1008916274136809536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 936823494652854280) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 89619861536784) (lf 891813888269008952) (lf 5570207763)) (node (lf 7852204083) (lf 113254932676632) (lf 7852204083) (lf 7852204083)) (node (lf 46734814781461) (lf 7896161339924160348238) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 990868890815528972) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 11678277678) (lf 120960372670546) (lf 12550643867)) (node (lf 1531963) (lf 1134992876326354972) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 134155384815652) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138689183988937637950) (lf 9003001981259928535060) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 882786900221427845) (lf 3162411) (lf 120957419880486) (lf 882786900221427845)) (node (lf 319523) (lf 981863889643962384) (lf 319523) (lf 319523)) (node (lf 127007486189767) (lf 9150485876150976970798) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 1004423677276291154) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246859) (lf 3473751) (lf 1098989367538040880) (lf 10537246859)) (node (lf 15772115115) (lf 9298086833846011674640) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297806) (lf 1135023662652096576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 8117414143935113560072) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946329107) (lf 1008895936393117712) (lf 111063291478076) (lf 1946329107)) (node (lf 11363464596172407341076) (lf 15033171992) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 134705007206549) (lf 105012487651336) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615731) (lf 7453250299084138692628) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 13087752250) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 8265096193911231774748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232471708) (lf 122609640030256) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105473) (lf 108856349163556) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13745036271623) (lf 3359035) (lf 120957688315946) (lf 13745036271623)) (node (lf 127005338443943) (lf 6862945479326081286160) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 900819985864589366) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 134153237332072) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222791) (lf 3309923) (lf 129749620686896) (lf 11745222791)) (node (lf 91277957943850287122137102) (lf 837755296490422296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206729) (lf 138551887888456) (lf 15101206729) (lf 15101206729)) (node (lf 8389566565) (lf 9127657480) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 136352529055768) (lf 114362363281476) (lf 1237015)) (node (lf 7010591510958326464662) (lf 92369446043676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 882810539720867852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658419804) (lf 7674647256766074994708) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572181645) (lf 123158389325888) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091067) (lf 9150368779262130241576) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095471648) (lf 12819251250) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227907) (lf 12348489764) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 14093533220) (lf 1597573)) (node (lf 1826977) (lf 14631329882) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 8265042157312772997160) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1004411581708681284) (lf 1990887) (lf 1990887))) (node (node (lf 900812293645844612) (lf 3293511) (lf 882808885621522480) (lf 900812293645844612)) (node (lf 57727649128487) (lf 7896044212248988041232) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979639883) (lf 8265042167208377647162) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 801715503818375176) (lf 16980484331) (lf 16980484331))) (node (node (lf 114908697043081) (lf 3539321) (lf 7305757431078695960632) (lf 114908697043081)) (node (lf 102816619585683) (lf 1116988373152940056) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605092909203) (lf 123159530176596) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896951) (lf 101164465455116) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330428900450345598984) (lf 783718705078321192) (lf 9003002008747719229510) (lf 10330428900450345598984)) (node (lf 8120639513) (lf 102265050841116) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956382669815962) (lf 122609103093796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 111060607123476) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 6936777503711955402790) (lf 1409392645)) (node (lf 2214797329) (lf 1008926174237950042) (lf 2214797329) (lf 2214797329)) (node (lf 954873085387358340) (lf 100067235512366) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564517) (lf 13557555274) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624369291) (lf 3211601) (lf 1062957271447273520) (lf 13624369291)) (node (lf 12349415590) (lf 8043681215233716191248) (lf 12349415590) (lf 12349415590)) (node (lf 100949364644900102929465414) (lf 14227767360) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 1098953083654111240) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 756694357259911184) (lf 115461069619256) (lf 10134659219)) (node (lf 3422855189) (lf 123151745286168) (lf 3422855189) (lf 3422855189)) (node (lf 64327672045589) (lf 9150566961834990714964) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 882786895388770324) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627467) (lf 1135014320159031342) (lf 134155183489116) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 8265042150715703230492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 12819152934) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105567) (lf 828753594659684388) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 990885382684278826) (lf 4765048839)) (node (lf 1466531) (lf 6198808649475800924176) (lf 1466531) (lf 1466531)) (node (lf 127007083520135) (lf 123156980039726) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 14764728412) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246853) (lf 3195229) (lf 1062963868517138480) (lf 10537246853)) (node (lf 15906201741) (lf 9298113855443775946768) (lf 15906201741) (lf 15906201741)) (node (lf 53331750412361) (lf 1008926169741606976) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 107761266884616) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704458261) (lf 1134996725959720976) (lf 9002947960054632546364) (lf 5704458261)) (node (lf 1499191) (lf 1008919572671741976) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 891817738707189768) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8255135803) (lf 846758097833033748) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 109964249595968) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 9150548916650155622428) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1826864) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 120952453464100) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 882803388063301680) (lf 40133852274697)) (node (lf 100617059360903) (lf 7822176171160722800656) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1135007169977516086) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 630578717843881992) (lf 16846266603) (lf 16846266603))) (node (node (lf 1187857) (lf 3228009) (lf 101167015591986) (lf 1187857)) (node (lf 855780147877691534) (lf 1008892084880637976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1008921229322158224) (lf 9150539933640156676168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905641320661) (lf 666609713886167052) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838675991) (lf 783712101566103580) (lf 8117513256112264724548) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 8264898035527627112476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1098983321835044876) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 6936804515414115024916) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117288054694580748428) (lf 138551552344128) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532543) (lf 8264961092519480180776) (lf 532543) (lf 532543)) (node (lf 1013431976714698912) (lf 1098983324385181746) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3318163) (lf 12616957988) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3473689) (lf 15838576676) (lf 1597575)) (node (lf 1826971) (lf 16912449603) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 116559507521576) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 945863686705791044) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3195211) (lf 945859281344233520) (lf 2885787659)) (node (lf 31339370061861) (lf 9664200720) (lf 31339370061861) (lf 31339370061861)) (node (lf 12175328513094792527882) (lf 136351925076026) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2072813) (lf 74773770305544) (lf 2072813) (lf 2072813))) (node (node (lf 7674566190327676371080) (lf 3391869) (lf 846777891995222072) (lf 7674566190327676371080)) (node (lf 837769598262853778) (lf 1116992771199516696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929188018558074372242) (lf 123159664394326) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 8117450174931155845132) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378251) (lf 11275624488) (lf 13556842570) (lf 1946378251)) (node (lf 66524279021593) (lf 9297996768450533867548) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555816989) (lf 778276) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 9002947938064399990804) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 9002839861568947552294) (lf 4630683653)) (node (lf 6509830161) (lf 702640708586242064) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 11677466670) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1062972121162809418) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559947) (lf 3195219) (lf 13288128560) (lf 15944059559947)) (node (lf 1400875) (lf 113259361976336) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 16643981376) (lf 114912858300615) (lf 114912858300615)) (node (lf 17181819116) (lf 7231952413996934955016) (lf 17181819116) (lf 17181819116))) (node (node (lf 12013723795) (lf 107212047908880) (lf 129754720993336) (lf 12013723795)) (node (lf 7852236857) (lf 954873077803057176) (lf 7852236857) (lf 7852236857)) (node (lf 121510330785989) (lf 9298167937122211463254) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554745) (lf 9932406804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 981884785264377910) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 117658213859356) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890928797) (lf 1004418177033715754) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056415) (lf 93461709930532) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355786375) (lf 3309873) (lf 6936804527508742930474) (lf 13355786375)) (node (lf 30239724199943) (lf 7379400270195359711248) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023044231) (lf 9150512897748741242926) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196222757368004680) (lf 1826920) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5301739535) (lf 3408225) (lf 1098993765584617520) (lf 5301739535)) (node (lf 15839084684) (lf 9298122862643030704144) (lf 15839084684) (lf 15839084684)) (node (lf 1513262256791076936) (lf 1135030259721961536) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16846315699) (lf 7674737322161552801800) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670547) (lf 4295254040) (lf 129754989428796) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 1008923970718318616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 14966390792) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315739) (lf 9932505108) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730843) (lf 1597504) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124061) (lf 9298167905236374257692) (lf 4094124061) (lf 4094124061)) (node (lf 1827031) (lf 860288695843356722) (lf 1827031) (lf 1827031)) (node (lf 2105597) (lf 846774590507466788) (lf 2105597) (lf 2105597)))) (node (node (node (lf 79791760605864921497911300) (lf 3473729) (lf 97863514603568) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 9297915697060171284496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 116560447045686) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 8117197971152999383048) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 3195245) (lf 107764085456946) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 92363272028184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 8265123239698251857992) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641205973) (lf 882782497342259212) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642899) (lf 89620667170844) (lf 134153572876356) (lf 14429642899)) (node (lf 3825655833) (lf 7379481341585722294300) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961242) (lf 882810540257738772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 9002839851673342902292) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615890572) (lf 1008916278633300040) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564859) (lf 102265856147496) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 12348547128) (lf 876645) (lf 876645)) (node (lf 3383707) (lf 945863679390810148) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p37730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2464475524d8d1222743208259228244c40578f17007248cc42787eb107648e419c90f6a467096489880b920c219c4344889d0c82093404e82c5075e48ca12cc89d228209649268feea4a31224049524d8c2618441a683391efa43dc022813b005547de338868e9187119c896425984b2493488d8fef00723c5c46182d320c1230e12c8fef00ba40ec148924f227e093c02f912d0c8e014484782e923ee230a927c63d1fde0104893524d913a21168a083491fdd096642282591fdd49264459247921a240212cc05d2076093c312829104b121167f7805100be44b441d87eb108a017481d824f0c8e0a44133924720c20ba4847524780be44b442087f7111e10543129247227e18f4893846f0851491e306861300be44b4323805d207620ec3f5884500a2093c148826705ce0b44134835711d6105402d8059113a18943088e011c0a491c2358473226a4924304866f226212b40dd822b0236492e15b8098a493006c8a086130c1e1b3419190f6a48f20f43f688f500be44b4913c6470cc522763128fef248e4924925883d113a1fb430088f5244e198a925cfef0c7e449c0208625248549269238fef0c7e449c020824d0c7644fc31286110c1611ac23c846f08fa44d48968ec500be119425f91310cde22749138258a48f3fbc31f91270082104c3129247085247e623591f8a48f3fbc31f91270082189444787f71082490e8e792278546423a44ec8410fee223c7f7863f224e01042098625113a3df49138428a47b12c425f912d0c8e015422352278c7e449c89e86130c22182c7008e0508d611e4237847d226a44b4762805f08ca0114263802b2412046c049489d90821fdc447883b0fd622747f7863f224e0104209913d0c4a1844305923d226210a4235847908de11f489a912d1d8a017c23284b1093e028478b8043244d48f631f91270c221834921923d0959490e7f7863f224e01042098625085948f62978535247744ec2c19136a47344f431286130c22183c3058e011c0a0d348e78f7d05120aa41488349009a04ec762903b064a0c8c88d805d06d60a0c1de802b01d608ac0f18162a4531cac0c28372a3f347e491e9130a3f344f491491f9110e1fac44e84130c160274012801908de44b423284b1093e19cc83080ad1e2e222c3f888090c4a027491c80c4a45300ec01a8f171d8a48a491d51f988261894305809d004a006492191410c7644fc89e866f08de44b423284b123f1491644e87eb11fa1a3a921c4130c4a10b429292230a6614b47be913b226e490c012860f004214840dc851f0c1600640088e011c0a11942b580ed045607940b5523da47a490e896846f2279490689b923f8b06148291ec60b004a006423284bf247744d423c913ca473223c3fb88411fde03dc00c8011239e0a2404a92379d8a03fc8475235897e1192919c60f0046008431f91411fde0ce419290f6a3f31a3c8fc849ea4633fbc04e8025002248c47be84370c7a44fc33784170c7e4504312854d0a8e44ec89b876d0af2483c8fc84a0a46318fc1a69140a45f19bc347522d80320044049522b8076094431c8258a45300640089227822e024a912c41324463df40108011084a10a4299803b22763c5c0f78164a44718d401f85390859488636f87670649487e39581850ae1487611a820d0bda20c449488dca43715dc2c1913708321b2c0978506a43320fc90bc7f112021a3a90ac04b0871484e41088e71229484635586c282db1ab417e416787f605d438a835f0e762194494890e813705b400981668133026c0078098a41b176c2fd4695883e4832348c6950bfe1a42363d20902c51b0636087b50d8d483e3378692a41b1a1405c84aaa4171d941e75209827204dc1155203a40621128e1c6b7099d0bee20182fa8f3707540f080cf045604dc8e147998f321ec43cd51c384a6036401581d503c2470a8edc25723b521362f084ce8ff71fec426489791b6225a903c919113900163f5889280030014000864904cd48164499203923223ca8fac41b23e9480648c884e912b225444f48c3800a000c33882c28fe71fcc46151ff8c8e111a8fec7ed11e922563f68894a3f700bc78051f9913a246447e51f7908e099a8fac63f0aa210f217bc40305ed229620d8483087121463fb88a4908f211c48d8850a3e7246442251f191c6204e4848812a3df090c06881f6a3db05fc0c1802aa3d706040be802aa3d3177407480e5005614442c985910d0212aa8f3c0dd060a042a8f2c069050924764378929123910361fb840ca3c704ec191470d8106022401547078e1a183c38351dda3ba47868ef839707022c6a8efd1dd18ea0dfc59c51dd87260dec1c88b1ea3b704ec36b8322a3b3084410c81faa3af06b40d884ac9fe706bc0d68ff2a3ab084c10d81faa3a711bc23e8ee0a3a30d841d351cf849a09628e6c2530c2e0c641434329865243e48e68ffd065643f27eec7b90f620b341e943299fba0cfc194833d1fd547268e4833f067a3f6a8e6c32f06863f7a8e5cfcb067241d28e3c579142d43e67ee91c69fe704ec015861f06493f767f9833506923f727f9cff3066243e28e4cfc9069242528e3cfed21ea0ce4890496f87220e4c4b751c580c2470e032822aa383012c21e51bf809205aa73ace75237e00bc0198ef4a37f39d474080391ce539d60188037007a39d28dec2410815) (ReplayFast.packedGroup 6 0x16f42fc50a39ec2428c0e18f109fbb06dc7ee52b9a57214c42968f88a5733e8429c91748a3f108428f52b78806039c0b651778a6245da95ac1b92567038c11552b1846a23a40e7882f910a20ba58fc241163d3ffe3ae83ce9e7b3cf47ff8f370a56400a2f8c5d30be14abe023843aa55b45f47d4853523694aae35486a70c452c6e47089119226244257fc5d3046a16a42f64afd96364aac57f838715f94aae1ce838d17e12c6e1cf838b07362c6a8d9c05d230301140484b099f5e460429791b28a3f1b8428f438987122c22954c42108361562953c1ad019e07d263ac7df0d3e1e4a5fcd0b91ece14bc86f451f828e147a58fc5d30fb617b4919840c87a30ffc1e8485590ee21521c4c38907320e145fc4389981a0e2463a4b09963e2c241c18b38a54b04f429052a3802e007c04852a1a0324a6a94fc01b01214a7680b852720014a6e02e8284a53317742ef851aa033195432887cc9e831d741e84f3da0323cf42938f40a03314d42979018a4371f7c90d52978842147a94ac8f91007236c401529386ea060404b529181ba0bba1e9c3ff07a54a3e1ff875d07a54a360d781faa5171f443758772a513090c06a812285fb100c17e52878c561992942c2f90d631ad43588622884f104c213528384a2027c16245fb89de1f9c2fd52818926123c2628468a4ff49fc8be847722cd49fe23e8471232539e673c8ea902023c2273cc103020a39e293ec7bb0f621d2293dc3ff0da61b5c1ea5279807649ca93bc3ff0da61b5c1e7527584a2029c16252738c6210b2447c8db111d49c631d878b0e09205e43b8816a4df185430b8768a3cb195c8f2526d82b6073a17fc7c10f7a1eec13c837704420bfa935c7d5081549a606a80cf0f3601840155267882618c42145265883a17842ef8468824f029c1614121824e084c0905263828e148a1aec3fb06b91fc63f88888a4630fdc9185261806a10a292fc41d00c603cc234525d805647ac18d8372a4b702bc2545259836206b425452578bbe47b401581ab0455494e43c88579252215a927c5d30bde0734926c8df248b2484413428384a60a0a920c0af0955479612991e4a47f1a0425584a700461d7c311523d8eb616ec3cb51c38bc203cc8e1523b815e12b2267c41d05fa133c0348468a4731d7c2878592a46b174c12092310bde48ce44088e591ce2392918c241081d48ae3ab81a7076d48961ff876524371a9c3e651f98bb616fc2fc4dff8bba0ffc3b387cc943f013421c49018dfa1e5247ac6e1028e0c8a0ffc6d10c461c7438441fd83fa083c0ff48c38c12494c349489d87320e2463848938c9a015c2244801851e1ffe8e787fd80fe1fde41e87f1923620023f6c6ad0d850026004913c8e8f01240b1458b8cde44c212cc11701b1002612c8ec51fde0aa42c586250e8e18f489f91cf107e1fc44808009245e44c23a3c2591d8a3fbc154889d2282184c30791270e8e0d341a483391efa446c87b813b064a0eec830922b1e2e1fae024874b83da058a3a3c2591d8a449c23e858b001244c420b862510821fdc44784288c0b1d743e6458d8e961ecc3a3458b80663fba004c605113a4504308860d0012104c20c9127226e18f489f84ad0b06162c89d876d143e05e63ef87908013181412c8ec50c4a18443068009224e18f47f7913f055212ac8e7883b0fd6224c2c681792269163612c8ec508fe189441e883f0fda1fc447a89010cc618043474179a47a12fc23b912c81fb491c41f40098c0a18443068009095901f6465892910310026004889d2282489430282591d8a11f48fc88870fd6224c21186110c1a182c255923d092633942a9855d09f21634284814b19ce01f40288055118501f62118259113a45043028ec508fa47e444387eb112648f424984b111121fb440086110c1647fc896807d08ce05dc0348081053a40ea03ec2591d8a18443058e011c0a380c896856308ce132c465806700d21ffc115903b103208b414e81930101002644e9141244a181412c8ec508fa47e444487ed1002221c3f588bd1126108c308860d1bfe380c91885770b06486c89b86cb0a0e14040048179026612ac91e91350926166467285b90b6e16c45d88cef19d608d43e985ed243a238407e87fd00fa20740c952318c0a184430684aca44b14e4299852d1efa44ec89b813d248147e631286110c1a10ac299852d247612b2302c2591d8a22748a086250c0a449c23e922504b23b140578f17005e189444787f710823fbc427c2a9239d181612c8ec5015e3c5c01780b920c2094404e8021003222748a086250c22182c31e8fef227e0aa433891cf107620fc3f587f111d620244808605226a213c89d91f9226e106436586090c8e44b42419234a3f31844307853f247d213e3b686928c0b00bc08080c484b322748a08259249a1b3487b91f9224e18f47f7913f0c0a44c40578f17007248e441d87eb109e48ca302c25923f2449c31e913f113a450492686cb226e1814301809d00421894308860f246210bc2908577248a128290bd217111547e6211889d23f21902920c6110c1e14942969240a49b49348fc913ea4870a8c8e751f98c4a22748a082590c7a449c8fc9225111e1fdc4208fef249e490a926d24d1fdd489620984250a4a4892926c68904b22274312824d0c82493420b866f2462121489686470d1e4956304925391fa)) (q (ReplayFast.packedGroup 6 0x4d4604480d302414d3e20592f7032d4d368f58374a697023c090534981c212ea9a3c7670b2d4d1636082d902414d0e34e8622a683034c066802aa67f165c2ca85090b9d4cf638c817b0acd4ce618280dd26714cee02480d8a67310349858108a66f4aac362533581ce4cce16382faa6634914419532f8eea20be4178924a65b1354360532b834e1d5c1dc532985a20b7a993c0e725114c9602e8282a5d34ba42f753238c7a10d2990c177032d4c7e122920ca63b06c42ca531b8cae119a98cc1a30b4a1d442c040fd81fa1a4a98bc1bb0ece165298ac153039d4c4e3e18572a6230ee415f82faa61f4c14986c88111ca17c2985c81511014c2607382faa60f170497a53058fb61032981d24d03a14c0607392eea5ff1f6c20692fda46617ba97dc7e9110d13c627892f9848e483297bc82111014bd612285f8a5e722a440752f181ce0b1c977c6ad05f54bb635b82fa85df1a941774bf9a5722fe2975d2db25d31dd4973c8ed11bd4b968f8810aa5c7220447292bca5c309142fd52df911e20d295dc855106d4ad60bb8192a5431ebc46e52938ff22372948c05900b608aa942c7f5106949ce35584d0a4d700640485269889a15ca930c0df0215497635586c4a49f16ac96d524389e61b0291fc0751d6148d635682f890eb21d4474521d828e1b84192521b91da1de28ffc81d032d47a60249268899f100c26751e781c647a28dec40124b93fce2e9921c95fb1004949492988064a12493c2532541248611a924e900300cc40045ed8fae17b248fc3f72469059e1c681669237095c7f949198bb64aea489c5dd256924363ac921a92170ff4948438995fa0e22484c3f724d5241e20992729203104c93041278ce6049a478c41523fd23be20f923e91cf1f7448048db8c5a490a207c3f7081d0bb61fe82ec858b094416242c384a20b0a458c23d23cd17be2e985ee888b10542224449882a11221afc3fb06bd09a6127826884cf093c13342ef87fa0bba175c3fd05d5127e20b849e86b70fec1ad435987f60d621dac3f907690bc61fe82f0910b0fdc8de440b87ee102a204c3f70811101e1fb84068853104c214442588261092216c4130859141620c8504888f1054223444b882a112a280c4190a01140e20c85028afb17542be45818baa160225cc5d9097120c64428830910722144414875910a21d2436c88510d921664428858841b239c106482d91ce20b243bc8e71161205647388149043239c410400d90ee0032421c8771085203643b880c900b21dc40247f591b61fd245dc8db1175202e46d880a918b236c46248af921222ba431c91310c5233648988cc9137244c44d48ed9242247a46ac92111a9232649088c890e324844384861924221823d7c9290f5d1fe649487f891a724a446948cb9252232a454c929115121be494886e90cb24a443248eb920e242a0d4c90d0351236648688d89173243445c48a1921a228242ec90d10b920264868808916f246c45b485b9236216a41cc91910711fa648c87e8917b246445e47af924e1eba304c8ed0c1120e64758608906f23c4304483591de1822106c837041920c641c820c904720d410647f9906208320d4c823035100363fc800c8feb1fd400647ef8fde00323f4c7e90019209e11a85d30bde237c49088270342073c48f87530ee62374494886f06760eda96ec04d0a9a10f21d9c3f907650ede1fc83b687730fe41dc457f8baa15fa2b0c5d70ac115962eb85648ac7175c2b145678bae159a25ec5d9097912de2ec84b68977176425d449d882e1272250c4170941126e20b849a8a0f106428352db8ba617b22f4c5d30bd117ae2e985eaa58f106c96352bd84824af27ffc3ff1ffd4abe20d92ae8bf7176c2fd529b84a64a6a8e0c41b23813d061ff8f40a54b108495252318fb648c293ac67324e9496620f9258a4b7107c92d52638dc2498a91dc41f2475488e2099222a3f309148fc522184ae4882915c3f92455490620f9240912710544494a1f8836287a90ac41b242948e62ee923882db100c0b6520b87fe482a17cc40305f1134e2f084d28877106c21d4439883610e22c7c5dd0b1d10de20d8436887b106c21e4435883610d2257c41f095d12a620f84a8894f107c25351e384ae478a266c5e1099913462f084d086e310041b8437588020dd21bbc40106ed146e210851a87ab0ffc1ea43cf87fe0f3a1e6c3ff07990a1612982848503094c140428784a60a1a18fc257063d0c8e12b83228a471084291451d8842147213fc25304fd119e20e84668aeb177c2ba45738bbe15ca2b8c5df0ae10dbe200836e86e710041b9432784ae0c9a190c25706410c9612b832485a309541684469883a11a2232c41d08c9118620e846088c7107423144ab883e12aa256c41f0959148621085208adb177c2b6456f8bbe15ba2fcc5db0bf1165e2ee85968b2717742c945918bba16422cac5dd0b29475e20f91d68bef176c2fb45f58bb617d2960c41d25814a662109298a43f177c90f48f584ae23d2914c401245147d602691f4a5b31ab436252d780c20a0a96ac04301214b4e0c992d191c22076489881c906720cc10652cf8b32154a966c6170e0921a64898868a597018411552c98d5a1afa963c63d08794b1634b869b0c454b0e02e8069091d4b06034865708d14afe07780eb005510ae209842aa57b174c3ed85eca577) (q (ReplayFast.packedGroup 6 0x525c15994f8a3bf36dc3dc84010f8e53c48ef94f98e92477470051df9b3a396c154862d23be361401894d71c5a191c23594af0e5e53de33294d391f6210c8e751df8f7210043e391f50e860e9c3dc87c70e86100470094d323bd53d61bf8c84a9e7004c21e54f187fe10042018a1f0872003c00982870c2e0c9c6ce94ef9b0a0cdc6f754ed8c2a12aaa75c7cb0f721b12a74c5050cca47f445f54e787fe1004a5a47f78fee473aa72c5d901c20832a71c3a31c0d538641e94dfa3fa198aa6ec83b000a23c2a6cc09f026a53648e754db918a2102a6cc7f51081535e200840329ab195c0348286a9a7380473387331cb5534633c923aa99f121495754cd8126532e00c80d8a9930284420880b0191531e25f8694888b191c22254c58b0648eaa61c05f08cd53060538673094152fe05080c8a97b18fc2a591c0a9770ffc20081470dc20c9aa5cc047087152de40480c4a96b1b5c19054b3813e0322a58c02102d12026404883ea95f10041d354ad83de46faa55c63d293d52a641e91fd107e491c316868f0c021982224c4770c8e015422454a78c7e4abaa52c7b90f8e1d22943c46f0c8e4a1aa51c6cf026a1412a50c13d02d15266a4c83a4a93f011c21e549d8daa4a92a4dc401074552663dc87c70e85525e2008403292b017413f53ab89d24eaaa49c4ed24e552461f38908a91f0fe43a987aea91b0f841f38c8ca9170f740bd871906220dec1ae89092913219443c5487808210949aad355239d521630b84652901520e12a825305f1520628b8574a8ff1f8c35f53898dbe4e22a3ec7530ee94f6601592bf27b151ee31f9214a8f30bec17e82cb04de188aa3bc24709ea4eaa9c6c0e1271951d63d987c30d7d51ce38981770acd51c62ce87510fa608d49ba83eb27ed51be0dd87670b254fe63e993f8a8db08ec03b84dd273151ae07180e5005551a62df94678fca4bd2985d30b081d51963a983b6a51f0fbc94754638e520ddaa30c7db28bd070611888dd11c61fe440981c1020d4ece11f84db2765517e11f84dd0be151762d581d08acb05dc3898564854b0a947ec545b8c7210aaa2cd2e70ef14cbe1f1932e9fe316746924e999d3251647f882a12121516615782a91f913a667548ec705463a62436c5f128aa21b44745457a3da15ca981c2350346167c98192daa8970e34a255455871a05d41afc71506bd514e0c28574a8a31d44974544f8476065aa26c7130e6d512e0ba943ea89305140a0822aa88f14442e5544582ee50faa21c489008e025aa20cb530b562bd29e1c489278550fe3eb935f84764d7aa1dc239287550f612285bf0bed50ee1f387d50722102aa1cc3ff035e08aa228c0f10d561142a1bc1af07a550d63d886c4a73f01dc9cf54339556136c66354318d6e03cc268542f890a0ae29f5c17b27d550b60f19208a60b0904982542b835e3d02a14c6d70e1149b60d185a324d94e8e0d793a2a84f05ec38c820d10d60d72a12c0ef04ee0bf29a9c23f26a6042a9cec23102a201dc9ce8198a84714242b852938ba605dc94985f0a84306841fc82312842072c07c80ff104620740c754219052209440e87f901f6063aa0fc2d707a5507631d8704a837014c134541984420ddaa0bc077032d505610283b8a827073ca08c205031d503e0a8822f039d50363a88774a8172084435487390e6073aa04c3391d6d501e69485ab178950160228092a80722bc47154018356057c0fb53ff862248aa9fec13b063d4fee0c28572a7f34b6c9fbd2e70ee54fd606f80dd18bd4ba63e992e8a7e70bf4136827707514fc695f82fca7df108420f8590a7db082c08553eb8e320d729e9c4dd27a54fa604993e78036058a9f2c6f102b63eba9b1d36311594f8e0da822aa7c320bc0e84873905a21ca997c1a10ea64cbc0e853df83324d6408353dd903a208a9edc82f0ee5209e2d58826a7b30b2417d4609a3fa18229ebc509243d4bb607992eca7ab203444853d386fe4d829e7c1fd23aa07ec9e7811ea7a309142fb53cf808a02149d053cd80964b1a9c5c3ff27154f2e022929100554f2602293c7a52202429e2c21b02494f0e0238436a5a31a7c35e4aff846a054c9688afea5ff090497f53c1827605a29dfc1bb07a14ef634f86c0a777183430e8708a74f0b349d3445188a2134246ac8d511bd4ee620693b783a24ed64168880a767037c08453b18d5a4ebe3ef86c4a75b1f9c36253ab8fce48329d4c8cb11ba17c29d3c31700554c1e3f09306a74b06ac0d6870ca7470b1c947536f83424dba9d0c1ab035a00aa9b7c3e326dd4e7e0ba8196a73b4d64085539b8356057c0fc53998be24b469688198a72f2034482539581e605b29c9c7df0d3e1afa9c8c6ab0d7d4e3e39187cca71b1a9425c538b8ec20f449c4c6db0f994e1e35282eca70b47f441e5383a3ae134a9b8c1af26e14e0602f8092a6ff1d941e9537d858e4ccc10d928ea6f70fa43ea840ca6f31f7c34f92c8a6ef03741828108a6eb16ac3e985eea6e70b1c3d887b507a6086c9995371858e4ccc3de83d2a6df1d4c1dc536d84821f6c2f8536b8faa10349b4c77526cf23b443d536584d60dd4110816ca6c723342b3531180ee042a103c0db040e4c429b0c23f00ee4d7e2f892d1032d4d768fe88fea6b7012c21b5359903a20429abc1a103a2491446f85eaa6ab210c448410d80ee04349a9d1f10be1) (ReplayFast.packedGroup 6 0x4c46ca8da71b36365c315803b085a15e40508887112222f44068dad1b1a1b5c09d8325077636440e480c88263397c16a85250aa2152471280390c5a10b401c862d110e224490388bd101a210c8e78289054e0a4415488330142032406280f71a8e384c7068579026120ce7058331106504c63728dad026220ce6da8dfd1bd20d848ed41319b5a028424e80c90942031430180f70462037c2838131026620cc6a3c1c91ac246cc6dd48338ba2351c1a98861106555be0df8162aadb17742f0925aaa6f52f42ed8217043e17748fa9536aad71e342e2444780ae1934223490782ee08ec3e992d325b5228633788c10fe6228444684a10006241aab4c7bf0f6e176c2ee85c50b8e07cc3c9449b8cde15e424d55678a8a54e2ab2c5df0bc2017c2428462aac71e242ed85dd0a9e1712ab0c63d25b9557e24494b8aabb151ca9a555b8c3a148aaacc5dd0bc202e434284aeaaaf1e342e455558dae0c92aa9c5dd0bc212a425380110c1a10f2aa8c8ed0ee1553e9b38770aa9b177c2ee9532aa9701049aa842caa930ddc1d3538781c24e1aaa3c5df0bba34742ce8d20aa8b0fcc3cb5543840217c2aa0c2410fb61d442ce83e7292254fe9b38772aa7b11ac2ef85e11cbe357c23e84771c4a38c42318461001e182c21c553b8f12153c38355358bbe1774a9a55398daa4a62a9bc1f50b8d54d609e851caa671084931478f8f1e07c42e455318bba1784a97c679094d54b602f846297a71c4c0bb87d9073a103c43e881d119a24440cb856708ee1cea5e6cbd30b3a2f32a95c76703760f4aa94c3e907c62c8a6edc66f0c62376aa93c253056d4c6e034931aaa4b139c268552396361cdaa90c7e30e9118163ef86049d2f0abc3314e1f8142387a742c871076d3a06742833906763a02742ce85069a3a5aa8fc7e30e861f0c35e551b89f21664a8d551d8eb6163aa8dc58f2a3315e468a55178cf212aaa8ac6150505544e34284acaa230284062550f8b8a06c42e7550d8b8a173ca85c1b10b2d52fe0df94beaa13191c23b8055088d5416050866f093d53e61b08284a8371924a0d54ef8c8e11dc33254e388fe198aa6cc36106455336050866f2509514e3959452a977183430584bf08ca006425554b788c211a402f8492a9330b340db83cc9093099c185885d10914ee6200828907454dee14591ce9ca30ffc0f88e50a54b160c95252bb9af21cda943cd9d0d1a53ba738d37b0ff221e2737c233277136b609a8dac9ca31e341fa4dad8d9e141a6d5c7891b4718ec3854d8f85d2374a6c5c3311bdd35fe3ec8737081e35e644189169aef1f642074d698af2141a346cd771afe35a46c983ff0802100c18f93fd064200846bc861d0dae0b446d68d8b1b1e39441fa81f305b21a346d1876d1b5539466d68d931af21dac346c2d91b5619c472889030d19394644792229b1f36b46bc834b1b1d39068f982669aff35dc6bf86351b2535fe6bb83ff080252d46d64d77861e35dc31c86372a0935de6bf8d771b0a0d34a738e6e9c67010ca664e298026008406c4ddba42e10b26e2cd7f1b0a539c1a68e669aff0ffc20093fc9aef0ffc20093fd1b0a35fc02083270c9252ec1ff840108060d3418f832102520084364861d0dae0b446bb8dc51ca214bc71488db1bb538a62098327049e20ec45e88390a0e19c433985771ce253447204d7f861e0ffc20093fd2a0a0d346bf4e1f8af21282703c0c90b4a483a6fdc07f1bf34a543314df7a96e473a6a5cd4b006a00bc6b74d4b9aaa00ec6a54895912a127a6fac3ff080636a26f5c6d50c4536de04f80a11b7a53e470c47f1806a10ac3f8807e9b530b9416d867b05a1355e33992bb24e935366ab88f8864f0c9c6a68da90c5a18ac6c94da99c4e18e46d44d4d864e35346db48cf8966338a457c8af119d379e0f881649bbf05dca268d7da426064a6bdc6792481359e31d87890e0535366a694fc9ac701540404d57911e10a26a7c61d0e093536a6b83ff2a12353470a8d931bc6542c20a824d06620cdc1958e291c12353c6bf8df90c761e2c6f38df507ea35542a481ed05aa00cc02a8e1f1ade53646de4d4d9a9a36726a9c7e9100e030a6a6d4d70802100c0208ddf1aa60cc419b832b1a9e399c31d8deb1c1e0b5416c91cf108220f4405888f23fa359c6a6805d1bce0a1c7038dfb0c2e4a1c39792709a9b535c6b18d571a9a11bc6fa85250855359e1ff83f5037e37dc6b38d7b1afa03fc04f80c29bef535c6fa852524fe10aa6fac40108061c2c30b82871be7003c00d81689bd71e2c7074de78566525a6a7c289292e0a2420094e305460aa46a74d53aa12535c6fb8e331bea379c14482a9292e354a6f3c041239e11bc31d8841107a223c8fe842b250e149439787090e0e1b543c48deb0a4e37ca6efc0412a12535c37283390686377c6f38df508de526414491cf108220f444791fd08561bb4943549988025262a85cd930672378aa70c64729c154261ff84010806541e190831f0c2e006c1434e3387fe1004719550587fe100471494b51bc538ce6f394b51c65540e05682d0aa0307cc16e54ff813e0312a7ec7cb0f721afaa6fd4df111153ee323847729c153e61ff840323bf1a1405c82d0864f36dc8ef863f08061004305828707fe183c00d83271b3a399c19c8dee8c13182433254f18ce220e28efd1df1b6e1ee420087c71ab6)))) (q (q (ReplayFast.packedGroup 6 0x347646d852f1c49236e29288db0c1e18fc94c8d1d1b5e14c46cd4d1d9a6e236c292860f253218fc68e863d2ad235440239553086e12243168e3b1aea391c73284b31c2e48ba46dc7c911b6149495784890f6e011c96386bc91b7149469b85df0bba236c8e08d5129e614726a8cd511ab214c43988d649aa3052c73a8da108ee200431682a902ae37e46b14d1d9a3a39b42988e4e9a3b14dc2958e5299e3225c42048db8a4a236ca9c8e590a6e39aa46dce590a56393212cc043015a09623f8c52f085919960f785c682630acc94d40519b12047c72f87bf043e177472180511b3635b4a6891f52ac6365c6ca8da70c56149c2128887117a21546c68d6105b2507a028cd8900a2558c72c40519cbe18b46c4811f0bba38fc6ba94d10262014470d80410a4e10ac44888430bba534446d8dcc82630b6472187bf043e38341988ded283e3582028c11f1c7e35d402884d50af2397c6c481310fe201b43328cf105120a8c6a84cf18af201b43db85db0bbe1f142ee8d1d1a46308c1598749169a34941cb94448ccb4a0c3168665290e38923f8ce5f0bbe17742f0848f25820ae4611866585460a446d841318bba33a2028c579023e38fc6ba8e5f0c5a36242ed85df0bba1784941866519fe33c409884631b7601447128e471abe136c15487f0826315e472381311c6136ee2ef85e12a59199672f85df0bc2122c249841d087e52dc02f86170c36190c94180490c5a1efc10f8e251a6e01046dd8291110e222445e91fd10aa19946f8872f02763584938802b015a0f4a941c5271c4920164028898a4f3149ca8c4e438a9254d271fd1f51b1135466a88117236538ae31e92149c4318b41518662895f17742f080af095d37762378e249bb3047c6ba4dc984a2189ca784dc7872236ce0c98daba5ee102a69cc5412a71200632486471a6d1e3e17488488de700840b145c980a6200208fc11f2a62390a08fce5f0bb6177408f8d891c5618b401c878f0de638d4420880b1a72172471f94bf0b8d172672f824d0c5a00e471a85c91c7534e6420888f1b6615342a78d388de7047c6c48e2b0f1e38846ec45c98cde02846d985c90a4a15342a786f28f1f49e4941878f1b920d246ee83311b56371a3c7c5db0bba1e3a941c0391cbe18b471a8841111e55846d995631a7149e672f854f2ac200e43168db31a7222444218e351bad498e09d81629c6b00e446d4e2b823e3624715803b1c6a390e3e487b70d7d38ae7108e2b1cc938f625984469c6b55847124e2b823e3624ab08d951b2e047c72f8e2b0c52028471a4e2b9b12047c72f87c90f6e1afcab095631c8638ac050862b1c6b1a7c2ed85dd0b8a172c29281bf085a4f54064465f8cbe2222710c7b70f921a2435f46f3882e20ec420888f085a388471586f30d9620e270bc8fd240e54122e4c5db0bba210441f880b248e032434981bf0ed61722709c47d1201381e3248053053a099a427c62d109d37f631691ce9bcb07c42ed85dd0a9e555a6ddc42908f2391a6d9c5432a6936ae36b854f1b5534ee12087db25c6103a69cce251cd63934296842c97a34f5421447318bb617742a5956b2a6d047e08f8d888d9b2f142cf8d28826317742f08473096633c208fc1311cb21b3471d811f2aba1edc3e287430bba39342bc8d24823f396409886cd1c76557472f85df0bba2f4473587311c9a15e469c8d3b023e34746d985f0823f17742f08d0b0966135c718811f19d136ce2ee8d3b06f2238440e92b5169934ee11d8b4c823f02f411482170bba55942418d5f1c8e047c0808ac49a73176c2ee8d2297a339ac3998e0489ff13fc22187e891474f740c8400b8af2105c70f88a310a21fcc41a800b0a0d1bce2ef85e10c92191c6d992c11c2d1b3671287c502621edc3a18e591cbe176c2f0862b00761bcc216888711222224002880d23fa39ac36687331c0a2f443248d391abe0a740298d3b2a7a1fc407b810109ee391a69dce5f0c5611ac3314d39808a368419c8df12a9a04ec2a9816897a338ec050803b1cbe177c2f08db925822f4424782b3236603dc0624bd19a6e36e471d8bd11abe54242598e471a720abc6eb4d3980aa11bc31585db0bc213dc07b87f09a6f177c2f08db9258238c25e8c045056623ae02e80968de714cc73546cd9cd600ec31587bf0f6e176c2ee8533085a22344758dbb0aa634dc69c859d0b3e1bcc69d8bd10d921b34365879507e2351c6f64dbb8bbe177421092631b420ce46f84db5809a4b1a098c1311b1247d472c8db50f7e36ec6f28de89b23176c2ee85a31b2137a6a9c8e4c9bcb149ca8d4dbbaa7202f43df85db042e087c2ee8e210af2546c69185a70b52349c5e083f303f536d6a9c80bd1c6a38f470d85271b7638fc2ed8217043e177468a8d170b3a167c68d8db5177936eea9c8e351c7a386c29387bf0f6e176c2ee86891a2a345c2ce859f1a3655145de4db58f1607ea6c8c5a91a4504c60988d8890ab15e46d6465fa3fa197a419c03b1bb504c672c8e5f0a4a15442a481311b8638ec3398d911c4215e470f88a7114621543f98dad1bca20cc6b04d918ce618ac01d842d110e224490388431c3e366c46d8dce9ac31b5c6a3c13b064920ce1d792828263154429281311cca389472c841324f2222c9238891101a221c903803b1cbe189c71d80a10cde12840508e06826315242a885251cbe) (q (ReplayFast.packedGroup 6 0x55fe0a38554aafb16ac941924d03a555ee37581511f0955e63e98826aaef119407782f6a69f2cf4653839d19d90ab60d9870c85270ab41498fbca01b1f647f14ea3a01a3b1c14b8ea2a01b0abc14a903c9fc708e49a74f39a01a3ce419d8fe2aaeb011c049557383760f5274fc06905053a4e74982971d3d381e3248e072407480c3314ea19d023a82a2ac7d904725152ab8c40b1af21ceaa4ec7bd0f6a5272ab6c6ed02ae3eb2a91c6eb2a4617c2ab5c6eb2899474ea0185f09dcb3bbc8e98ed68fdf3b94779846f1db906a637587d101be176411b8737122a243c4108877041a523c3d78193032e12e409580a50ea205440aa806f03521fbaab4c3bd0649559e11d9566a7a705d49e955678e2a05d43eb85f111c2559640e886912223b8c0c9833b0e6d558e3da87c30e9155763e886eb0e6d555e0818f00aaa7004400c8096aa7b407414b8fbaaa6f0904a9b5539847254de26b94a8aa6b017402d8376aa631f5ca92c23b0be13ed619d8fb4908f05446ef4267908e099aa8dc84b112e224aa8cc4c5291301a42325455a8aa52242055509847252a2a82c13f045553ce0f8809aa5a74b4c2f854f18882159aa72c193040a072aa71c2412951537e9008126a9b3088408e54bfa57a48cc44254a98fb64c344425295a52a01faa4ec5bd0f21524ea248522a90b1ed43e18742a9031d0c1d640cb89821a52063c0cb0006031aa3ccb1b0be1517604e80c4a8a3083c10d811ca86b04fc1915427848607d2a0fc4c12481506e02f84648003192423c866311e623e48f9888f000210a292fd4df085147a612991e8899f497c26751e78436479a6abc4171aad4f66a4193d8a7f71ac4a3c539984764e629f9c7bd28694a4e11d9292a7cb03bc9f9410d846e04328dec61f23793e563918f949b4f08f46d347f1807e1fc29f1c62729c54f5615194a8a79f1674a2853a9846a51729cfc237273d4ce611e9338a74716b49f2536189ba4d82413c3e1104d249ea4b89269b2f050c6cb4d49846a35229bbc039239d18161ff8604a6eb00ec216520f8c62483a9b8c627245d4d561fe94e4a6070fb49b852e3847a4dda2f6c5d30bd945ce31c917285630604158484f8066213a963c29d28354ad63559524a55f1c8ca40529987de4e8a941c23526e9494e3f08918824f094409348858fb622128edc54929394636074949288a3139c2285173808210a28b4c20f0436048a4e9d16922e6274c1ed8994a2e70f741f4897ca2d327244fa83e312fd459600a80172555384e3158e12a2273a6414f82ad1d3d442660e84db1849440e04f867105853ec62c184ac9f2b188430f91ed005611542b94f738b364af27b7c243279d3db602285510c7e121421d4eeb8e564fea76ac5b91da93b8e38a835c9dbf16d49e84edb8bde500c25d4ed58a123b4e0d885929d2f46448c78579230d39b63e187bd0dc64aaa732c06708c5394e10c821103ed393e00d817f2909391e32784649c871f2c3e185df030615cc71fc063045538ee71d8ac709b2343271dc4dd09ae2afa158c27106e90a9615582b10549386e07086a5097937e66fc8e179c2e04040828f0e9c2f39f40818eb09bf343446f6cee701fe3c8a6d8cdb11ee20cc479f4db1868e0ccc7f34da7860a101c929890a81cb090c072822a9b3737b46cd8db108ee369a6cdcded1b363b542398eda9bdb37e46d88ded1b4d37e66cd8ed29bdb36c423f91649b4f369c8b94db188f636c26f4c64904cd375e6eb8337069a44226ebcf9f06723dba6e1cdc306720cdc7ca4dc39eda0d348814db99b72444c1a68f729b730ce419b8fb09b6311f4238918c9b4f11fc23a91689b37366c775846f1dbd366e23c846d1dc5365e10f821d1b2b4e241924d698bc203a41154d498b3e4b6a46cc233047a08e451f48c191b2230269bc24104722d9a5d3c5a91f4d247e48f815b02a22cc248fcaf102ae2e9a46dc31106a5231634280b90b7612b242ac6a9050d20e67ce9013069a46b2400c6af0c451cc63ed891e8cd71ed43de87908c0f1f743a144ff8bba4f8a25ac24709ea048a257c235039d126e3eb944c831b1f5c11d93a90ac9014669b8415042e087c2ee85e100a2559c0c68d751c9a047c01b814b0e6207dc72c81c5093612bc71d95590952370c04e825101922f045dd84ff100d12be2bc8bc08937177c5df418d80a2012c31f843d031a18b46d0418d80a218fc69b94bd1cb255b471d95671c9a15e424d8e472abe357ca3d846b031a23e44008e971bad126e2ee85e10969063602895671c9a15446c4812f0a4a52f472c956d1c7615e431f8db91a6e17742f088c510a212bc42a85030c06181c0c68e650936391c25ac4b31a15126eab68e3b082a557c6af805500621fd405382d71b8506366f8956d1c7615e46a485d10bba126c25084b3096a0294723955f1abe2d340c5818d284e38141b08c80895f04bc6b440519a6e10544008ddd1c4a18ac46d811f1b1201447218d951aea36847328e4d1be2093402086cf095e20e44438428895f19ac33784af1c75365646d8d891a6e37747128db923b60d843158da11c0a01041538d8da6aa10a26b2c6d50a45236e71288db1a6e3774315803f085622248fe88010cc636841518dd69ac31b5ca6c4d598dae1c126a8c62d0cc52f365e68bce9a3b1f5c98148db91b6347471285391cd5347668e85251bd1) (ReplayFast.packedGroup 6 0x12d612386a90d561f0c25a916902420884071941b0aea108435587cb0f921f0c95591ed1c9e58cab45c23b072e5652b44c151105d5a1e12a825713ce55cc4e456858dca1ce2b26c2112c9959661ce9658ad072474a3e560d8a2a39b2417c7510b4a068c41755958dd61f5cb064ff38b3e068c7f953a982ea1c5411d86eb2ace0414aca4ea18b563a849d4562d82ee1c4c1cb962cad030e9c15d567f8b4a32eab3ec7d1045e054c3748d7cacf716c4287946eacf31b54b10562f8a2a514ab14c5b92c5d063611d95d911c224443de87c3031a58a4a26556582ea1c54ab2567784761f4ca01526d87ca49b22b1c4d9046e01dc2b15675a96e122ab39c7c3056248a40c28e472c3615d2b38c78b0e1559be43b88808ac711040bb9349115a207444d88cd032212042978562a807135c22085f128064d22b36c0e109ae05eab35c13b295959a611983e50815599e12982b4accb14543715663847e136c2f8566189aa538aaf5c5a72bd5597e27786c0acbb05441f29583845e560c205565b8b2e1a541ea565982a608e41f485ad1212560e43e8881103a20b4ac1482f839e20bc9454d7d82ea1c546be56578a1659561088570aca70fa43a981a126de1dc40e5863329fd59461b9837103020a0ab1bc7d302a258dab27c221024959361108122ac7b58f41bb52bb873a50ec37592baac5313e4b14564b87be5082b24c50b0ae1591e07f84aeac871f44b215645850e0aeab21c2352c6959062b68545091d58fe04d8f82ac7b08641ea563b8f7a1ed42e195ff8df21e42a06c1a32bfe5032b1bc5ab2c6d58e6129825706e12c6e58d8738ac6b0facb1a5637845e4b6c47088df103a4914ac1d583032558d62d586eb2c1b583496d5633a8d608aa3fec0330ffa213a400c6b31001577e11b95deac570614b159452ac633e247c884711d1558be2878ed29b6708e46d9562d82ae1bb46be562b8dc20dda6d9c15107ca36cab14c6e50dc5589e01a8804ac4b4b0424856238a1658862b8856d03061192b0fc421083a15b2b0ec18506ee487cb0dc25708421b8431156198086025ab0bc34b2041578e19d8fe6aa7b11a40338376a9bf44f41518feea0a3537c443419982ae066203fd0512a7900c611d95d911c2233440e871302ee159ca1f8193088600c403f41998dda0662828c2a30516414239ed5e323711ce639e879f0e7158563c687068e771c4c39d56138c46444e285921e8557444c1558e98abfb57f4624561181ea08aab07c23514b9583647088df122223b439b87a7251556fe2b995bf0ad933e668286ed19f1582e3768d2cac134134174906cac0f33bc26b8d10a817502c1ae5605a35245bc237918aac07165c10c857496e3055c5b8536381c205ee0bd9362ac031d440d187732bff20bc0e755fd988e1ba462155fb82ee3f8a455c8ed115557e659e84d7168d0ed63a983b4abef18ec3a155f589ae3072af9c91111da5732a84c39d2a1157c623b84baab9b1bacae655ef99da559c63c536388821c649b155ed915e12eaaf5c3e7297d57a60ba95e69d4b0a8c1458ea4abcf1f4c9af521b8fa250ec1f386eb24355466a8c941b05715796150901cabc70a8c8104fbd855e0a541508fbca913366ca4482b8abc318ec360549d8e025272ac4c7b50f865622aefc0772b8935f66be8736abbb315c26d8c50abb713dc360557d82a255f25c2c15102ae2e12aecc7d70be1574e43295d2abaf008400d80f4abab07c474055d390de0d6417483b495ff16a411b83970fae248407f8afe924305441cb87d712424b4aae8c18506ed12be0a883eb250616ac47088df103a49140c88205095d55f61f5957cab9f178c88454598fae1baca2c49159b72370c23b8914a8b316ac94183eb28b1211e3758846a56301b415c524d847617c446f924502a24b4c9cc820501fe072a7f4d2b10bdd3f9613582b69e7308ec11b8a7a9d43493496d4db99b723ce47f490249d03375c80a8f3b06763f92402c0550892201403f49159d023a82410c6eb0fa2206c41088ed122a57363b887a70e6d3fa619d834d1fd1572e3e985a725b557264098106ab8f083c2c95363a6c612eaa82c1b32a0a0f42ae2c1771e8601f603e8196ab8716ac1f494beab830e9c15b55bf82fe1482adecf891f2211bc7d455bb8b321652adcc4bb2b6f10fc7754f4382ee3d0a490c205124156d610c8376ab6705d477152fd8fb64bf4442486d8fae21b2ad8c4411b853d0e22087130acd21b611d886c9e7336e47a14dc39b863ce2ad7c5b30b2956b615c826b2b570e9c15e55a9841612ea772d27f1dc9569e9b3940c9d2f110474b529580aa4a5491355a5a412061aad1c7d51fc536ae11c815107ca36ac0ca55a1828608aa90dd21b10f5567e3ed8fe2ab3b0c447b4559b86ae0e9aaccc1bb03661482acbc033109e11dc02a87fcab2b1f5c909c19724261cdaac9c18506e9564690091029c83390441d558f8036024a8f8c4dd0fae47c26c6c0411b1947c611f85f123e2041aac6c32307a1443e7d48337221d55a60a19568ab1708cc1f48908ab131bfc3a15585a8921482a7fc0392b0a53faac3c039018e561640491cea7c3068c9f0940c9d7705440c74e819d023a4419b8eba840300f48e741998e7a24544108195833208040ca5413846216ac941957d11c2237c07f881d248a504aac1c205039d56060ce819f0fe9))) (q (ReplayFast.packedGroup 6 0x47ac1bb4735ad8a2bc459d8d3d0dd616ac39a87a727f15b861b982b306ed5b7e05a969cac4f010401e8f88aa930accaa4562584ae050c3865505a43e0e9a4c1c2dd1306095438653518fb2102a4c1c7cb0f7a1f2416e95052d3905164c181450d3a1ae409093511952033415c962504a61f0cb0f85712556145c7ca562585721aacb1254079756324c1f18cdea5f3167c65d4ee79dce2f1c1ee8b969dcf570c1ed8ca093ef501c6964983828a260c4c4c6b902410d660ba83589307051406680d501ee0a243de87b52dbe32a49e292f90d561aa434f869d2c8a485415e82b929120de41298a3526264744b4f8cfb17721f5c4c192ab031a5a3cb038ce70e264aea0c6c7d71dce46a48b7918b031a589a4c1c42113ae260c4fb859713112ee66828bb92b8632c2b6fc6b902895b763848790adb700a419256d98c9e11a2b6bd6cd2dab0d8415c56cfad9e165ab69d3a729b25a72b42d6851b715b4636b8322aae31f64ab856cf8b2a14442e756cd8f7a0b4c1e8969c8fff00cc3ff4fab9f123eac79f86331b195b2e0328854ad8f0e5cb214ee1ad8e5b2c23f84731dc15b2e777847523255b1e773918b08ee46a2b62c241046a08ec578510fa21e4072b61d17f067243fab5ec3a72a4d5a868ae914308fa3b32b4fc84716815a7633f82d0ad1302ec015564f9dce45bc23e91a8abdf004499455b18486035408e54d980420c9267dccfb195d515e3278460a2430844a6c4e97a2423ddc19d90f49a7b2bc41f58b3a96871f64b2e4a3580d2391a4e2c7bd0f6a1be43c9456799be2eac59b968919ad05160a286c0856b1f0cb1085732c36391c034954905690516a3b856701a6490c35386a90d56135408c8111057a0ae4a8c89c5083651ec21b87c301a603341298a2706f2035405e80f705121f2c3e486a1074e47441b3827104564d040cd814503664824168855705ba16641eb8a35297e2d0c67d82392b621f64205887d1102233441681d12d8d28d601896c1140608ec2f588df248a07445d14a0396722c2c5978af116661f5cb5049c5851203dc355924328ee135415e83790d5254643e1856701a6033415c8253144e271408881190f86034c06682b904a6289c15e837928ee035492186a70f961f241d38a0306ce09c4115934103660b4416e83d71dca538c67d42b1856246f2513d61f28ad280e7728cfb1306538a4e2cee5006125be4b789f3072e25920bdca27146a280c0bd89c4973f0f641f283e7173d32a6108964e96872c9c57b81a116852e761ec8ca507d62e725a1cb6715ee1f64500485babde33aa423cb432d3a2d122b3c6ab0d52490c423811d2b52038c110812109ea1354a2886a701ee159c186c2df05ca0fb41684031861a00c4401885e8acf1f0c2b986ab2c8a1a9c354828905be0b9415c82bd05a20de48e883ef0ace216c514c2390466090457b485b85ca0f5cb5c86ab061a217c40180311dca106c514814b143e189442d8ca91a672cdc1178baa94531aac73a8a2910b618949554847824213d426a945124861a9c35486ab01ee0a243e1822d0422090ca8c857305720af42b3c37904b60b941eb82df0d2a0afc3de86a1108e052c04d969f295233ec77285470a9a165c2b38d331a7a3a5c6a04567a9521f64205887d110221e440e88cd10ee215c2b38193041605dc1788c62ad3f026c0a582e507ae0b7c34a830d10be200c0188ee5143e47d42a686250cd6216c6548b3719ba331466880732b8932a6b61969f0fae01cc9cc4031995a2cac6548cb1006232ba423ce7506f20b941eb82df0d2a5ae435091d12d7a211c312863f10b60c34a5496c519f72d046808bb719f61f64b64c1771b655b16a5496c92b6334ccad88d3c90b7217c42d880b107a473c7809511201d211e20d83d70d4210e4311801105a20fbc51494a92d8a2d046808bb719f6340c3ec8846ad8b52a4b648bdd16ce35143ea96c4ad9352a43ec840b10fa220446688770ace5b14b63cbd51e862f22b62c1511b563ea423b8f908acf2d5c2b38b5e945328a4b608cae945328a4b61cb39175a58dc67056c1966e33146688bab088205447c84a2994525a7cb5fc7d703195af67728ca7295233aab48c6d72d215aee5be934917495ae612a82dead6f466c8b791a524f2469a940d2810c9e123a5ebc3e52cd24ed40e94bcb8fb60904a5483e517162ee45eb940317955ad617083d105a1347666f8baf1a3a336ab59d4e3197d4ede26b89fa931352fc4c496070b3a135c6744a338e0219aa512c23307ca59a49da81ca940308cc1f293b72cd1270e4d989c3144a28049b18a32ad630f941ec8b7aad5f0f941f38b8cad470f541fa56458cfa12aaaa1d6a32c8928a666a96431751278e38995429307275c1f289829313278c4c48a292b860e4c4f15543888212ec45688a9119a2374aa194f093ef538c4fb964313015ab63e587c92d5702ac054822aab9f573c53a56a9809a151c21e56a7801e004407a55a980c611922b3c713088256a42b356a586224faab51c65105755a8611a9402ad3f2cecb218af0ad3b590c579569b82b62bda9e2c20f27895a6633e9240abdb1104af694f0ad2f096c17856958aaa157436a8704ad27108420d8552ad23586c2ac4ccbaada332ab47ccbd196a135c653568d8d4e1aa435587c30106506cb1982b72ce60a1ab19c3a70566514c0c2961b06ed) (q (ReplayFast.packedGroup 6 0xd9c51a96ad0d56178c14480d909ee012cb468d9b22ca063452353b7835e0fb41e852cb8fae17c4a1f88e3041657224dac2bd056e017442a476f91da1dba4aac9b512a94aa61588e178f961f24b6592cb050d37b66708bad98b232fa5c5cbad060a2e2a670c031159131661828c5898d731ac1828ce09aa738a43a34d37889a3baa4f1c1470a41135e5558a9d15022a845548aa501c2135c3eb89e299fb33f45558397148933f61c8839314a533ee71d8aae99bb136465a4cd3860a5774a844ccb8086024a633c7d31db5311e37586ed15ad2c4e1f383e514d927ce182823d26a22bb41f48b18936b27cc18289b4951f2a3c5568aa32cfa29724ebc305162655c24d6c9ad060a275a5eac22f02a25392589c71316252f2e657830518992f2659b8b39860a2c5258bcc67060a33723fbcb39060a2c5a040c7f701012ee6120960e976b2d9c18296ae96cf0f945344b5f827a154a504c7bd2d5a06dc1b183d49387005401180d890b70af44de86ab28ae1ae4770869f00620ae41bc8cfb23a25b04883885b066240424dec6ab0062576a4b7c7c305620dccb6d92aa90b7216c67d8237295232c45d087d72499233e12987c30092058c010802900364aac8de885490b72aec52f8ab515722a740bb87d7072e36ca275ce171bd912d68088f9b069a46aa0bdc00f299505163de87b52bfd04a63e587c905be0af415c83a706ce13ac1154031a8ee0514041803110b65702018c129028a023c04186ab1c8e00c4b4695ed2972581459e4031828a023c09480310d561a8426a817b096a2d9c1c98b36896b2d44b7a87d707262cbc25a8b0a82f71ae426a808f01aa1aac35082e507ae05ec5a787d729c62cbc5858b2b096b2ccc07089e282f72d9ca718b38825300c406a8145025212d442d947702f5216e04780830d56391c35386a9030a2ed4b3944b58f860954129825717aa59341bb417b8f860514018812901aa06fc355808f011203dc144817b25125a3407194b9096a270c955870d06365b8c15844b5a2de3c8c80886392b0d05ee0a2808f006204a406a82430d56022403686a109aa2f2c0b7821902fa12d40b4942703ee0f5c1f9961510b605ec806943f199512d601886b9028a023c35586a1119e12d44b7885b2c764aaa25ac031119e035435c84b50c3e551438292a92d2607c417244b5828a00c44678bcb02de035435c84d500da4aacb1d96ed0969260ea468cee919f05140188bcb02de1ae426a808f0d5601b4350861113060f5c1f984b510b70e5c1c88cc719ba311c6588cd32cee338225ac17b201a50fc65e417b82f620740cb944f1a6e33720bdc87d197e08e4acf96e88253035404780892d7a04a40bd84f52d1a12d20bdc0d5011e020c3558e4702f65934989417b811e020c3558e4710b504a6b5e9477137a023c041885501aa1aac723808900da03dc350885b086e4a2406d80e32c8a04a40bd946a825306fc0948a09074e477489696e5119e44c2504d18b22de4134791919b082a00ec12780570142354a4dec08f01aa020c3558e47011201b4350885b25125a34b26916901b652e45af817b938626f40bd49c394364edc50449bd9386512c4de4b5f8d4e1aa4955946b0a26057cb48814890b713548ee83a7001252e4b75885a806351dc0184a038f7a1f0cb014031828a023c04186ab1c8e1a9c35496f100622ee45e4968d2ce657b48c58a0316822d5c2208b5e94075bc40a2808f01061aac723803117722f24b4694b92bda33f4b7a8145011e1aac35486a70106391cb78803117722f24b4696732bda52e45018cfcabdb57e45a74cfd8d82581434f969e97931aac04786a109aa2f2c0b78185179233f45a08b1516ae2d7c07087132bd933f60478cfd2deb0e4c5954cfd979606143558a038d420e4c5014bc9811e2f2c0c286b9022e135435586a105ca0f5c5a794e314062caa5dcc03116a12ed65e5968c80630514b788bb900620e5c04786ab0d521a9c0418e472d1a59cca5c806d176a33f4b478cfb04721f646d58bc899fb581467d4bb5ad1a52e4036823b0fae1b0434f96c1287e58140bb8bb52c6a33f2b60d68f2dea581cae18bb080632ee41cb8030ad6711bc9134031828a5bc45e5816f02361ae4089811709aa2ee404780830d56391c35386a9011201b40189673287e01b43e587c90d8e0b9467d83d7201a5b025e5c11b0d72044c08b87cb0f9208ac5ea82e509d70f04b6f4031828a046c35c811309aa2ee4b78808f01061aac723808900da03dc14487cb0f9218445ea898307ae13ac0b78185287e403436396c1006113ae3e587c904560f042754bb9828a2ee41c88cbe9773023c04186ab1c8e2f2cb4694b90d821a7c5dc8d28ace71f0cb19967297735bdc5dc568d8d3a1b025e5cd292d66023c26a86ab0d425a345e58cbead671ae4308898307ae1354b59498385ca033408a810f13052f5608b86b905bd2f265e495c517a95bdeb0296f5ad1e581c26b95c317755bce79f80391df95bc60a280832b832154ae056ef8fa2337ab76c3d705c95bae896913d08de449ab74c9091a895b9e08b86c0adcb44d4893846d2259212602b8848991b0f7c64655a18f961f2409f95a0aa8b1ef43da83f30f2e1e4c2e187088b831ef43da85c12a894ace16680ba89d71f2c3e4969d2dbe4aca156c1b70559091e12380e909d6048ab71c2b3074e) (ReplayFast.packedGroup 6 0x1ef43c8947b02f6391c27b8e290e8e30ec3da87bd0f221b943cb83d70bf23bac10795af028a147427d87d926a221f44888a4fa89a2b0a0a2c1450a461552500c17b0d56391c34f86c109ee38cc7148747017a16642de85b30be63bac28e84fb0fb223645338a3f149e068c5004a6782f61aac7238eeb017a366c68e819b14cd13ee48f8aa715462a9427d8fa094cf1f645008a652c5a299a6cdc2bd06ce0ae268ec7cb0f925ab4b084aa18b7a52740a292aa83a300c4524803101f62b1c0bd87b503a217d42fc84ef0d72083c71990f50f7a0af415c82b523a20b4cb5142b5857a0b7405696d683a300c405e8ac90f7a33f435386ab24823e7c3e88c3b01f62b1c4e187b50d421f0c2cc81d10d825a34906868905b20b5c107821107a626d415a8a0900da010c06c802525562a8468e8571222614542e64aa18fa2175c3898177032e206440e948f10fa50ec5494a098d82124c15e82b9083652f49e6853f23a239b215ac7b5241a084436086890fa230ec0bd8cfd0d561aa435380bd1c8e38cc90a82b51b36347454e96c914bd07462cc803101f62b1c27786b90be638cc15e803102f61aac7238e3321ea3bac61d80bd159233f43de8aa105a60fd415c8a0923a203641ea804b03a12a860bd86ab1c8e3bac05e8c3b220e036402582dd2dae07460cd81d1153a2a84552927f2b890746589935110fa2204466882d03a22b0c5318f4314bd441e05682dca1eb0e9caa14f9f98762ab453687d916260544b348a251102066c0d1882d15ca56ec0e94f7787ba0fa452d4d1d952e4cbc5334c998dd61f4411e8393292231466bc944c98830d1c7cf49b5874e26d261dc239045e29721b5c7071f59063611f95d881f71aac0c68a3501f608fc6f687d7017a17c4471881306d601b415e4a9b872e2cea42dc39310b50dae11f810706d6037c06e8c41073a2c4251ac4db18a2252e1828cb4919f08fc18294a929220f6461d40fb817a37b4355818d06f208fc3eb85f111c6204c1b5806d01f61aa42f180310f7a0ae4acf91d109ee1b04b4682d905ae1a7c90a9151286e52248369107291a0ec464c4847860a2c3a07dc0bd1bda1aac0c68379047e1f5c2f888e310260dac03688dd1152178c01882490f961f2435082b904a6096c1d391d104e20d9cb5680f50456233c025884701f61ae434f848d10b610fc4a596bb269258d466440fb8d4e1aac02580170026066c05e823f0fae17c4471881306d6237c92288dd11521aa42f186a101f627141eb83ef29c606f451a862315362bc4b5d96bf087e58bc5d44a9ba9c649345964a3587ae1904380891f03962e8a4e2c6a70f7a1ed416e879718ea540c0dd85c7138a1c048b240fb81f608fc3eb85f111ba215c2f1885b12960bc415f82dd07ae0fd40dd8d1d2c6a2e8a4a5c7d716fa58d4624485b847e0c14b5794a8908f1aac2f18031146a13dc6cd86c10d3e4c4c42d8846919f178c0188249017a37b4355818d06f208fc3eb85f111c6204c1b5806d05720e9c1b396ad01b10dae11f81072596037c06e8b10831b00c43e1818d2a4e252c26a86c12d1a0b6416b869f057a0adc4da804306d6033c158894525550dae54f85e30f7a092406c96ad01560dac1e995c119fa233c7bb90f5066e3fb24a5d2a9006206344a580d7019e33f4a9386a90d4e1f0c4da82b1153624fc004862295371f0c06780d7031a549c4da82b1056e01743548ded0fae00c412094a907ae532c34f80091535532e12094a907ae035c3de8941035e50dc1e896d307ce2562954c18d05792506120930d12812a6e06780d70f7a1ed43e187972a8a07740f492a8928309044a0494b831a1aac6f680310d4233f454d869f056e096ca72418d80621aac0c685e309aa33ec3538a9f0d821a7c16b82d90d125a343548ded0f7a1f0ca6580d7019e50dcae0959f010e252c498892f2889252e159806d074e0de4806816f02ee0ddc12b9445083a58cc4a555c1952a0f7456554cb953e09041bc87d7017a2c4c9a894bf10fa220443d9441103a244441688ed2b9a2f545364bb9a79a123254dcbb90fae532c556963514b92a0612083e729512506a54949107b22a6a0c6c18d1502033c06b86a90d4e00c43e1959f010e250434e8943128a51161d396e300560c6c311494180621aac54080cf031a567c04380f500da0e9c1bc8ded0d82121c77595c1128224c4a22894aab8324bca22894892830e9c06780d70f865b8c015831b2b425b4c4a0559f874e033c35586a90d4e00c415c91d106ce09c407a95710d721a743cd841d083612323cdc253019e035c3e587c900561e6c31181ab0292144c28b93cd250155c60679571035e076cb4e82dcaae30ae41b380cf0f961f24b6b822b1283079c16e418d8d561aa46f685e3006213dc360968d05ae48540c682b328365814b048a82831b0de435586a90d4e0a2415c948904a6474451a8a47128206343114a818bc600c412496c506f237b43eb85f111d2220c540806d00860364b56816f287e2914b348a3ea9972c4ca544a818062532c7148747074e5b146f687d70be2237445485e304920de435586a1057247441b396ad01b2012c54054e5ad8a1f5c54f85f111d2220c46e88572cd252a452c8a6301c20f5c17882bf05b92a06247843f1b62538c54093491541532e0188e3305720e9c2f1803104920de43558ded23a2))))) (q (q (q (ReplayFast.packedGroup 6 0x12423fbcacd18be0c14663474f98d62baa0d4c3970e2605dc0d4473581361c1c7c241cd847627ba0a2c6ab00621ef44f48145179200c435587bd13d2051458b881f13ae32f41cb82370ace0c145da889928762e2462e887d110259640a8881d10ee31844178c650a1207340818105282228920e6c6a1097612e421f8495140505163de80310d5627a414486a12d8a1fdc3eb81cd028a216c5978af11616258c4af8d3d01be136c2d586eb28b2209c9418edb28e22c8c47088dd11be2cd44888857115223b40dd84b90ee612543a789ed07021cd433786470c4e20dc6ab87fb05e227ce02b826893db126c99f8b3290b70e4c18289f315da2c4444084db11ca4a0a0e6c6a100621aac3de89e90fee1f5c3e1885b039a27b45be8ba501ba136cb3183970dd64ea447088dd171e2444454944d097656dc5d449ed8d561ef401889e90fee0e5c01886ab0f7a27a43fb96c50f86216c0e687d72c6907363eb96c5153633245d784db02a22bfc96981cd199e05bc0bb8cdb2846335242dca3510b51fdeb6287f7171631ac4f6943313df591cabe49ed8b561f4c1f581510722248c081941293d30a2467e89e915522b9c528881f15d229a446c8b1326a21bacb6481512cb221f4440887910f62b6c4178ad510c620b443788ed15c20d4c1aa8509061e594c54c81bb2cb527a667e96c513d229745569643155527a658987db081622044728ac9159626c453049d799be0c1463449c580ee06520e6c2370b3e068c6a488e111be2074922819501fe07324d9c5ad262926c63e8924e92df3ddc52e83e3152525960a88175071a0c440d0964b2b661ea4742886690535a0c9b7479b87be0f845d742b587ca0f6452d414596320c1459d40fb828a03ec3da8811028a03ec3cd82450d5600c4b2f82b503b620a46658d9b1a3920a63e587c910512546660882b87c2323a15ac0fb2cbe05143538031048a1e6c15a950305b920a613892910571209611c87d926a22b2c43e89110dd6293a15ac7cb0f9206bc15a92911995170634f85c08f37051407d87b50f36204635c931e8f3703ecb2f8145048a1ed401887cb0f922044b408ccb0f364a42408c7b5028a03ec12286a91c2e1e6e0ee92f481f703ec018879b166e2ce4528479b806203ec3da8145105620a406780d70d561ef44da91eb0f361a7c1f986c112ca1e5c27b81e903ba021c68e479b806203ec0a28829136a033c06b882b23d6112435386a90f7a1f0c4d8881105b20b5c34e9437255625bc3cd94450566017cb1589508f37051406b80cf006203ec414882b0d3a47ac16c87bd05ae50dc4b786b90d561aa435382b9104a09c41b080f50f35204601880fb136a1aac05e86c112ca135427b806d090e3bac40849b181f600c4563482b9056253a408c449103e2b1c11b8567020e0e5c44c881119be3344488956a92cb051406b80cf006203ec41489b50d562b1c41591eb12ca076c0f382b904e234724b2c145056a26d24a8ccbd11330c146348c9918c50ad615e957104360ad2415c9eb060a26c2414c95113660c144f74825a42a52245e5481f8fb25bba2b3c0df01ba3172224cb1715cd0b0602180d883a30fac4174145828a1aac07d8031138605ec714874703a21a7c40f82c10fee2cdc4b2965f1c66391c5958aa1123e2cc43768ee528f63eb2160c81f03a21a7c36080311c521d1c07d82890ace11acb2f8bab02a20b042448faa8583207c07d81d10d3e159cb2f8bab02a2051458b83970d56331406f85d900621b044da89ed13d23114124823709aa38a43a3817b017a1a8415e82b91b36096c8e896ad1a3a03640cd802d138a0f5c1f781cb192620a4412882b2c96244442b88a9102605c40bb817305e24d2408382c1001a5a1444c84488acf207c0a286ab0062275c2b38b8a93af00c4719881f1c521d1c0a2815116ce329a40fc1d10d3e1b0426a803102f6051435580fb017a1a8411e8305103e1fdc58a8aed16221f641c9965f07ca59a406f8e331c8e2c3444090f5102a21dc08384bb08ee3bac4eb481f828a0c140e8869f01f6207cb2f8c56903f051418281d1006205ec3558e331c8e43d440f8b8b17062dfc1c995df1dd62e1a40fc305047a1a7c36084d50d4e1aac92080bd0f7a1ed440f87d9072605444918a250b32066c0d181a10f2e16541f78c38924705445eb481f847a4fd46278151072201dc9ef41d194ce2cb453381d11745159e1cb8ba5046e05ec7198e47174243d403b95c51dd62ea20e8c145175a0e5c53380fb0d5605140188bad0f6a207c0e88599197a074e27785f483a300c407d86ab028a2eb4533881f046e1a9c92089c3017a1ef40e9965f0d120b6416b869d0ace010c06c80ab07a607422b3c4ef0f6a28242fa41d399be1f4437583eb02a2159c0e98ddf105a3344491933f251606ec3a98c92903f38a43a3817b017a38cc72390f5046e3e7c06e8cad00ee459440f881319ba041a8b2c151032932b665981510fa21bac6ef8eeb19593e7e61e815116cf01dc7454a67828a2eb41828393108e02f427d4a01971a486c2cc85f489f72e043ec96af09f659a228ed67f198107466608c8f0fa24cba0a2c03103a21a7c3608cfd01f602f4670814509de2aa45288a6911b22d9c9a884fb90fa220440e882d17a90516670803102f6074434f86c119fa1a9ca0f86ab1c6643d45008a490f6a) (ReplayFast.packedGroup 6 0x1a9c07d87bd035e0fb41e8895f0c460c644da4449828a03ec22484eb87e60b92224c031056a11242758cbd09f70c1462b44eb88921aac27595dd09b6252a275c449175a0e5c21d8449175a135c11b95d911ba22a447089110fae1aac350956519821bac24d8cb518e232e406f95b889af08dcaec88e911060e744674449887600c4564932d153e33f456387d9128110ee0a283ed12b105160188145056b12e45244145828a1a7c21d86c109aa597c35582b509f62eb42248ba3060a2e24b588cd28893112465e8151072e08dc3de87b50fae49349cc83d701fe1e5c2cc892088930c141f2950918ad0ad60a2869f08761b0426a965f00622b2427d844914d2297415a950888932a7c1f29509158d10ee22484b909ae112407d81450d3e5ae427d84eb0876196c5508ba3072e08dc18287d916fe5ac45c2840b25ee271232dc981060a25e221dc0fb028a1a7c22484d70d4e13ecaf784eb0cb65ae401881510e1e03ec34f86a72bde10ec39a8ca701f61a7c35586a900621b0416f95192d3a48b477247f7834632ea39ac397046e1f641f2873526a11c3e2928aa1083e106c00f8029135a024c0b180771ce63a247478e870182376a32dc1450d3e1a9c07d84fb2bde135c22486ab0d5200c4144968d293a0b7ca8c809b2d3a10dc9168ee51f56329c1828b8489d72eb4224412981f604a427544d7828a1a7c4de444981f6051434f96b900620a2467e84fb0892135c51f893114a629145218aa111b21f641f293510342293443e88790dda056c431891110de28941aa87370e7218b43d394ff0771135e22484fb006203ec0a2869f19fa5ae435586a11876338426b8a5d14b224d45318a5f056a4d4455080e110fa2204532881d122221dc3768157032a1ce423f95f089af30ec34f86ab09ae0f5c54f815105121ef43da86a10fb24d446d98dab2cba21f44408879041605cc036859910c6244443b88570f221b941aa87390ffa11fc23b82df057212ec15f825b05e22a1a26bc1510d3e1ef43da87970b7a026c54f83e51f0511260188cfd0d5611245288a3f1496291452383e52a6d112627d803119fa1aac2248a6914ba298c52f82b52a71112601886ab028a1a7c67e84fb0892092426b812981f600c416f969d016248b409444d7806203ec34f8cfd2d721aac35486a70f7a1ed42758c750f2e16645a184d689f7051434f83ef12b1135e35087c309ae24fcb3c86228893112453587f715562aec1f2953889d71a7417244b989722c3a20acd790e71073e6bc955c828b05140e7841509730c145964415828a2c3a0e7c145006229220aac093057105160a28031039e29845c581550d121ae45d187b5060a28020aac1cf006205145308b8b0d561aa435380fb0d421f0cb5c965f02aa2ebc4c08ba517420e5c37580772bbe2ea420a862312aa026c383891f1efe3a44a0d9632882b2e2c1cb86ab174a2e84aef8ba90d525a34a8c8eeb1369055611b839d060a1f645c6897512ee2e0c5bf80df0dd60f9ca1d807709b221f4440887b2576403440e8911102a21dc476870f0e2205c40b981950e72041c25c95cd02aa196ca6641cf839e0e5c27d86b90d12073c417841501f605441f58821032a01b427544fb839e0e5c0e7882f09f60514b2f86a90d561b044da95191131256607d82e4928f3c5407f8ec291331f4411786eb02a2377c42dceeb197113ee0e7882f0fa21054182839d09f603fc6d5482f839e10544178cc0906f16c42ca482f873a0c143ec96af2cd21cd643e8881103a20b46d580ff17a910560e7822f028a1aac35486a701f600c414487c319fa20dc42d87d1082a1cd449e893f0c461bac0a8882f1bbe2a9c552851512aa2a3c38388991cda0c641fa4735906e33f4b2c873507ea251c4a18958928f108400b841b0052187c4a381630e0a15624acc22f121221f443196590fa21aac35486a70f86188c37581512d920d4c417830f12b22554383960d15a52566568967b15b11cd64ac873512bf095416d4959802e00a430f81630e0a55ea39ac7c30d4e1aa435587d1045e242443d88ed10f221bc440882d10fa218c31189590dd60544b64873506aa2554b298a9692b31aa43538623045e242443e88630fa21aac3de87c30dd60544b64873506a620bc4aa830f277e2b6220ac1cf10b61f44018883719fa08bc0a286ab0d5203ec14486110c261a74b4689b52cbe0b9416f84d52a320fd415f83bb059a105437581511bbe3bac552441586ae1f4411786a10f860fdc484888110f221dc42b8abf0bb2256425d8415150a0bc412d824f00ae19341bb826902de47ac425820d005a56024acc20b1b65216e018883719fa073c11781450d561aa435387c312ae2ab44ac8a8d159e1f649a880e102a25b2443e888110f22b7c431882d10ae216c31189550e0e311c56b835324da0c3cb068ae492ab588cb2b85fa9133311c39a485b81f61a843e1869d136a0b9416f818507ea0afc1dd969706ed20de589874f87d62ab20e7cbad006233f4018874f15560fa43ea895312aa08bc0a287b50f86102c440882d106e1354b4692ab02a25b2456e920d0bea16640e78211034615c428a8ae2906f00c43a78aab07d208bc3ea840b110221dc43e881d0d561fdc54580e1028a1a843e184bb087e20dc56e857302de36ca41bc151087e08bc0bb8441031e2aec036882789de)) (q (ReplayFast.packedGroup 6 0x21ce0d0887326dd37ee36e86d90f9937b639187cd0dba15d26efcd1b0dd634626d9c63d087136b629f93229b5745cc6c6c8b909bd35f61178231149124763e8875326de24743b94d79955e304403a8b3c917322e44454d658da61b443e64c51847a1f64628840e8d0b48ec3b2868507a517a63e985a70de21d4c9fb85e885df03841774d579c0a38041154d498d4a097448548f190fa220446688e528e6598c913920511e134f638e871b0c4532b6207820b10fa20746564cc78732331a699c6ad1a4b1a7ca3f4cdb847a336a68ec5bd0be933f638f874299c31134934822109a1337611e8075060e336e985810a99a713a435593ac998f01d4183944f25ee48c2656c237282d326625284d299231f743c84c7d873a48c2637c6f50c0d31ae1938d9d0522396a632c71f0ae52b8628c8596854f182c30796212b7e148400d846485373ac4871847d21610a36570828d054e0a6c7d9446188c2515c631c6530f99317e306861d18bd318698d82fd0d6e515a62fc7592db93176a41802b257e017417e429f85160a7c81e4c4f802a007404a4c478aba35942aa4c3b87c20f9c6484c39847a1032404c80929652fce985810897ab2f54266451b8daa146a501ca0321612f5e30b95a8952f2a5c85990ed0a723d82570d09115c23f225eac46700c621325e9d0b321ba14bc7b04bcb809a10da5e4c681094d059e32e8166828b21f443c886910de05141ae47998dfa170c3cc4bb58f7a1ec435f4baf8fb224c61208930975b1ef43d886c280a3014472f4ba78fca48325cec7e30d892e3602a8627055e191c23b8dfa971707140e48f5697132dac60783e317f52e1e5ce9406970b2eac66f85a519ad2e0e6818caf07d22eda51ac6391469207e3eb881e96ff08dc61d4b678e4659225a1c38d2b652ce6395962a966b1a949a44b338e46393a598c63326ed13c63f284f0962f1d7cb144b0d8e56564a57fc6571d3d2bf60bf92ae87e30fc4a154aed90924a02572d091210e11bc8444a8d95ca0e22146d02f051a3f621c5ca8d15da0e2c1cd8c6e95db31f41c18cb095cb2bf41ba80432c9913162628e4695c30a448144a4b94960e7e1cf8ae1197d0e7e1cd839f16592b8e92484248d9b1b346924ae187322d4256ec0130036025a56dcb6f17fe0f6c6024ad98cfa129a56ac015003a025a569d15d08f2450a568c05f1c8d2b3e808904d1e4641b48d4862d052253fa566cfd521c60a448164aa78c7a52e2552c19715434bdc2034a9b80ba289254cc2190b252a4e54990a4952f2a5c7b385331eb12a5e29b853521712a4e7e5829120552a3e89e829720751946328828094b344f41578ec493db29644f64a8d980630641c38bf295173aa4848829d20512a1e5818c05070a2fd2534c1532b05299e23e84712331298e11c8bd294b7015c9424a599f7a3a947494a4f8c6a4092525cb03072e309a521cf791efe14b47bd4a358c6218ac8114a298c5a18cc31c9182944b19441414a09941214e42979138941344ac2989124914322846d64a03a1ce14e47af4a019d6a0a9c74a49efa17e3ac423b90e293db3ac44f4d0e3053a40b24f1c9e31d5e435423e90ae93c7278c23c847f1d59278e75a847b2169275e7588fd50552438a4e2c4611c8e25dc4e285871c8527167238977003614824dec6e113c526de31b94fe936b42fc858846f21c524fe4da893f216a11b486149b5a15e42f423790d492f328a44bc49ad846a4d5a4c0c59f1a2925e6b628d3292ef1f0c327962128ad25d6120823912d5258e7d1852d1f15256678790e31faa41544aac62d29fd252e8588fd5128b18e46c64941a1c242c4864927921b524fe2398479215524d611c819092634c349184921a11e233e871873321cd22b60a98ba6913309043ed930e90eb4584399915c8ac31c4c2b04849883a106c2474847828e1562417c2c7035e0fb41e9482b8f7a06ccad083d4904b108400b841b005220860b1855490374a0c43a936e9023508c2e547fd836a5b3a39ac64d1091143e28785ce8e1f18ec6ac45c1975a2b222dbc8ad10c6236a2dac3f3247914ee3eb952289af21e443781452ba511263eb9479093510ee7be8fef066e43da102c7cb0f9219fc16896df016208aa0cccee3028b08141db41298b6e1e4207dc6e90b4e4fe2018c0fb165a03ec423803081f7051422487b5102203ec018814508921704355965f1bda33043e882370f6a1a8465a8ca701be0e5c375807709b2577c65c91f9196e055c0cc89c51afa206440d8c711152232425d843f08de514c27c853a81f71ed40a28449102237b41ce84492cbe051401883050b821ed462d8c4b287621f440e91f9138a055c6294031806229240188a9f0f6a05142248811006225140a284492cbe03ecb5c86a90d4e1ed41228ce1073a08e426b843b0252188c01895ef0fb2170435587c329220f9c95d887b104a1e9c47691f91c9e4a2c0b4859903ee5b7c16f44d7889205142e08031159512e62da92f488931c3c25c84d7089232f232dc5970b89112626b870f08921a7c34486ab146a2eb44ef865b19820e5c11b95d911be23b447089110fae20acae644d78e1e13ec38784490d560c14aee869f175a135c669865b07ce26da387c031149200c454f803108921a7c67e8ac90fb208e43448acb128a196cae094910dd64aec43d87a72aa1196e34e81450d52) (q (ReplayFast.packedGroup 6 0x18066de832714a20a2c3004b6389da2132528c32705d236f2478d6e719951cee02281688c5308e411e8a5089372204472946110fa2444466881d073a1f5ca3981770e76126c663944f0c5201544784b558792365a52dc6a526c51a4e338869293ff2e2c77b81c71e1526ce5de8d1b0b56345a49ad39729652466128809f0fd1245e1278a5a921f03fc5c648d785d21eb2411c7d50726242443e95f310f51f8602580d88f5b027c300c6010bfe17f4133c267058518068e783811076180490082c28f4b18b4154884f270a53ba1c0ce41239d06661c083110e2a1d4c0cc890f2ab90666432886f03311e8e2d5823527f11c0e1088c050e0630443e787db184a1f546148919183e1e943d1816f260e17e4a3b93ab16de16cc53a8c1d0466308c06f81a31606208c0a98077103a24d2381c7db0bf630922fbc1570476064a2ebc6ff0dee188a104c4030d6a1f32101c24301aa07ea001c7030bb2175468584d50f5a1c0c00186e50f52176410482030f461f8446b85f7041e26cc48b85d70a1227fa4d9c7ad0e06000c37287a90bb2082410187a3136517de46b800309aa1eb43f087030dca1ea42ec820904061e8c2fb89b38b6227fa46bc4d50e0617643d68edf1775175e26a87ad0fc21c0c00186e50f52176410482030f46175c6618d3116aa26cc46b47e18fc216cc2fa49ff996a34445a389b31a0d245e2c987b10be922ee0dc88ba9183010c75a48b78c3a1c2a45ad2ab17391eb638185d90ba63432381c00309aa578426a88ff0f66245cb0f87ad116e2e9c6cf89ff0f6a1ec400185d30e061424a1188b50432128c2c986230a962302381c7e30fbe1c0a48bcd9f1b311eb647f87e70ba617545b287ad072e2d8a3d6cb650f5a367c47f85d50406174c3ef8d43122e335a3d6c0030dca1eb43d18736922f245c441949096cb23fc66c8b651b49336647f85d50ba61f8c6a04b658baa1f9466c839116c936966cf88ff000617542e98d410e82380a6cfc7e711fd27fe47f87e713fd361e3b9936726a127fe2e989ff0baa348a4ffcd8711fe1ec400186d513fe164c10c87b30bae174c2b88d1e9b0f23fc26a87b100061b544ff8593041e17da4ffc0030ba627fc2d8854f0b722f0c5a781511b0d36662eb85d31a3d22d626688b5109927fe47f80030f0a1f8c38345758aea1342460c8c113fd360e2808623094616526c0c6d30daa3b4a6b9c1bb0ece0f42491c391124526ce1f489b29ad71c7c9344d5d8916527c2484d2f8c761af24d9c5ad27b626ca68ec63f0869223620f863b111933866b286d50da2088c2b845158a2a15c25d3c7b50f66338245bc6170c36116445b48ff89aa497246bcd2f0b623a9245fc6ab099922ee0da802a8de7004437948b79002133426884a30442381431148b58436132c2cb489f974e1c7cb2a46c3a6d2102a312c7e11a39000e0018e5c8b5f52e40904575844215d2298c1bb268d14063af87630c45138e355884c89bf02dc256444581d24a22162c7df0d85000e00182c50bb2174c26f88b5000a111471742c588e638ba001ce6900060b142718e230a02395c2d78e4a8a03138c312850108d611fc45d45018c4a39a42ec85d31c964b746c38531117e1402345c04b015e0362271c8ff058a388c31284e31ae61a2c72b853f23811a2e7348003058a388c02586250bb2174c44f88d7116e137c235843889c739a400182c51c4618942ec85d30d163574a6785250a7e395c75688d7116e3604271468b9cd2000c314847f0d16367a44fc89f1d5923fe1628e230c4a5aa2162c479058a367a222c4730889000e47f80031cc639a46b58db50a4a151c6d585011c9535ae7348d9f069a361a44fc5371b0d223633c8622800723fc7118e631cd2000c71c8679111a010401d86290bb2174c6b584df116e22242128d830a5a53146cc488d9cd218a42ec85d31119000e31485d90ba622342ec85d50ba6000c44f849c91ff1894235847908fe388c45dd4b91ab91a2e15485d90ba6137c45b88bb11fe23e433486630dd61804345489f89be22dc44f46259b4a189276dc6ab0fc61af267ec7e319f93b0e3f28cfc9b4b18f49964d8d80be121404b47f38ce203f2312ce231cd2230431287f31cae14cc2128889116e17642e984de9b0745cc21285331b4936060818dd48fe7230431285d90ba61fcc01d888d9b1a10a23f9ce69118218946c0852d0a021fcc44684249b0339a44608d730bb2174c76186250bb2174c6c08d8d084936062ec85d309be183c30686250bb2175445a88b7240e22242148003093a3b6c6c094c51b053b6e29285331cae392c9528e389d8736349114ead8baa174c75645018baa175c36585009183388c23c8e5c8b5f17542eb86cb0a5216bc46085008b5f17542e9876d0a5216ba75ac0af00553abe056802a9d5b1db42d744458bb2175c2224ea9827a00aa752c7e70be93a7e3f392109b5717642e988bf917e22dc26f4503a9b6140a162c5d90ba636aa051d20101460b140d287e89d2718e49bd4e9184824bf267dccfb19d6136c6714e8f8dea1bec4004e8988021c843e64e878d324d0a742c6ad173939ce05c95129c9f13b4073816d159b01a45664e43a38a0a1a700ce01069a0ce47b54e179e3a3c842378f2a959b195c232407f80fe2b32702c7270ae5380679b833b1fc133e69c4832099ef33e437886eb19ed) (ReplayFast.packedGroup 6 0x51e02f841d0116023c57f81470d5a4f620a3c487011e2bfc27f964d083a017c12994d70cae49948f28f61028e3dac5c691c31eea223439286d71aca0dcc3a083ac9eeb4b6474387b30f620c6c3714f6b9ec2023c57f84871ed6470c02f802104a6107432b8d570a323a1a7b5c253083a3d8432b92c10a2e3a1a0a3c08f15fe094c7b08f6b0f861ed417a86b7171a4b040a38e491bde18eca4044ff811e479457f825300be10749a0817d09fd3db639087dd0e913dae33a867b261120a63e985ab10513d8624386c089ff017c32b92650042039c0478403090e045427f94491aae470c5c64eafa72a59147574f2ba39e4e143344d4f8c1a353a790c05f25a93c566c58eb5828e487a757c69505f13ab63f2931e9d53400480b852f1e7d3a4e0bf8d9c946b1b542904a29945228d48038627200938d637a86fb0c451cce80e873320412c8e59d83e1164522e69ca869489c33c6c8a8914322ba138431588b91c6939be329871f08d138d601d84289bd338849c28e348587095402f841d00863aba003c2e90ce237a400382c29c4f389c8d44c438e5e0eb2551c72106ed2a26544830306022a8a544cc43060e2a22734c5cf0b96399e2c185589cc7511c2e74e618ffa172a72ec54f29e535c630e8d709cb7107422996129caf0c1c1808a849cab040c53a4e5181d2038c2554e49883a114c0bf8e489c9718ac0004e498ae2145c3114e41807638e6315864924bd0a7e151829e9c6f1ab40184e2fa352049c8264e2da20e0b925e8c62b02062f42713c1031e55388e3d987c30d89383e34f82dc9bdf2bfc8f292ed24524b0203ec17700fa51ca6e9c6ab2db137163f2871f0e9137063dd860696c703a43558b629b3b1c7c2b84d8f89e63a126c5c72b2ba1361684183371ecd335e66b90089ae30b2c4944b8d971a4b026adc0110121355e25688fd2a29243e017890e98d71a042c484ac972712fc56648fd9ce64bb425448d78166130c25448b7a97612fc21c800f002253b423248a186720d241a68f689013202419b834721f920267c283311ee91fce13582fc8fe316949f0445b8d56116c26846938c1a22da131c01100864ca212fc2a92b2d030e3dc87cb01861afa096c54b2c29030e6ce812d018618f41318e0f064e0ffc10a821d0d261e2c1fa8dd305b20a2c6b8803904be015c0298e2d1ab63db4a67854b03ed1a4e7118e6684cb1a7c3cb426384ca098c6c2833329ce37ba209cb9f0f362e4a132c2631b0a0d2c73342639b3a0ffc20093fd1b15097e19382d51b82235c6e9412d825a3984131825f05b235c212fc12d1cc2098c16a8dc104be1e2c6ce8041064e0ffc1fa81bf1ba6202474942639b3a37146f783311c1d097e7138e66825b0ffc2008e271cce04b4a5a8dee825b367412f80bd08464a1c0968dc1008218c411183ff044e085410e83310656383c6ab81ed07ea4ee43b587f3239d097e6b8803b025a3704318868904be06fc170832707fe0fd43b586931ba623f4174959084bf0c9ca5988072402363c881412d825a383c1988d9c825b100c1ff91df1c6e389c733863108260c9c127840105a635c401d80a11142361409682631c721e3472a81c50a6a2e045c8937504be4bea131ce271cce100c1ff91df1c6e0c9c12782d31ae222846c2866f0c62098c3f88e490076085410e81f70a821e3472d87070e5e367463591cf27aa374a131c40307fe477c4508d85025a0b4c6b88e271cce0c9c717878d1c7206fc725826504c63902725c40307fe477c71b80a10076104c193824f0fd2201c0644e418802100c61b4e3987fe0fd2717cd851ae20c9c10a821d0802100c0fb8e55038a2e041308b90914338dc7138e670f82087472885951caa476c72485790a4e2282713cd9d1c470ffc200834d067236149fe8dee9c3b01446b24e198bbe4e3a70ac7e7259138263568e038fbe1afa6f1c55d1f6215626efc1850e5648a41bb826b0759372e0da85110b2136f62a58db78c7e10f23f8c4130fe21b3c96f4dab802236ca6d2c3f107a21d8438548c9808a3aa229ed2db0a7a232446f4d9f8faa068c2d28e6e91ab0eb41ba45818bde23542c04d998f4e0eda6cbc33b1fb5290e30586170e1506661f081988eab03cc6fd95848aff1c843a4457d8afe15f43aa849e941328245214d938c2a187419296509adf377c378960a93bf277c4ed802a92d325a44b3802a9aab0e4c1c88b509a971f0c54d83749a8319e42564d31965a0dfc6384cd9ab4a08aa66bce0122020cdc7c64bd188f22f42527d0010c56293a31ac62b0c6a46e25e8cbd1018d333689391370a5e3df2661cb5d185a0e646664ba78c16119a5c6d21f23c92e2e7758aff16192d9620187e70d5a1f321a9c39307ce1bac1a94a518fc60e843a4485d8e420dca3d6d3a103e91a3695586be8c0300dc0e180c8861718cc90c8b30852b544440689050d1d030e06194fc824f192433140c39b26030c1ff8403052a36f433d82d10042049c1ff8401063d0a566c983d7057e0b6c05e868d024f0cc46f140c39b960c9c70482d51b7a29440618d5500a60a5416c8d6f1a961eb46c940c39b96382416a8a511b7a0c9c713829705b235bc6c98db7007238d4300883b108220fc02b92011016217470a81271c321a7c6b78db71b960b5452883ff07ea0c2c0df80c30206387424384bf245a545a185c0f70615)))) (q (q (ReplayFast.packedGroup 6 0x107c807841b20020b546ed901e876300a420d80170842149494e8ea902d607c480d4135883a402c2109017083e403c20d90010c3e00a42088251014e19cc250885324ea0ebc1928fe707623fdc42881350a4a4a7480d8ea90052005c6f34135826a109c4439207117a1fa424f84432945214620d90010052005c3a5c03b007e3c043a58f3e8943107c8078673014e108480b841b200200a44478851094215e480d8f050852109401d85251d5252b47804f058c564072424c8491e093d1620f8421201e15e480b4ea18fa63a82799cff705423b32782cf0513f53c8690b84289e0b106c20e8ee49caf480493a4a518e42294272ac639239d2406318868f249224024f9c64d13e538be20d842105274ae48bf8fad0a5e46c2146c2930519389e0f88558914300a400f8025002e277a2d9c5b31321202645088089c0305d41fd9331281d37ae11d9594945b167450b4991883e1084a8e498b931616b42d58a2c9317262c2d389909aaf0f8ca3e4d4d8e42548266bc219042207e2618c41b084246bc8bd852f1f4d074e3f381d2985f06c49f74b7784820f749e7451586923f9a27ac60b0c2e1a32123d35b179607da04acb77184900060008247186219d4a41805f083a0254566865723ca13d40c2955319ae3a1c6178b630a2a355a66bc001012a2b345838c2e97df33041838aca95b72b1c1838cbc905316b45e140fb87ba03ea04ac0011b76091c33a8c31272a4adc02f846517de084c1109235058e335c3f38095008a010c10d95db0fbe1f9c91a82c7057e1a2416a81f500fe2ffc6148b6f184a2b6c4144cd78ca6100c36287cd25921a7c27b926f0bf216142b84c31a6364e54a964c2f80020262615cc2b06922022615cc2b1e8a0cd47994c2b86660d2c7f54befa72a391c17e48119022173a5f6c63b1119091e000824701312fa625f951697cf395c61f8303153d2f96601830517cd265e4cb8a7495f71f9c97a479b8f3607d2546c4f506e91e6e0d78da8848f091c0008c310f362a3460282410fb610fc5f44a8dabea30423cdcafb0002091c3cd8c3115fe19d4276869f088a1b143d98a8d16ee30125f1d5c316d92dde5b795c318512a361bc8a8c95f70004123879b18622bec583c4ed0d812bee02f9619012e0b941eb85e315fe54b423283ad0c2a2c34131838907da25e436084d52952301227ac6530e56530a123c00100be2b5456e95532c321e6c57f806d087e107457d8c31048e54b423283ad0c16185c5868b0709ea1f9c99b4b0787120ff46198c0b160e30ac5fb87d90472176407086a50e2a05d40cb8fe310320f5c3fc87af1b52066c3a6958c848f091c6198c0b160e13b41ce8239088a4ef403e8b77186a30bc1f483ad201a2c340ba8bf695f7000402f96190f362bfc0368c3117da2fbc57d8be5048e1f641ce82392a5a0eb45868be30e2a05d490981971fc620644328335168530c63cd8aff075a0a4a0dbc1b72565307611a859f1fd12fa660e8be923a62cd2604c3dd28f92b5e07484ed02450a7e2d5823525d10a4e14f8293151d26c62c287688f37017c000879b098a13b408b805f0002119430b87e32a5a39bc57f8dbb15ba5484a4d87cd0746362c19283c7077e0b6a3cdc0010fc61b1433ac6ab15a1051e7008cd680033d84243814700021f8c36286ab00be1f0c3da86752ac65b643a1863b09c20e8a39ec41d08a637ac6ce45ed8cea19dc3e640019ec21a7c7b085ed0d3a00022f6c14700fe267a000c001028e01fc3cd814700fe2c0c4d8814700fe30a406184870e7a0004b2691690116051c03f841d0bda16642d385ab0b3a307c5b78c23048617748f3822a8bdb08ec243873d000245a4045814700fe3d8402f806d087e10742f688e1103a2334a398c2116e62fd478a946b15ad2dce0ba838d289d2b5e20e84e11e2a19e433d96889363051c03f8c268003121c242814700fe1cf453a800105ce265a000c46b1c4e356c31689b102063c740008f049363389c791916f0c5600ec6a68e2e932f30141828be892df266c49b8305132d23f6b5596108e7b3c840a3807f0e7a1e6ea3b8c248e7b051c03f8c27028e01fc5818f61028e01fc087848725121a7c34e86991c4608ec02f843f083a1cf44cd8c0f16d64d0472489b11812238446694728e7b08ec02f806d087e10741ce807d0f36570c4d5873d18611e6e20e897316e61cf6724934089ff18e4a4344e188a6104e395961c828f121c57f93b100be051c048804323663d84243848508262bfc35686c50fc60eb432b825308d61074743869d0d3213fcb4892c11bde12c46d882d515ae1382267c79b191d104e2438aff0d5a1b143f187e700be051c048804323663d844b7865724ca1214383841309fe4b0426792ed11fa0b540fe85831caa307c3838d6f0e793dc631d8f6b8daa1c2a77ecfad1e7e0ce47b84e55a5723cb48d5873d1ca9377e1a1833d22c113fe8f2921f15fe1ab436287e30cae13fa6add557202125be02f81471ab522b61fa82da911b1ac4311867b05f513fe34e86992c36377a209c14723662bfc7b08487090a11ac35686c50fbe223425892ed1dfa0b542e788ad09fe2b5c4b7841295af3c6c081915092df070c0e38f28915b13844b78b8715ae29b44568a549dfb2bfc7b0888d058e4bb2446caff23ca195c129841d171a4b046ef86e11d0d13fe7cd81031df9) (q (ReplayFast.packedGroup 6 0x95c12a83ef1ffd273e12b825507da007a4c8c0bd2d71262e6cc835c8f4706ec3d149878fb2336a498c01701d210040c2872b2dc235a4b1280ab0245246e3ed830719b51de630c858d0e420e8a3bbc7790f3a1dda483c4411152232c25d87ab29e1237e18b83d491431bf46e048938d721aec6b248919a062edc2d28cfe91171ab46a548538c7218ac7ec48518e3a1962424c2130436035c0fb48358faa54fc204482587ce2f1a410c5a30b5a16a46a1481793fe428a406c6ab1739071678c9153038a3e023d1c25704aa1d9c1ea4789802e1bdc37f93fa8edf11dc891474b8fc64b2230fc6a52cd918663f187428c231f6c49846019d8211bc76345ff88e211f489745b38fc61d122bdc0df09b64b94b31453187ee068c738452d8e420dd227ec7d325b513c63ae83ef18e9128638a83870e6d125e60492e7257903ee3a9824101f511260ba838d27ba4e7a221c7d9073a29a2214c23b25a5109e71b86be884309041c98448883f0f9c1c98884883b1a94a01441b84b60bba208c76f11bd0ec63ea8cda867b110459a416587d2503c9da943a818b087c3e640298a9e05a2012c72106e1007e0d783cc802f212400b802508d6007c04b8289012603dc014841b083a107c06286390082473c420880b067a11b4237960502ca467a19ec029083a0094062804101ee212420d841f230e464c23c960502cb045ca888e1682bb5814236847923250316805846f203900a6062841b20020594292841b00523e2471783b102b900a6014801702d1059620d9001018a059419e917f06620cdc8a18e5d1f110cf620d8165067240020b2c41b2002031487f816522fe0d347c48349228607c419e4165883603140b28f892002009423588490c3e00a400f8611002e0c8c2088d590682449c1d080968823106c80080c507631e341a3914282cb153c50840c5804a11ac424801f002e031404940c78c72552a062c3b1004a212420d841d083e108407b80c72002403c805929d08da404408b8f0100760284062880d11223c149ba40c781ee0ec4012846b109200a400f841b002e107c2108097051205948b691750af21044213855502c606fc06a8f1d2b0e031c2ff8807240e387a213c41f084228ac4c893ef185e163c517820f0f6217e44c544118842106c8ba8029002e149429581691f110596424801708d6007c04b828901ee00a420e84210c7201048e78841111e10b429285270a6a463c7d0846d02ca46940df81172b0e3c9a1d8c02508d62124014841b002e107420f901b22f646448ce8639008211b48d383b101ee045c79480a1018a2034448842d0a4a05a461843b19092007c00b809282bb187c30885250e1638ba09ac349068e3eb2064c5cb0a620fd2012c0c90052106c00b8421026a05741d88025143610444108a1b0dca261c1eb841f08421e3451085cb0f4614c43a989ce8823261c30f80290c22005c508816b0e16056c2d4878d1f4d00961d8815d130e187c01486110836005c20f8421004a28440b5870b02b616cc3c68fa71f123e8493c8f96804b261c4fd88490c3e00a400f8611004a106c00b8421082215542de870509e225a49518151051225147c444118052005c0b143b182ba00a420d801708420ec40b18558876300a400b8a1102d638ba0aec029002e0fcc0ae8a1b0762104450881691c5d104620d84210b7e154a1d8c61f0c220cae38294690e1505761f98a2107da273c3a988a107ae09040ae86e527f216642ce8c2f142d057645083f314420f5c20d842102ba0de4af594bf259e28420aec61f0052106c20f815d06860cac88891a322fe0c948b983af0776221c72b907082bb187c014841b083e0ec4893832522e60ebc1dd8887240205721d8d0f7067245020aed13124ea418209ac0c9026a106c8a191731122222c9238817110e00144a28289008210848ac841d229200a400f80250c32005c1d8815d22c20d0c296834d0672446c50890fb29f2154c2e1904112d216642df8a211126241c50d415d8c3e18442088a210e161c14a348a1b02ba30bc516915a82bb149437281bf0842456420f914f0b32153c2dc8f83142e04bc0ae857b04764fe21d8c61f0052007c3088025002e261c1d8916108221c2c412854f1f0605444b444118842456420f914f0836450c3b5920f22be1e248ad8991238d0ec60148017069a058c7c14135826a261c1f288a0867b106c00b90ff24c63e2209ac0c9109200a400f841b002e107c1d8813522da2514144834906620d1c8d19105067a3e5a1d8c8490052007c20d8017084245d44a2828906920cc41a391b122163e8419ec91b02d24a8c2a78202826b032409a824d0c3e00a4208841b083a107c210833d06920cc41a383b11f1236c47be8f910c7245cc1928323110e223c298945306c2001450b8a131e9613f43268447092e20d21d8c5990c3e00a400f8025002e1074210816912d2170c2a785bf1442444450d8323120e514c5094135985e471c424801f0836005c8bd894505120cc41a3910d1f4e246c10192a281930ec42138ff7083e403c20d90010052005c09a8f010142032440688911e0a10a2064c601019255bc79f4135826a3f14213841f201e106c80082d7203e18c43378f20884f106c8008029002e00ec01f8f011e7e058c0ea81ef27de406c7a28a168763106c8008029002e1d2c1d881351f8a) (ReplayFast.packedGroup 6 0x94c9c68b35270e0bbca6088a70ff6257c4f9402584ba0f5c4d7825313d6288c3ea93391872220443c881510ee215c4588b3505de00bc4af825304ae27046c58a31088226bc352892d07fa092c4d389f3004a212c51d88030352358a26bc25d07ae26bc26b89eb14461f5461c888110f2205442b88b1144201b44d3893984a60ae226bc25d07ae22644ed4147814626bc0a3830513b510864d783fd04ae094c6c5802513ca27c438992a10319051e12e89af04ae094c4a7893d06020fb41f989371276255c3a981471272362c012894912a61bac210414784ba0f5c4d7837b0622135c44240a38146008c00a89f9028d055600e8253002a05524b7c37d12de0c0449e49f98d3e0364b5c41478146051a1bec9af05ce0c0c4b741478fce188400e86130c36051c382870b06fa13bc2fa85410a96227c234848a8abf0c4c15c437d84a627fc189c01d002a024a0a3c2570abe007430d8e8109de11946e180150c2610e40a38db908de27e2051c94304ba0fcc195801d04a60054051831306fa13bc0aa437d84ba095caea93d08627094c1be899a8147028c12e83f31439028e4d7830504ba0f5c3ea93391872220443c881510ee215c43788b1005e281c12e83ed037e0f5c4d7824b271a2cd49c382ef082e029c3398057139a52cc3a9880701461fa418983b69e8318ecb384f278a22057c2aa4e3f80ce38fa790c1bb0ece51bc28f83d09e0b1bec763c6f50d193b067fe833b1fbd3aa6078802a99a334f430c4ba987aa08ac17992d6974b035c0678cfa8b031e3436a95991e81141e57f91c3159908d60d182350b0104be097850687870f0c1fa4b8f998a31146398a5b19a12df65be8b8f174a296c5d44ea18f861ed43a24e8f8b6217e410894229d0f0fcc0fe4669809a04f42a381688ccf546c4f945fd8cd217f43334c638c9e318a45ac5130dae05220e7c393039e524200bc0171169223600b888c97db005c5f64e35802e38d2738c017258913d600b84f49cdb005c9f84d71802e35c2464c0171191175e00b85d69183005c4604d83802e360a280c0170a011a3600b868c9177005c45d47ad802e1eb272ec017266d317600b8c5c9caf005c9d04d3d802e34f272ac0172699393e00b8e8e9c8b005c7434e3b802e4e9a156c017055938be00b93a49c3f005cb124801802e200270ec0171cd9383e00b8f6e9bcf005c9ec4dc1802e51aa6cfc01727f51ac600b86b09b33005c9e54d97802e4d026b4c017255524a600b89289a97005c8f44d49802e495a0ffc01703fd350e00b91ea99ff005c8f34cfb802e47b2386c0170e1900ae00b802a8c47005c311477787d2562c9b38776931721f443c886910de262a670ccdf175621cc6494cdd8dba16142914c6f9b2e3f1a618c25300fd30be12e89fb07e625f2615c25704a60d347da4aa584722a92604c03b1e05031610e80c49547095c1298aa29357183c4d54b65846a3a82014c04500512b861f7937c95270f5c6154a69864e3872517c5df19c104a63ad8128945b38ec67d4a2b89e6393a510c3031a91264e3ec8992943702b4b6642b18c420ac24b9c62112e5237e0d988de93d3010472a445b81e2116a3f9c6ad0fe518a6120862893a7176c5b241b5836a2b824e7c71b18dd22de24188b68007000c72249c7802e0b9c4d792be938b193c4e249bf846a3fa24b2c3df12c926ae30b9690934b1694b0044af846a12ba4c9c39d2d91248e11c892285631c94158498d872259724bdc3eb2c6d201623b880492eb0e74806410d89ba04324b9c7252379257e7de89e8925f0e14a2a4925872e559a074c0e910991fc611e880f1026215c43f890b0f420c14207455f804e00540b1425d84aa383c12e43cd8abe16ac1e6455f931a16744c743cd8b4a28da145c74d0ea21d4cb43425d84ba276ca938a1d07ce257c1e681bf0faa0de412a82dd0d120a2c2af87530ee2249444187f11211157e4e789cc85170a2c4d7825704a6095449743cd86f20f9c1e6828b04aa0b744d7825704a6157c497d1cb06723f0c1748fb88abf562c43d88ed0faa1a242af8770879b0f9c14583cd074225ec188892f12f90f364d786210c26094c12a8705079a264a4adc7e723f124be4e789848fe308f411c892f01aa256a2afc25704aa1d343a983cf1399009612b8253074200921e6c6eb215241141749064851726bc12b825304aa417483a82e9206d097612e83cd13ea27241f0899b04a6157c1458fb90546410a145c9af04aa0ba41458fc28abf157c4cd43cd84ba26bc129899f06020f344af80d513a62a4a1e6c3cd133d157e1298a92897b25d44f5823b12c10f36129837d943627b2171c5d91152523c3fc855f0979097617189ab1442271c12b8255079a06bc4ca89af04ba27d4180825307ca40aa171c25704aa0f340d782e306fa0f9c4bf437d85c60fa44ed42e3935e0b8c1be825d0fe10b8e12b8255079a06bc1e7874d14421e8c4d789b9137e26644bd830104661694171437d84a628843f8837d074640e23f8c25704aa0f340d787a3133626944b987d504661fc2171cd9f05c64daa510c25704a609541e783cd0f7656d2171c689017a0b8a50dc01d002a024250bc0df19b5284e06f898686571884309832a87330e6466e49af935e28461298255246927fe4f682b9133d1fc612a82dd05b61a2405e87f093871a7c4e196b893f7))) (q (ReplayFast.packedGroup 6 0x89619583f3034f177410386250722111a0a2c32b07e6081c2ee81450eaa111a0a2c2070b3a0cac1f983d70bba1894aa382410fb60fb46508757028a321c0d385e11a220b8c11287c50816220443c886f24560c3c1b983a1088e15ec0bb9539198e4d546778acb1b1e1ada0a2c71906f60c440a2840a86570b8c2cc87bf0f6e0cac40384d685c70f5c10385db0bba0b8c3b986cd040e135c3e487b70726538c26a92d085c70f5c10382290bba17841f986252a8e192c12087130726073ca718d1109aa136c9448aca840f176c65e8787193a081c2bc851b05c634a22bcc5db0ba1081e3d185db197a1e1c64e83d9040e17746918599042e087c2f081fb1c1a496c3ca42e38f46176c2ee8d230f0e32740d38cbd07ee081c2f08d0d0bbe347c3e4822907e634ac3ea948b19061fec17d8c5701c21a94452857905c61eba452c5db0f9208a417d8c570f8a373c6df830105d230941d080510b651fee2ed83f31a560f642ee8d23034e1d5c15f83b910de1ebe5a7887928751e8e2ed8787193a32f42cc87bf0f6e0cac26b8bc30466146c4038d288a370f641fb85df0bb6347c38983930fb24d4428d88788f0f176c65e82070bba348c10f878709ae2f0c1f7928f07ca556470687958af2382a3c3c5db0f2a315c65e82070bba348c2cc8217043e17841f6820303f62b1c92d83050f0e373a3cac7bf043e20bc163928f09ad081e2ed8cbd0bb655343fd8c9d0bbe347c1fb87a307b2081c69487130fb2146c43c840b0ba308e45a7451b8bb6177469181a70eae178468682290ba221bc3d783b90d4a0afc9778c56840f55342ed87fb193a16643df87b70bbe17741038d2b114a1e54473851a914b176caa687fb193a081c69585990f7e1edc1f9832b100f1bf4401c69f0f21081e1ec83f70bb6177469181a70eae178468685df1a3e1f242e88b4f02ee08e4a1d888110f208349aa886f040e315a3fdc7bf043e0f441f783ed09ad1e8e11285db0f8a0de41b9837b19051e1e2bc8dcc824b04945624773a5f22e8a3aac5dd0722189238dcd55197e0e5c59646ef80f6329a373cacb0b3a2b1235bcc5b0b3a3152325cff11a59189665d859d198115ee614859d1845157e2af8d231a56168468b455f8abe169c2cd8d268abf346c2ce8d14885305dc21444d78bb6177424cc4211a56348c2d28bc2884310845e3859d1781111e5a9859d169910862cf85ab1a4d0df619b8da086571774195837d0b5226021becbc10b362ef2195c5db1786176c6c88d1686271c7438d87c31c8a51fa176c0df0d4a0c1417642998d6e17842018754846b1bc42d6877282d724bc0ba825b256225d20acd68d1cb905563e99360829f54a457783dd15e101f61ee94be804b0044935402380864f1a00ecaff1dd500160b5807d0046009412e8257004e00743098253002a024411a8159029e24dc4ae89a9000a0e5c1d68fc8829f053c14c83ad02a908d603e823482d7008c35587e3065605aa11ac9af05ce25ba0b5c07d189e1f8c01186ab04a627b436284d509d2269c03e825313da24dc12e83d706fa22644cd407d8046094c03e87e3079a157a0aac9af04ae094c0b5823505d23edc81f8339206901f6b5e831300461aac12e83d704ae094c6c5815509ce0f3436082b90f9e1ecc3ef87e70d1201b4b7084bd02de0884268843f00fa27c47f1896c80fb10844f2807d12c1108612e83d71fc6208c4b843cd8d560cae27386c486270de4a93428b900e52ca125c1771b8d08d612b825520b63f0419c9062829f095c129814e835305d455240058962439c038807706720d3431b90271ea6058c0b481ed0a4a3c1c080907b239e13fc41d9077000a111c452907882b3095c0ac416b84ae42547e4833920e5009601186ab04ba18840b581a924e2184c01287048353008c3558939173a139c189416b9862267a012c7870d7d008e012802282b33a54a048ea6829f409c7d983392065008e0118027003a00544ef4025829e250c4d78305004a135412e8621004e184c00a83f302b250f476f93d1065610f4506852103e22fe20a7c943004a05644a18985004a053c50687e709aa009c00e8023002a25a431285f5143a16642d88165034628520a7c023135e0c1412e8621004e007400a852502d64cb47a0814f12d1056650384db1431053e12b8151028f3d9c7a983391e61028e0ba81770ccd009612e83d7135e028c0a3824b02b2053c4e8898f0f4627ec1188a3713d628f43a88305004a0f349b586890351053e11a8421047e174c4d780dd04ba0f5c1fe892b13c2272435287a313f6279c4fa81a30b3e4a0c3e9828b029e4f3a210c25d07ae26bc18292ff0b56167c4e687a313f628e211ac25d07ae26bc4be8c2f0f4626544bf83cd060a4bfa0a7cc6728e2237411a8c1d0cde1ebc377814e82b3092c0a380a31266253c210893a829f1b9c615849902b2053c325891688431e8c4a6859f034609741eb89fb127a255c3ed8e9128e20d1460e424b875e051c12e83f5028e270a0d4c9af01ba09741eb837b080e220440a89910211051e0a380a304ba0f5c0d4894f113224f20d4c25d0352092c21083f31479108612e83d71131092e12e83f313e906a64d784d7004a174c11f87d30352278414589b90d4a10844cd857b04a6257a0d4c25d07ae26bc98292ff110221e42ce881510ee215c4588a07135e) (q (ReplayFast.packedGroup 6 0x392457e450f8a1e172a72fc0c3093d37c66f88cea9cb3043c26b870c96af0f543b2c7610ec92c5658a938d16ad39363b987870ab1392e46492870d9535d675a92288af30ffc24f85791ae9390e69e87429c7f44f423c91269c6338bc0fb4e25845604fc4c84e1f855a33ec1154e198ece55ca708c5ed0ed136fe0618dbe9c1b18ec3e4870a9c170ba47254dfb8ee65072637c6a718dd315600c8c5483a305440e84deb99822cb46f58cbe9be331e459e892519d937b610a822702391cb628d816306561cb26f2c42118ad1cb601080f48e131dcc384860b0e5937764a1827e9bb3090c0fb4dcf8096183421c4dcd8f760efc1bb4dc98bbe1d5a6e1c119022208aa6dfc725093d36ee3dd83bf06e52a7600c8a9c9b732c0c0a88b6e97c7300c60d8be3182d36be7728c109b43300ca718c169b330e8cab14d958d5a0b9c4d784030fc634f424f4d918002122a6c4c5350a5114e629485391611361633b8d758ec2188a54ec00f153935b670c87270c4525f677e897d2bc640826b2c4530cb1358e26d8cb49abf33fc27982489aab297c55e8a472d8e2aea6a5c48f0926139c9604d398b4e4ba267fc7e709de1b123b2c7650c4533e6280966497c31bc47d6496f92de0e346384bdd97c2169c5ee4cd98a7214dc8bd47298f9a1192392c7290e4a188a663c1d70f6d321645d859498df175ca4249e38fba0b9c4d7873f041238d2340c681093d27264f189c898cf1cfc3a0849e98c74074800846f201531560108186989f055c0ca4ae794d249c2535caeb15ce25ec5354c39855e288a618c0b101e930be3868dc1017530ae67d8e64983b00d4315929488eb11d47688c2b1d9511d660e914d08ea455260ecc1d185711cc23f8ec8983b11dc8a34bc1aac651fa43ac87522352ea6a28942696eb2dd478c4b7d9d4251fa5bac10301fe3b2a5a6c25b064e1c641b685ed0c452cae960848e95df329ca718cea954b0a1472b8d4304552a7600d8c5c94cb086c526c21303f128fe0f481dd045528ee3028dff0b8928e62eb843c946f061c115499f933e455a518c2b32649288e315925e9443182c1434a1d86c2535250cc7e32ac61b1250ac5df050d281ea90858d0c7634f2500c0e313ff04ec01549d193a231ba4fdc63f0a8a3daa4fcc9f902ae056c51f49f9949a054453249f186820d147ed49e79176164a091c215044e048a4f2c5010b1d278e05a8e1e93c32df45d049df87ea36a21e0c2df07820b924e8c34d1b092736a3791de939304fc11549c38cde0c2a4d4ca83153a0c04539499f869a3e024cac34d22c1264638c8322931f14042ca49819faa3d7c19b907c92ff487498b953292fb3bf41a68337222125c62a28d1c92df0e141ce8c84927f24fc56889e292db1b042d7ce2b0c7a16ba4b4c4ed2421258e0be814892bf137430849578b7233fa0dcc021037248842cb4953aa6248cc63e480990123b0479a48a387f605d4451494f8b62508c3d985f8929b15a42c28587093e201c26249498d7659324a1c06500c208aa49ec21b24b2475c35784d09277518c0be8522926f153ca56417f8ae205fc0b44933808a146a294c9330a523e942998f868a53149c2948f8c9267258c7d7492d95fe53541d09228925703cc95a492784660e4475d4917895612a43408592921b0bd4b4e48fd8456395c28d48e78a923dc2452c4870ae5224e3e1865301d21192028c0511751201e0288e3e8ff701449e3402380a2008a3e6c05118c51f2602888928f8b014467c47bf80a223f22f6c0510bd91ede0288cd88413014410447af80a237b23d1c0511b291e5602896aa8f0f01446fd477380a23592230c05108c11d5e0288e428eab014474440e580a20392302c0510c091c6602893888db30144a1646cd80a250e2365c05128911b1e0288d988d6f01449e4466580a24e2a301c05125211786028890c8bbf014480c45dd80a2249a2edc0511a9515e602892248a37014436344d780a2482224fc0510f9908ae028822a854b0de415282ab140110b60288dfb29250df602881d50d8d0cce0288e3f08c90b8e30b86d906ee5b8499242078c06127a092cd0f1592136c694411f8d963722028c2e31be201446c4813b023e049472c81f10e8e3762028c0511cd60d346d040519b42397c103833300a2389423e8d5e80a301447124207840e3894199c11f024a39643c682e30a9618fc38586d71be1081e72f842300a211ac6ee820680a3014472f82910666049472c8d391c9a14bc27f4333823e049472c8de51b11047e19981251cb2047c2a78e1106fa368208fc2e3024a39646d0842d023e36246f8966b1ae910b61a38e1086fb0d1c6c443339cd638441a48da085c70b8c19a8333066236bc0928e590bb617746c4811f0a9e19946b642e386fa38441718d888657003c9f342e3824a39646f28da1067239aa132c04524c5092e1258395071e2caa125cb010722300a114c04502c508962ce8b74843f118c32c42178c5600fc21642079b7638c20d3d2072981064e11c824a828b090438981ce824b166409281450f7e1edc1324145824a081c2cc8217043e17742f084212a8e080c0fc814b088e08ec0bb81a70326207443e88e10c4a50ec9b68d1109b62b2a092c2070452085c2ee85e107ae0cac1f986252a8e09043ed81451a160894205888111ca111c0bb8fe329c6598c03684d50249) (ReplayFast.packedGroup 6 0xae426a96cb1b8628ac0cd8c6513c1063e0c783a68b0f161c3d044b78bc6173c1ed84b7236e413c870906f05d257f23d0c0890aba15647348e63185d12de1ed94be831f1f8c0c7930105aa4b220c7c18f07460de425b46d98b4e330225ec23b165912de25b84bc8b132b3415c44bd824213cc27684d522420ae45158c6516c912de09084d5096d063e1d1837900da12f426a818f096e25844fa95e9137112de1eb94e2831f0de41d184bd0236044c26a87e30626063ca3f94fd09ea1a9c03683d70e86175c25b8e91165a3304af48c70896f02242cc83db1c621b640b4418f86f20e8c15984bd0d720c4c08d811309da1f8c3a1818f096e0ffc156822a896f020c04780c3043d063e37282d50d721a2408d811309da1354044808f00da0f5c0b782190446127c3e4874d1c8a196421f8c2b017612545e48dff0b120fd4718814b122626ec11d818f103222a49af95e70f4212dc66449bb96762cbc58587d30ee222ac59a491384821f6c442887d10f6207443188ed031e1dc459088db165112f604785e3173a1b0471193f322d259344b6867505aa244c12b84bd07aa05742b989bb139627544fe948b1409244e36082d5011e2e7433a86a90d4e59348b48123101a022404187e302b21a244b693f31c461f8c1eb85e30e8605742eb8f7124f60fd41219289122639442e296b70bc6581cb478ce90fa622142ce95a697331a7c5bdc7df09ea1afc3538f06892f16642108dcb07b510762f196072d1e1f4c24b95c304822e6c5bd8b95083a2e6281eccef192a55e45d84fa1978a34b4abc8c9e961302d41684539961214e48bb852887b7178c1ed4f41878e0b6a644cee519ee46e48738ef123763cb44879194981715543658c4695f32be42ae4b6598e230fc65c8ca714b632d2170c3f52d3a0b824f0d4e318922d944f049df8af2277a5c4cb9f17112d860a8963096b3173c2c2855892bb09741eb899d13422574a9c899a9633448410282de8ddf458c7fc87a522950f6e37789b2829f2d1459d8b2916b254dc1ed814e8ddf169c2d48bc6843f1a6434e8d3d0fc6127c3a187731e8239143b49423043d17beb6285e30bde510437780948bdf178c6058fa1167601ec65941978bde08ec2f588e1103a065c0ba8177191117be5ac8b4516c22c6430f8b2088231f4c20885ee9227244c7d5503784d64ada81ad5270fbe53f4a3a84f516fa178471a5033a27a44b400496eb08ee557c762446da26a44b48938fef08da25127b0cf6116191cd61748734a04f046c089822a9adb35b424f5025959a3b92811c69b0cb71f7c32d441f8fc613d220ac6eb082a107a4e8c14b13a133563ef86b90d361a5c32d482384721ede1f388228cb7030c80c41878106022472b822b0fc6368c3a18cfd0f7633540c387b70d96196c71847978fbe1e5a2eec2530f761c942ee50199a7a390c3bd849ea01b250c14142a19dda406c15090e0a0170a241d642af855e0a8c74d5009877e1e8a08ed1c9210a27c47ab40d184860974068811123a9034608e822b01a2395a571c1b115c5401e2c285c4a00b13cc50c4fff887e2cd27fec75d1e893fc651d928c9c231ef43cb4ae3843a03140d78e10881b553c20644098fb21022347c63115c61a3a7f5caff15193dd67ba87250cb13fa6a37851f1c31177e19385de906b1d4441a4fe18bae347200ec01d1b153f7e82791b520360a448bd4fc78faa1dc49b3943a9f87414c84e902b2132029c84d44b38966426a7e0cc1b182e16ac5b64fbd84ba07ec0fe80451cad3ee645d85909f473fe476782a922c5302e7d18c0a9f6f086405d8d429f6b147c1494fb1830a39941b388509f5f10046a1802b0456050c1bb4cd58cf233527d5c02b2a2e06d266ad51719aa315662a822a9f4b51dc2e54cd59176137a63bc0e11c0131266598cc918ee335430f8c489f47303c7d0c7d325d53e7e3f18e23002e18ec3a244738fc611ca2c3c55d0ab2077c2c385ca946f180c51b44739c4657dc00b42a5854a3a620aed60502ba459c239917c8f5f1ebc70286229f2f18ac32f84249deb00fc77a4d8d808e36327cac7270cb13e363118d658e4e3592713c5cb1c4e1712381c16f0e0630147f18b029f1730a46028c27160630843e895fa9f0f339c6768b3d194e3e060bb89749eff1ab454d4f7b9e124244843828d1c8240a204ac09518093de66768b3d19d6512c63c4bf5984e2c0c5fa944b18493dde1ff822a97b7097471a87929447166c5ed48d5853a192490192c68523010432482911445225647588d4814f19cc05384b3112a38f246ad5531a8623527bac4010c461c9438c96509edf1f8c3a187c71edd38961ff83c51c493dbe3f1874319fa1eec2304f6b9b163d865668eea9ea733ac6778bb10b5633ac97f8ca69e6b3f2c8528eab05523cd27a5cfcb214a0aa47554af999ba15620a7c14f15f13d163ef8792945753545158e849e6b3f2c8528eab2b2e426278cd0e308f242c2783ce3529093bf66418d1f18ae296c68648918842224276fc7df0d363972768cd35271a31a2765cb53164a066458e4ec996a234a4af38d2c9d8318ac31390b69d7702240418e2f0176352275ac03f1e613a9e71183729d431fcc1d34e8999ce33bc6538ced028a33aa4b7c96f29e9396608a8e589d031c941b94d559aaa2ae2735d41902d9392639283768d0f1a1c3114afd9f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e2a4cec46b1b223dea3c7c0530c921e3a4b6c4d520663de24b5ca8f211d258684780012065255e7518a8a92733b9c26748aba076446c847913d052e2e22415c38901291256014849517811b0ea3a8748892b125430fc6990fc600a4ab19521140e1b1438f8253135e13b414689a7133a26644d0861f13451256014900488e733b464a8cef033231e20cdcbf7186a30cc0cc8c00829f2f0c1f48d2a82472da459b8b270ea6048a065c0cb15ed048e3ea86c281972da49d18b5a80530e8c014869f127220ac014c0cb0746053c01483a7024611cc3f1825d06261d0ca3f86c10232490ca3d92c929fa2ed445580cd01aa51dc15c82dd14563724486819b03763b944bc8bb717061252239c14f074600a41d3812328ee0b5c15c9301145611cc71585b6824751dc04796e7022e38ac5ce8ceb0cea0572014c0cb05ca032c1d387e3074609741898743005237b409088ab0f4251dc0a786990d3a26243e48c671c8a33ac16d82b9159a09bc09183c71dca287c45acdb10ee33e0c7fb833721f5048e1688dab1dc900a61d180cb074e22ac3f1825d06261d0c3d09477029e0acc041808905b60b9495b82bf0cf61a2455386ef005233ac091811b02261ae44b080c30ee21f2449987c51c8a368c4288b8712f21b941d383790456319c2b5874d0aaa166445a8205166e2eac0a88ce0916b322c5b48ca517be0544ace4123a7e6048c394815c915713b4406402985ca1a7412e82430f5a00a40af813b004236946d4477185ca2a9ca3b8ad72a5a057426a8efc8ddf0ab458440cb874651dc0a780cb01aa0b4c16c930124865b9c58386c102320e9c15c8acd04a653f45da947507ae1f8ca3f84f50e8637244bc83f50d4e3f840cd81bb1dca2edc24acb4118f633cc62688910bb231da065c3a701960e8c3d09477029e1f8c24a94752d7251fc27a87430d4e3f8415c8a2b0b6f3b94675449587461f8c065812109da135489094511bda1e841eb9477029e0de434486990d3a0b544c493010572094c12d8a2b0626390c5348c65093e1b946d1874d030e25e46758b8f040a322c69a8c6914b634fa102c7d52a9e24220c3c3ed2b621da44ab85b902c247ba065d477029e01b4065896b138228f40ba896b07ae0de4ad189ea81970e9c1d182b3256e020c3d09477029e0de445a84d509da046c089818705be51fc06582050dde3bf467542059a5632f403683d7040a05bc3ea8fe3169d061e06187e307460c4c3a182b3029e020c45a84ed0236044c35c896107ea061c473814b05aa1a2426a86e5256e0f5ca3b8379093e331c3a68ebb0ada125421f88ab0ee2322c65285b71da122ae6628c45192631cc2db8e1a8ee33f1c3ea8b1511561dc24b0c69d06261f8c3d08dff0af254bc42886ef2a59061e0a783a3010622d408d83ed1c62030c35c86990226046c27687e306261d0ca3b849f0f921da42dc8186916b1f8c18987430dca1e841eb94770d824fcc4068159024645a44b6868905aa1ca493d815d1a062d0464b8caf0ea63f1a0a7c3a3029e1a7c45a8939adce0e9c489c69f12722dea45ac14f10571a7cb5c8b7b074d1ebe38388b528391bbe04483ff036e387a2c4c6ef1d9d07ee2f181fa892f3b942f185cb08423bb48bd9191183a46d2239c4f30922535415c441d99f615c20fdc5cb0842063e8da901b2322097c776414f874e063c1d1814f03f65b9c3f180d504ba0c4c3a1947f0d4e13d42eb83db0bc6173c4dc8eec83f7053c06980cd01aa0e8c3f1818f04ba0c4c3a185e306f21a7416b81fb0572096c5158327144e107493b952b08e61c2c2e584f3022204646d9851b181510760a7869907460de40c781fb057228ac8c6924104ba0c4c06980cd144e096c19382d726021a2406a96c50fc61d0c372819709aa13cc35c87c918ce39143a682751226125c6cb4197a31a1a2412e85e327e64f14248896d08e61bdc36a85cf07b6165c0cb41fb85ae4c0434c868901a6033406a80bd0fc6097418987430bc6023c0418117022a043c553870d101a2e749f984731056392c59992410dee3eac7308497032f1074b5b414f831e0b941d187a10fc6063c12e83130e86178c34c869d029e04846f691211312135427687c918ce1c2c3a681fb266a37fc4b085cb0842065c2c487ae832f063c1d196c50d121f8c12e83130e861b942088379032e26e68da80f70572406c515825f232125861218ba90a9e4a320fdc14f13120e8c3f1818f04ba0c4c3a18ded18ce1a7409087c90e16514434c876903f61f8c12e83130e8604846f687c91c8a13543d082b9145609bc6d480111b663b9481e4913882226e462441fb848616e40fd414f8d3a0e8c3d0818f04ba0c4c3f182b30106022455382db122613b4089811b0d72053c1ff82cd0af20ab41158c2b0cb1053e0c783a305b60acc04187a1154e244c27686950d72046c08984d5256e01b434e86990d121f8c12e83130e861b941bc8da9004202d401496c512c228bc7228659018635b4115874d0ed205bc2b585910b3217ac20888e123fe053a4dccb9f1d2125860618a3680533ef4014942692270b6c3d087e304ba0c4c3a185e3101a4fcc091916908e61ca434a86f70daa05742cb85c504060f6c7ef47a189e64d2a0c7c18f074d1a1e6b48686831f063c169930107460b6492180d5017a0f5c1bc87e30d8251fc4b496e729fa) (ReplayFast.packedGroup 6 0x11b431f87ff07de0b341f68979112210cc01587fd131d22465e5897c8fff1944014800906f21e8436084d5160e51d48908377159a0b941eb82df08da18fc306903705a2004401080e32b62058c4be4651960e1b04004802928ea44841bb82df0d2a0b941eb87a1159a09cc1d0945109aa2ed4b5c8379206e03dc3ff801111220b441f783ed12f225ac21a8651131f07ec6918d2b1a522f0c65e87510b4a1bac3e88d8692d73bac1584891805200241bc83a10f4251d458386c109aa44841bb8acd05ca0f5c16f87ff080217841678d4f07ea2244477ca1f12f92246027816119111ffe21c846d9dca2bba158cee51d11002601480090d321a7423680d3019a0b64158825d1c8a1c941398e5488db00a400487ff011240dca9382b704e6391415880e30d3a1a6439287a1154e020c34f828911de59347539289239a1b5c44885b316c62b3438d846c91df00a400487ff0112549c15b82731c8a0ac4071869d0d321c9420084ed0d761ae43e4849f0e3223bcb708fb705aa0ca23ffc69d0d32599c090912113121c9435d8e8106ea09cc5a6400980125b9c3ff48adac7239523ffc0090052034c06696671a86100436082bb28ea370c138837308e3050c6cb4085a25a3b1402a8470801300a452882bd248603dc58382df0d2a0214a5c871b001119462cb853f131d162e1c9839116b9100e16f8695010b1c6c14a40298052100c15e80848807100c34f96e7010a020c201869f24861f7c328802923ba162c14492c90d7e25ac71b867510aa40a484890871e122b94720458ba77a100a238d13f224e3b147f7912d0c6611c43ff4295852a162c89f4891a3be22b2201c0850052100c44896e705792246201808524862c1c328802911220aec8ee8acd121f3b14896913f1e2e44f4487908e9123100c36094fd010a00a432880890236044c44893010d5a0b2462e89c909ae477421d42ad9c5e0ab41fa496da6be2cb24b5d55f14420ada4aececb16a122463288029010a100c92186c109aa477415b94d5206637c2201c0850052549c34e889108064c0435692f101ce0b246cf82bd011231744ae86bb02361f243e284d712f92576448930105ae021432880290d3a0af43d091dd29722582448c69d010a00a4a93865112ba035406682b7057a535404794b9022e1c348c693f31af639843fe815d1122477489d495d810a00a415e80850ca247744ae869d0f4252e4292808500520a2415b94d52dd63fbc27f912692c33c5c893913d211e44d401d847919d62cf46778ced2d8e2f424aec65100521c1c8ee89399ade4502461c69f206919460148085092b549c1899520810b021424a8388849f25744d34085810a1a7c3ef8029277a4b2435f94fd0ca2093c06a80d32dce046408889570a3636e47be478f984a538c602424f810a1a7cb5c87df25921afc32889690ed600a407b893912ae44f43c7903b001244fc34a824f0c9235a431391310d92105c33788c29273021434f80290fbe1afc9de9243259219d449c83d712c21354612903329c6300a4b0c65112d524e634f82e49057050c11547359f82305c7488c028d8724e45c3461f997e1bac66043cfaa224e5c9174295a24e3c5c89f91310c6200ec14a4383965a0e0c58e431d81861dca0cdc4211d21021618e83cf0336021406a802910550f3e01487e30d860f3c12e80290b910f3e0cd831d010a00a407b82d9268a0b4c92182a5079e0e24608878f23ca40ca1e7c31d00520b645e0408581aa4bc401480f72dce045ca4a82d905ae4fcc12e83cf051a0f4c0a18d97010a017c715861f07121cd4b7289608c3f097471187e30e8a49dc7cf431d8c3e0b940cd83ed0c3e51d418e80292a4220aa0a7c14f1979187e4b6861f071125b630f831d02421aec4c4819b07fe25b46fd8029108b211488d496d8c3e0c74014819b07da20ae152882a8c3f0c7409084f30c3d25865b68c1b07d2300a18ec19b00520c744b094752a420e224b0c38900524bc4a4a828d0b9226641bd899a863b066c978949500520a3424a831d05ca0fb4415431d892a00a40cd83ff12c20b6c18e811b02261ae435d8dfb1c4a0ca218ec19b12c20b6c166825d00524bc4a4a828d27e645a41e8831d154e03dc4b689b8863b388c34e92f1292a00a4042808b00560c747228d690cb236344ce49618052066c9789495051a268c27989611821268e0cd83ed00524bc4a4a828d13462a9c4dccbe31c7e44d24d1c19b00524bc4a4a846b133a1214455cf17225a423c89e8fef0c8e37a232ac7e31a7a15e22e4c699140d066e01480f7092a195406a89a307ea0e24152819b11562e247f6911f1d7a18b412f911723ca40e42e4847f29c51e3e847913d1d8a41843c7903a9347195406a8495005203dcb7382d905ae4c04a4a828d17120e2439ad05f2072421439a8001222d26861f38c288cab1954014812109aa12541c480f7054a22ac4758b9f12db06fc4d14655805212541c486550d821354921806d05ca268414691e512d926861eb88eb8712066ca7188ab981a2fc45fd8199181d1956014865507ea1a7424a88ab2536185c1908705065119560df802901ee26844d1828d292a3dfc94d88eb26024c9c30b8655008a0b5435d8ae3284d268e78b913d1fde18b4ac349a180da125401484f3010a388cb269289264e09fc071828d1b520f5c4ce84850ae6)) (q (ReplayFast.packedGroup 6 0x50c6cb8277023a021416e411d82860f146c98b08810b097c05a96e701120a9406a80d324c600a492180cd04ae350ca3a8375159a10043608dc30286002407b83bd2ad248741fa9555037a183c3ef812908720214149811c84bf087c2798089016a097c014947522420dd4566800905610e7e16f83bb05c90ac6525890e84bf00a400480b50112087c279947504ae03dc12f805d2886100a12fd5531caa011c201421f816a1b0208ecc2d180e0e7458240e584fa365a05ac02908021a6408e87e301ca033412b80d31a861a74392821f016a047210fc6b91b862d5424f411d8052100407280cd04ae034c6a1869d0d321c9400483ad06ea047406a869f054a0ab208ec257022a043c02e84710455039607284ed0d562e7400480e5231a13b4090800100be593434e802904ae1a64392869f075a1c3c1ba8aff0cae4bb41648e4505aa25cc022811c81cb095c34c821f140e03920dcc27902d9039eaa98da881cb097c10f869d0052095c34c87250d3e002420080e509e61aec35c8719093e39143ff80e722420dd413c81b881cf2b7416d83c70f45039612f821f0d3a00a412b86990e4a0024b26812106ea222c02e82db01ca022c71d82b11bce039c13c831b11190ac699282d10c2e5362156ca4b0129039612f80090d3a048401482570d321c9410f964d06ea039434f870f0b5e2b745668229055a4bc490e8325052625844d5815d0b16329a156cacd264a190c158839f2dca0ab2158ca4b2dca2f8a072c2570052100415891692c9a0484944942701ca011450042b18d3a00a412b86990e4a1a7c20086bb0d721c6424f8ae3284e3d046a3425f843e1a7401482570d321c94004840105aa4c0412f812128a244844c482a509e61aec1ba8719093e2bfc6dd80090d321a7c60883f51dca061c991425f85aa4c0410f869d0052095c34c87250012097c279964d06ea4c9432182b0888b347c65e95fb169d0ac62358a4b055b44f478b908f1bd23fba12fc0092aa6545c10f869d0052095c34c8725112a011455382d526021a7c200825f07ea0c641df8d69093e252435d8feb12c20574125425f95ba0fb490e83250c2e1b7c4d593252a1617147298374843f00a4044869d04ae1a64392821f09e6005c36b8618843f087c01480890fc60d8495b869d0d321a7c200825f13121c643aa87ff03733d0490e8769037236a212fc7e304ae0024014955305b636a41e383191ad21d5210fc02901121a7434f8257043e13cc00b812106320c6c04583f51b824a2210fc02901121f8c1b183610d3e095c200825f13121d541df90090036087a12fc0890fc60024014840115ba097c35c90090ea9097e04480b58fc61a7412b80170d8a1b5ca424089875a002601480090742022405a825d04be13b45b182ad160e5a3406980cd1a861a64a68872506ee5b841398271278a39142808d970a32164c4b1953b0dc50ab612e82ad160d097e014808901a6033405a825d1a86002412f808f09e6490cb468e230d320ab41bb82731c8a124457e92c084bf11843ef802900120e84222808905625b9c81b840104bd1186014844501120ac4b7380d3019a02d412e8d4301aa40dc20080f70d8251d46e1837704e22b346cb88bb05ba06cc0fd8b091b9e16da222c2b10052002404483a123a25b9c15c42b18052022406980cd016a09746a180d500120a2407b869f0d321a746bd8e2b0e4a0ab47b596e106ee09cc138931b1c8a365c7728ceb092e14040da42ad8d3a1a6439280cd01a60e848e882b9022a043c0418fae816b022416c8b070012022416c96e7248600a41d09037080202d43ef82ad04bf3dac92180f7176a1afc2308031217e3f54871825f1d610ab604482d92dce1ff205ac0290112035416c96e705a60fd45da82b911be094c1388d96811300a400483a106f210043d080b50d3e1a6434e82b100da0acc55382ad04ba1c940448d8b103e0ddc26a84ed0d761ae40b78e651bf63a244998c6306920cc48884089855a09741588029206e02d434c800905b61bbc3d08aa70112020c34f83a108020d8c71d9027243a477c90f8b632a5a057474442ad8f4202d41588aa701120024159869f0d1200a41d08379206e0f5c16a82ad09da111440f926304ae1c3c2c384b70ca10ab605a869f07ae0ac40448083001201b4344802907420de420082ad103e135435d86b90236044c6fd86511266538c4be816f13b623f240fd64d1c465b82156c02908020ac40048363016a1a7c12b82ad204e0e8438782d507ae1e8455382b300da1a241bc80f7159e1944b0395f92d1e11b42d388850b3221f440e8195029637642ae89b28ca32d3c65e8d2b104634a2158c02900120e8432882b08fff545ca978021244110ce40f898c856302d409086bb005200241d0869f080226246fd84ed0d3a1e847b582b9159a23bc15840b58f4200a400483a106f20a2420080f72d721b04a3a8b0709aa10cc03682b30106022408d811305be0b947d780b507ae0274115816f06c6061473287ff297218fc44889339d92207c4998b4f12ea32f2499d4e312d92246360811302360fcc499897c8fff28a47c38e1718c600e46fb4433805200241d0865108651ff601496d5001119468e882b888db52fc6f54433a2421b0426a8b07176a51d4b5c87a1005200241d0837901ee0ddc1728271159a0f5c16f86950ca2) (q (ReplayFast.packedGroup 6 0x1aec34e85dd0d0e2644573897c8d0f1aec24f869f0d763bac1d683d704b61a1c52594df1f151a1e57382a1119e2be45018cc28cab009402283ad1159194610881f4846b0fac11a45638d4a158a2f7ca110f1111c611984708bd328445f645df84ba1eb22eec7b30bb917563548c6e8b5f0e5c62742e38dc20b8a2c0c5410b0112863ec84a08b1716e47934587860a1fc2298d4831cd914ae3068d708a3328446cf4507942224a2279c04128b513b62448aa6836b1d7c0da44e1811a021c04780050055133e34d86970012001431144b784b6177a259c22f1c01125e39e8c6488e3175429844618ce22402201c2391b8d0f8e2708eea87970f842f443c587c624721c1c3e310e50c0e14e8e068603095c71d42e184ba383a150cf551f920d3484a4291a1c63f548588291205909de54f8d631979093eae78c24848730141c88b02843f292c847402383d2077401140178d3a00240028e451ad21962000c6c10d3a1a640048099000a00043f180170d8a185c3558f7f18de35746c694b709c236620fdd0bf20aa434486480a7205900061d6800083a332fc66086e9196d000600480250002011c048805900ba05b47118009000a395450c83890376423a000c00901322864525848b0002423a0ddcbe7132d066e91482792c35065e07a822a830f033c0154181a2f645fc29b8f8882533f3c7e88fb31fa6029c7df41219eb23f3419b907681cf0024002868681cb2e7c26740e3808605ec04840d39ebe3f541a690e6812f2a2404b40d18ab215742dc8522816b002404c4097980e29dc1828bea811726a41818307187902261838ca6801351dc0044085913a0e0a014c22f03a10026045869f248602243f1808b0d3e25a40148721080217840428009176a4b2435f86a917b659441f78379012e02d406980cd01a2094c5bd40d186ee27b41278d42816b0224045869f2d722dea04bd53504c6025a045c02901121c843f18085001202d406884f31b1e1b14354808b268a0484654825d06ee31bc57f8bb8811702243f180d109e61b1405a80290e4202140049535011606047bf80cd05b20454087825d1f5d034605a802901121c840428009080203dc073819709aa13b435c80d101aa034c06682d91c560ac412e83791a860ddc6e18acd01c603945cf8ee5025103961e28ee50e69038e01480890e42021406680d305b209746a183770d3a1a640d980e50ca9034604487e3005202d40cb86b90eaa039c34c872108024484a288aa30336185c0dd818701ce06ecad880e3048600a40448721010a44841bb819b04f209f405a81970d721f8c2008ba901a236a47f8854f0e85061e0c38e0d0e8506ee01480890e420214073912106ee065c2768acd10ba0de43f180b50d721d543a684d5001203dc0fd821f0376309210fc08900521c843f180b5010a039c890885d06f203dc004819709aa13b435c87550e9a0ddc566819b04f207ec67583f51bfe3e9404a89ef054237941808b8483f71a2410f827703f61b0a13bcecd29c617ba10fc3f503f737fc0fd41bb829e0f120cdc1970052022439080e722422a8c3f181bb0169065e07380b50d3200a40448721010a1f8c00485af27e61b149a292d902424f1465486ab07a20354920885d06ee141c1bc85b70e8631940cb40e7816a00a40448721010a1f8c00484012a6a58640c084ed0d721d540cd827705c2185c0738fb1204d039ea9a961915c60f0c10f80e685c300a40048085011202d456a87212a6a58640c087e3037710040dd8e4484ef00a40048085011202d456a87212a6a58640c081130fc61a7420092b704f222340ddc7c90e85066e0148d4d0111060601480890e421f8c04280090d8a59347bf8376816b00a40448721010a1f8c00489690d82490c5da92c90d7e1aa4353965103360864110818102fa0d9c0dd91212b62286c05a8d96837708641bc81172aa65ad41eb806d00fe1c0a0cdc7212ca2135420080f715460ddc5668a9b144a006403095b10656066c6e1874318ca51ec2eb82e105ba2c240dd827685c3173c16983f51fd209de0fd85b6833759141bc82e128a20f441eb87431fc2175c2e7859504ee066c2db43c59e663cd21b7d09909664272044c089019a034c042800900520dbc34c869d05b209746a183ad04bd0dce66085ab17450dbe04480cd01a60214004802928ea0eb4158c3732c72350a094d48d196502d6b51825c811304a434c8029016a4484042869d0112097a14ad5e51ddd097e740825306dd04a604280b5224200a4a3a808906e504462cb85950a7e173a05ac085001200a408880b482333fdc78d915d1bd2428205ac085001200a408c80b50d3e1a6434e86bb0d722b543929535012e0114094421f87960b6a094c4011bf625f205ac029010a0464276800928ea0b7ca9a8695288602d2088c4f302210466014808500120446b2683ad1d4d02d607b8a4b075a0a52042c21f04be02d404287e30052100408880cd04ae034c6a18119045604a40a182b08777345c5a48bbd12f6346a158c7212aaa1d0a13bcb2d194e2d845d1425f816a02143f186bf2592097c12b82e5073e2c641218b7b07e9097e10f84f3010a1f8c05a800925921afc3539553037b0b7c1cf82d082530ef41e282dc823b14ac6c49178810b02d458380290012022405a947504be033412b80d31a8610043608dc306ea) (ReplayFast.packedGroup 6 0x1d3c52e408b8576022a3b7d1290ede3afa4d0c9a118092756252802a93a308847db49cb816608aa4e4d4372a562f224d2c6590af1268e0af81d5100e00aa288c5111da508962d582248ec72d1c59a8b0e811751d45da89a3011600243b189d315fe3b9412589a48ec751d4a9086c109aa268c04589c925921f7c5258e99227a3b14893847d1b420f5c9b9876293932bfc772824b001226924e0d13d1d8a11f4893408ba8ea548452589a30012423c89e8ec5227e40ec893862708fa0c0c173808a934751d4a908a4b08d6268a380c6f90e02188a4ddc24913731e5406c49a5a11e022e04589a4932f494c4cb49ab967a31e4653892f19d91c0e356870293530b3c31149a797fe2dbc6149579184926965f28a7293470a944cc499f9c32172a4cec6ad0a61266e285855881fb03f48e74999a24e25147f749978b6249ba140c63d0501263eab18cfe908b13bc24946838d061da23f6c4ef0fd90cfe19f88449313002427b49479cf2251c846497bac9e25ec77784791dad25ee23f847b22f925ce9bf862286e31c941b8496b886200aa4a4c63f0503152c21a4183971609fc57f82810306381219fcddf1fee0cfc810482590560c92410c8210b4e288a404c3d907ce328219bcf8920020cdc87f4741a21a3e9c19b901a8ca31d043b986508ff734246878b4714c632d23c1ccef194e0fa45d847639836300c1ee8bfc87c3324c1f08cde8ebf0d2462046cf933e3fd2238c17708e11a3e80b86cf1fcd1a1665b83e71a3519560ad815715e919463b48c668c9f0d8c1de822a8a5b1d8c327875e89832a4c40441df83be33041f58ba283bf0f9441241a78f061dec6df409784321942048c1eb03be08aa000c0010169009645d85968003002400040238e423eba000c1a70086024432a8001294a25240d380250086036432a8001294a024402d805912da25ac296868f0b1a5b446d8911b1fee0d047c14001804a069c02180d90002526c3fd40018746069c012804301b219540008489017a4a1c011809100be016c63280590d1e25ac397846b0e420ddc260851f0d0a25ccaaa86d72606025c00b8f3d145201fc95696271e5525ce30c86548d0b25ac32a8721034e010c048805b06ee017c63280250d1e000424480d9017a4a1c01184c10a3e01644b980d32aaa06bc7908685128113062aa855d188e25fc90e8767098125ce05e928712db079c0ed822a92d7069c021805d12d3002404849618c164b32415c13f105525260bd87fb808607540f087fa86773d5c854833b20e91b1e26b81688a73094c1b388fc8a53030c363411d8a7214a429b811c8aff1f942bf493984f22142499c62d29ed0a8e15184fe915b19f4253489d82d2030c26b48239eb6227486344c1a936208c26084a88b0715642ae8de30b06556a0a1c143027e3ddc19042a1915a0a82494c5cb188d207e5bf881e923b3f2c27f9096921f1c1c873488b911640421cacb3f02a22eca1c7c395071e2cb2480cfc91eaa0cdc83946819cce157233ec67d0d0123be361897c919f2a5c2c18bf88e6b1cd401f803b1ded22b64f88f3106863d9a44ec34d1f9d225631694d28fff1ffc7ec48918dfa1632446c13d0451222e4a2916e908f04ec4234887873e0c9233fc6830cfe319a439c7550745208ea4d8c66903f05444d247ff9ec60d3487846878e821a1a0a3c9d1028d1eb602087ac8387454c79281c31f391e8675787a08ec7273c73844a9ac8a12ac254876318cd1ff694b82928fe300ec77a47ad807200f477c47a19ce635cc8ef4085810a2a1a3c4d0e7216214cc870475f8fba406239ec80109a11cd678680371eb111be88b911f08de4452381d4251bcd1bbe93784b68bd309e42f446df996e34645a48f811a251a3e009929e8bd30bcc2f4466f8cde1a3a361c5251f69069e0048001034e51d404c848908d6001436187e3083e1d249648a3103760a42361c009013219560008a4b075a1224146c46b1fde449c84794df1289069e00480990002069c244848708d6009400286bb0cf60b5434e8df5051a281c7218d3d0f92005c8d9865507451ade3ea8a168cab002400282d51bea19ec34e86bb1c861f247228643140e1ae469e80170e5e1a7c32f82791c1a149432a469b87ce081232ac1bb02423e5c7b18fd9066e41fa146c1a70012009416a8df50d3e000435c86bb1bf6069c16a83ad00120264000848709de122435d86b9004a37d432a84d500da1a6c1468bf48d37017494d80910c2e004c19183288cab1a7434f867b001200147758725093e195400b871906e1195600480050e4a195402e809100262be452589388cab46cc32a465f86c21c6400b45ddade600dc78041a785be177400480050d32281c0d383a2884b18ac32f842a834f002400085dd0132001434c8a070fc61a7472182db1a7a1ae401284e72a2e1a7c3978489090e11ac20087550f92383472280170a4a190c13c827d23660d841b380f50d3608ac6af83ed24de15dc0dd812110a610947cb88872196069c82c469b95c60f0a343c73f0bda175a2eec5dd246a002404c800109de121c26a800500da0b7c34c86bb0d721a74343828d1eea2fd2343c69d00021ae435d869900120264243800507521004392849f002e1b7c36983770432084435b897c8bbb002404c80010912121c036825b2366525c7bf805d0122004c16d82df0d32)))) (q (q (ReplayFast.packedGroup 6 0x46d4776901b0f4a464210ec21d06f9001e14b8006939305ec57e49398d2a272235ac6b5127127fe3d88bde8e4f1c9c57547818d66288a33bc6770f0114462dc8510883f186c20f452b942214aa12bc25713fd2f8e004800488db1c6c2364b598eb62d62552c25315491c263d9870880a30ffc028493f88d624fa5a6c25716990df6107837c882b0e4c20a419b83362c325efc7bd20112f6e3ee8bda979b3b7c360482187ce3f1a0d4c3850351166e2cd8cb6851b00d41464335979a208419a4b2b96560aea5eec50b1f192f666c29436944308641108a20838b05840af802a838707140e14105820a040c73f49cb8566124a358c4e10571137e26f89cb1a810bee35882fa8bb7096c19385da8f374a9c3cd46798f6619e25ebc48b0926017c8c0475f8ebe26ca4cacd47065120063928623100209cc227865887a736141e9449da40e1272035c27500d50cb61968e968697450488d834b1ef90f8e1f18eeb143a007209ac995026a585c79f4aeb88a615b2536ce2902c529565368aad14aa264c5754bd197a23e6a5e9cf3f1f523a2c3d28f9097a30d1c808451d8a3a2e8a5e4c63d143e2bda0d6c44f0d66133205dc1ad017526567c189951fed2ee61a68e94976f121459045379ebe439c29b90e093d727ac3c14bb389da0ae25d5ca5d100221320e3ccf11c7907160e381c482033acc0808f1093cb120c77548bb93ca164413e88ba97531c940b44b9f84da379a5cdcacd23862c1a5cac72302fd2e3e873907d06723f52582cde7050d0dbe1b78b049717078c0eb860297130caca024a4f8026563a31bc637149d2ca609b815f164d2c8e7e784ff215500fe5948b232c4e00fc80043bd85aa0ef41fa42fd85f20bf416b8ad6970f2974268430184520fd409c81371b9a0f5209dc08d010e478c132813b1a8e138418080cf05b52e1685a84ff1fb12e0e16d8b75017204ec2704b758f420b6a38ac71502ea484a5b4c3ff063d0bde16482f6959f017c24384c492ab2b3c4ac8b6320023c748be895520cd2d8e5af80c720392d8678c90d096bf031c7dd8e0b1f8928f651e901096bb00146a980cf13450f0e1fa83ff07852d56a6882da964f0e9c93196e095fb001471488c0811f023c0004a8b8566000253dc05f199529e66a38d8a94af27d4a6a43c384560f0c24f447b818617b223cca8b08f211ec77949f5a5da27d2077cc6101de03cc23149f595fa2b343059576875736fc1d549f181962c9c80d49a383c2268a112ca4114fe29ec52b8a791e72054411287d307d650321edc9f513e1032e2e7809b0e0e0f6c4d98b552ada032a1decd85077a0c641ea41c986322be20e3c1c703923bea59dcb5f0ab929366df83a6927b134449e8a4c951f0f8c1d34a6ba13a43641a48fd2917322e48ef49c79f3a2cdc4fc42f7938e0bda529ca6b14a529de5478b3b1db2251474e43cb94de29dc53f83cb14f52d565ee85a90b5a351259fc69505b52cee07f8f031e5e0a8c78f44298852348259bd0d31e4a03fc77447378fae1cda599d0bf21c61e947584b2f89fe5b0a593cfa7069a46da31ac7e51c8500fe31a803f164d2ca65918b2720020d348bf4b2789fe10ac80790511f892c8e79f84ff1f1124ee30b95331275149e5e990db0a4e42c2543ca8729a92c8615c83a129a92c6606780d700552c5685884ff1fa92c4e1b095069617354c09b81391b852c1e98d921f29a92c167e590a51d564264427805529b9065e4a18367032d2bf69768acd0a0e2f5c17b4af9a932286a549c26b05712a3e5478a9295ef170c7434aef850e0e841414ae78e1e2b966a78add9c920e9a56bc21b042607d23abc2b907421d5a56ac2b907592a8ea718caa877b08641de8376953733dc8734a939fae25148594a8f9fae43a41548eb282d326c40b48d4302760dda1e4d52b293212b2062c36306ca0f24062822a95173b7423f918495132c8c1ec83e716512a1e72d92c094cf25fc1bb4a5d81da3aa252dcba307be323a51ec4ff22dd28de1ec8b94945f20045114a2ba2e213fc8094a2989a203b46a04a25994e0f945d84a2388b23e520f2c6790ae107660f281d9045526c600894b08f031e0436e89b0944302ec67d43818c920e022cdccbd0b3632ea1e4c22b0792209250dcd4306ed18de31a86370c5a4612377c6ef0505285e7d18ff909fe45123afcb6f0b5a30a22d0cc3b199e0f6465143e187c20f9c1ec8ca48a2b06c42c8433597be16845ec43318ebe0cc419a85148663444419890208ebf458487d83391fed19e63dd87c30f8e35b226fc67909bd050e0a183228d9f1f34311452d8d9e1d7c80a834b1e75125e24585ed0e8618ec24b852d148659d24d4c7831ea525ce0f481dd0f7d20a600484f789ee1b023f7c7ef14ce45ac23b91848b2f14042cb44f7a72213da1a2c4dd18490cbe1ed88291a550cb61968345065e3da2196cf85065a43f2332c665135225ca502d087128a3f22500c80704560ccc076802a93fb201c11580b1005527d65ba8103020a39ea4f8cf0b213a040475549eb829e13743a749738cca25ca4f0c13b0f451dbe91b8f168c03374c67f45ff8ede17fc30049c1801206ea4abcaaf194e0c14625428d88fa30e2045c28d001200142e4808a881b1f542064683878e1a0a146c28d0576292a146c9c1051a0aec4ab8c108f4302e43d049db94e2538c53d474f9626) (q (ReplayFast.packedGroup 6 0xfc01191f5030e1c1c6d187e30da60ffc5eb4187800a00fc34c802323ea239c344854f17ae1aec35c84e7067e061c39f85d70e4e070c0b0851507460004a4d86510eaa352c2478af916ba3d020e1c72723ea2f5c27784d50a9e14942358d530002526c6a589ed18ce0f6c000849914ee08920c3c3ab2839008e34c803f0c76001401187071b463dc452181ff0fc61b4c36b8d95030e114c3628d5d0d5636640d9d21f2a79061e521932515fe114c2484023800a00fc34c81b3075a1f8c31d86f71cba139c39f85d515c6175c000949b0746319c0c380171aca0bf42418457004607f466b85551af6299a011c3a3000a1a6437b873f0b721da40e180cf03d2035c07a802283870b6c04b83c706ed061e32b836104fa123c2a2854b0862258c0c381fc83671a6401f863b000a06cc3838da31ee207fc36b81c309de33fc2fd889f1aba0e8c355821125820dda0e1c0010366173c01f8da30dae1b4c38387e30c763dc422986c51aba124c3558b8d279a27b45ba824f0b1e070a229cda30da61c1c3f183ff8d7221ca0d9c005036633fc2ea83ac8367000434c83ad0fc6001401f863b0dee3974273833f0baa175c39f83ff090615142a5843110a259041d186b506c209f445d82490dde52640d943ff875a1f8c00285d5007e1cfca4d849f0d3218ec37b8e5d09ce0cfc26a85d7091e195c22989ed07460ffc2aa897f12761d9c072877087ff172c1edc767134d0eae369863b0d761ae41d5434996663f52191c13b064506ce1ff8005032e352c13e81b312d50cfe9208b3e807f1a7c01f432d89de33fc6e984908653161c9714323836e063a12fcdef011504ee09d90e0816f164c4f3858f016e1144255420f85a22c240588c54836f1b9c563413b9dda03fc79441198186393201fc03f17a20eb419f40d18572096c19382bd07b60e9a065c49f0cb21402035c273002d00fe09a80cb007e10c42a3854d00d63a94068834b0231034601f80cb0a9a01ac75285470862034408cd3f31c461a74002832b0de6058c931824913ce350470e86e30d8a39143dc81ad09ae03d4137942f002d034601f80cb0a9a01ac75293f31c46151c0a5846b02be3b4c8ec91d50ae2034424284e1256a54bc0db833f06f20acc09d820f023245743249040841f202413b413b94d6454410791ad0692404a068c0cb007e151c0358e230a9a47642b893f30d321a745e8800509220af415c83a723a24b04371880080d7032c01f843117a2139c244848300d6354c5e880cb007e10c427784e70912120c03582490de60cac5d982db1bea2bac28d406b8d721aec0358513176501ae0af854d0d3a00148ec91d501a224e40d78665036e01ac01540d18a9a476434c869d000a1d3c15d825b064e278412f91dd21f100fe0658005007e122c09d83230d3a2f44065813b2d2a1564068803f0926021c2458dd319fe1b1473184e11fba4874260413b81a200fc249808d010e4fcc711848b01961a745e880050de6058c4649263027204dc5948e1d0dc60f44b708cff1c8a03948ee873d089e049488c40d1807e122c065869d17a2001406896950ab216e409d83239336115209dd5330981034601f8493010e4fcc711848b01961a6434e8005038a033c0688453089a396c76a8e452a5e142c5b386e3044206dc9fe40d18196001401f8493010e07142458493010e033c16d80b90162138c234861702760cc201fc03f09de1ae435d80cb0d321a745e8800501a25a542ac85cb1cc616142878dbf06460e9c6b980e50659034627384ef000a1bcc25580d1091e1b7472d95aa81a302341148b3b1cc204dc2e587bb0ece06d45938994807f139c35c86bb0512032c34c869d17a211ac0028329017a0b5c06b80cf1af60d2cb4a92871c9a391401f867908a6289a01fc0bd250e39340f485b90ab218dc292842d01a2088400d897305ce00fa1a5c0cf02be144c358432981961a6434e80050652025c1a58679133615cc22ac4531c890d2e34c84e701961a745e883292d2a16e404b85590d721aec002953308aa021c04685df042a3934722834b0566518c1d3434b812e097c8ee834a88ab352c56e8b2a8653032c5e8815f08aa121c27086b90d761a6434e800506521d3e1d384010e4a197c1984329856e0b6c12d82cd064e27841944455819605840af86b90d321a745e88005091e1b7472d845308aa0e9c58282ba8dbb352c15c451382be176a210d5dd060a09da1edcd9b1375053e08083db01ca053ca378420885325e43a78a5308521edc55483732b2910a652a8ade880b52fc5228aab2d162ab2082c0d7019e395c015851312c5040659b810502010f8654f8a491592486c565420f87c22a24312840507ce10a2065cbd1067e0eb419f8bd1000a032c04682b30d3a1a641d38ba90269032e34e800517a20cfc36e8493087a004415c8db5279a4fcc1d391d1152636a41e8820f035e17ec2e780cb1bf227e47d346dd8d761ae436e808d0566121c34c869d074e10043928ba90cbe130236ec69d05721b749e6843d00220e9c15c86b90d761a6434e8273152636fc6c28da88dbb096c19386b90d761a6434e848f1a96195c6b68e450dba54125e8c00515fb1a7434c8cd0866b1b7472241c383860cd44e34aeb85e630c22d9c69d0d3234f42d94a2397a2454243ac4ab00425b4239ec1df10e90df6227873c852f) (ReplayFast.packedGroup 6 0x1a7416c83d708d600140818485002e1b2458b8123025a2b9c17183770aae0c3c18d814b038a078c47e8a5d0166002c09282770c52102c0fd887d0842218c0db840506a62ba2005d1a7231646a4791906d202246948cd86470ce618b4005412d84422744268952e82470fd458b83a708020de41eb8689000a16640f881eb0a7e04b437183630636137c0488a5d096a049413b8629297e07ec09184211f022b0a081ccff02061c3c90e855300460fd42dc8e268207008c1fa818f007e1b143e78cff05aa0404159808d074e388c292828905b211ac00296e102de27446a182231ca6089411381b703a62c540818b631e39089e5158b1522f62d7c8da4225829614941eb8689094a074c09282770c52100c3db8b52844700fc01182d9031e0fd429282890d1211ac2cc81f107c22c5419b84ff1ab5074e1448a3c82030e9c01f818f06f2001415c827106c209cc72291130922180401182d905aa1a240e983ed1c3210a42e584990201074e0118e2327e60b641fa8b170926074c2a8812d0e8237e40db41d38dc619a44be418f807e1a6434e802305b20b5400284e70d761ae41d384010e4a063c04682b3090e032c32f952f13a25b820c7c0050d761a7434c86b90046063c1d38dbf080237ec27384ef007e0b6454982b906c22a1c139850103a60c8c0db8b8f042a03fc7788eb906723a6a10acf2d1e260ce478041d383e225f20c7c6b90d7613bc01f86990d3a008c16a8005074e0fd420087251b7e1d9c6fd8579077e172c1398d6512762ecc15c83010ab504ee2928e23051211ac3548659285e113c0698a3d0842255205bc13b031d00fe00081d3007e0a9405b8699000a281c01183ed0d321a7c34e803f05b20f5c00292710e0e292c369895b042a251c53a421589aa1aec35c8dbf11d5074e002803f0b66008c15280b707da1a7c16c86891496074c4a38a7f14de290453e8a710dd61d4c41041d38046001401f85b314960a9416c83d709aa13bc3b789da816f1a6401f8005140e088c011821527e600fc00082a50d321a7c34e82d905aa1a2400292710e0e356436a8491045a37bc096843106e2074c05b8389128e0892111c215007e008c00082a50d3e0b6434480050b66292c15689470fce17d453f8a4114fa29c42cc921a842b008c34c869f007e001435d86b904be281c9388dfb0da2085411382230785097e277803f00020a9434f80050b660ab2116c25f091908462c9849883f316ac565403f83f218f401182d9000a1a7c34c83ad0fc608441f6822d27e61b146ca86ab0d52175421e800f05064b8400089ed049e000401f422d80460e8c200800503f218f434c83ad1a7a1f8c1bc83d709aa1ae427784830cbe2bf48fa878f0002443c157898084230eb43f1869903f218f40118001000a08449f986c51b2a175421e800f045a0cb41f18d98845b000431e869927e636543f186c50d5210f4007828313da36d4355869f05b2173c127875f138d084600281f90c7a1a641d68d3d0fc61a7c011800105b21ae4277848315fa114c2a5949b093e0fd43b381ff89320c8a0fcc001092607e41d680050d3e114c57e41f98d32008c000837907ae00141d6884509262bf424784d50bae195c4f6878e829f12dc14340238d3e008a083c237020d041627682bc807f37e41e54023820a008c34c803f000a281c383410583f2001434c8105086200fc2a2854b0046281ca0e86d3016e18ec6ac81d323ea0af40a7871b03fd053e043814f03f907fe24c81df223907e6082803f004647d40028699140e18ec6ac8a4b08750416011869908d600140828289140e070e38d89988367030c3e44105800a00fc01180010116096c19380d11c8a1f2424940d18cae123a011c03f000a034447391f5020a1f8c1e68023173a124c24586a90baa1cec74994b6804700fc0c386b9007e041406891f511ce008c34c80050bae1c9c36e817d890e0acc4284105807e03448fa88e700461a6431d80050e0e50744b08d590da20414249848b13960e9c02281b308022ca452e84e316ba2e0a082d41d0da618ec35d86b9149903460118699007e18ec235800501a205f439f87e314a20f346d18f7114861b4c6ca8187173a35743e594d5067e0ae45db8087011a125cb3a80250422227c20e85c5254e12640824187818638320bec0d10e0e00fa0a7ccd71cae033c0a484e0820b43848da91af22f63e9c80d852f05450396871902d0c923542068c005030e03442ea8b9c81a300fca0e86d52a0a001434c8023030e4fcc01f8e230c7650740be854b0daa10c405b8ea51ab21a2406880e50932335c57340e5886200fc2a5803f0c76356400283a715ce2be466b80e522b5034636a82b3092201a41bc8005074e041421480d1029d05f6a0e86d50c7635644b084930916272c0468ae7074e350c1088221030a05f40d985fb254e24a425284e2820b04140fe418780461a6401f80050d761ae40c381c30bae214424382b8838752bc6fd418789ce13bc35c86bb09aa008c1bc8699007e1b94344800504b60acc1938a69067e37ec722872f0e7e319c137865704ea123c3a685450a9610c47dc81c315c607f40fc80bd045a061c0db81ff04fa337c1948c6884fb1a6c65e41ff83fe316c194862483ff111c4108624830f16240c38e8d068e3a720c3c1872321070e24c8296830f406c3d291b48047))) (q (ReplayFast.packedGroup 6 0xa563ef869f07e60a5435f44df891e12fc249449b89364774461808481ab03544b9449b9eda1c6a170ce2d09c1080e1f984df0936002c06a850d2ac20b8410184ed28a1143626f849b001603541f98ad715ee52acad844df89d6137c1f994bd09f70ef470144f1a5920b4226fc3f309af0a5470144bd963654c224dc49b264512d649e9240894f0f649ff449b9c562f2224bcac109ba345a147c053051e0202246c1971bb911b603b8a7481fb18cc07e4461996e0f6464d4457856e000222ac03929924dda229c039006639da227c28900020a9220cc49b18f9050e2f9855c818b03140a1411f8832047a01fc009007d10f68898a7888771f9c2fc443392b62622216c25b05d510a63e9815504164d4a20ec23b0e2614ea202c17506fe17da1ffc4e924210f8e036843f104d0f8611c8713073a35fa1edc8af06790f4e11b80770fb20e746568cda871f037c9308907101d020e041800084870e3c12143cb8f5a1fc21e3c3c70ba232f21e3c24109790f0e89380c71fdd099e326826687831f543ba43bfa172031c7ed43bd8f6a38421d5c00914e9046e004800516f5044e7ea90b10082030c1d580451516000403f89e91296210423589b516c2202c02f809301ee046c089811712b2135c787825528ba1c321d5c08d0536252a1cfc5b10a123a3c2fc87bb2b8d0dde26684d10442137a1b8c6e91636572a1b4c00b28090206019808086971f443ec8cc0867f2a44524816b15910ce65c08a61060a2e8a19bc05f28090cd62ae86770ab10b361668d731a810cb624f836914290ca65d38438864734349c38c5686371c64341849e855f1a04739426785d2015c13342a38c5e189c87842698c9209a214ac7b50f7a1e4a116c7cd08cd04ee09d83e5146d0896525878e842b2a8c67a41d384a601a401541c384ba0f4a09dcc8d1741032698d82b8811b275c1578294807f002c06487df044a2ed43c987910a8607c42de800b038600fc1d3824906560f34200921f25921afc396808d15d90326151800b044a0324423813b03e2154c1f6921c82771fac1cf83f48193002c3608225054613bc27380c91676154c00581c30a4a11ac00283a7075a0a1c144822d027605840eb81e303a6121c77585230c3a129c10a8b2f201e407c419900083a751d4200848f03a615ac4fe82de827710042a9888d04921bcc1fa83c1027508b600581c3075a2ed411282a3050e13bc27380c90aa6142418d822d26390c6e2a9888d0db903262a181f1010e1a5406442cf859e0b72180c00b0d810a8e01f822505460d2c6a942a380160b9214bceb321d642cc2309056850f07b46a9422580160894360425f8b7207f2113c42d2bae148a112c00b0ab20894278921d03861f7c35f83ad1c6e051a112c00b0386139c5da947529fa089411380cf01ae0a1c1d6855904be0e9a143c55d03d207742dc8559000a0e9c6a1827d12e654cc4038eea84fb00146a1819706ed08962ae8227001651d45da81c30b32156427383a7075a08b4112825f905e09ac90e8e6a845b1a5416f4225801613bc292822502065bb423642278016070c2ae859909de0862112c735219243946ed90b0844720244a8413b82760ae210cc1df08da2f0c6948cbd08662d3a0ffc7d30be107ee58b8d8283a7123ca998d4b127654f20e1d4750c31063e4298fcd0c5a42d20bec0210a1a1072068c0c301a105be3f1802282d309ac9ca414b9d062ee475b413b9526065a097ccb70db232f2096c69720450496177890b157d048e5b48990820b245c2c840d18bda1b3a01fc7790759008e6e986c480171a7c01f80231432002a01fc03f0016001406880230c7a3a145ce8bb70baa3572011c00b0046034401f81051766096c19387e3000a0c4c16c84ed15fa47d473a8e0d0a4a27ec24184e70d320e84397828908d6048c43a88ad0aee2f4c88785fd11e623ec45e88431bfa405c347812e8247008c01f80d11766096c193800b020a120c27682d9000a1a6457e84ef0d7238344fd85d70862152c13a8fb90ca20fb40ff410191b22bc2068c00b000a1a645038023007e002c3f183cd000a0c4c080828905b20b541eb846b06f203447428b9d092605643e586a90baa023436a84972cea086444f8a2124f622b41fa8d810b32252c081888b297e09da081ccbd09f62b1a068c03f000a1ae406881b31c8903460be80d1057104065e8800b804600fc00582bd05b211ac080803f00160a2423581c28203121438d88aa810f267c1fa400b807e1a6434e808705662a3c005869d007e021c046843d056601b401181011c461c1c1eb8005074e05a447786de810f00fc080800b0572272c6da8707010d0406005803f0046001427786bb0d720404046848705661a6434e82d90186040c09183a70e4a197c0b48e532dc1048e383809b13e1040e2e280cb0e4a0e9a080c6b90d76002c01f86990d3a001415c825b064e04046b683a704e60cd490f410185721c1c36e8db5010f47444be400b807e1a7401182d508d600140c78e23074e040404382b300161aac3548d691c6e0ef48898b171ba62b640fd400b80460b5401f8101056648d41d3818f27e6388c34c869d05b2001467f810300160fb446f963d04521c3c18c813b1c89040e5ee921e8017008c1fa818f007e1b143e78cff05aa04041599235011a021c03683a708024fcc711852506f2) (q (ReplayFast.packedGroup 6 0x1a9c11d84afab12100e2eb863484772cb403b8cb701361bc47d68d1d1d162b3cade41938a1e002454f81590672178c26e8b2d00ee12bc34d8cc082b3056459680090326040c0ac8a9f13822f8c5cc85f10fa608ec232850f27a6100a232c009001616ca11dccb70476238440e84050807294463842a78d5651fa0c9c0c30012056454f8be306261f8c2108b9919a60914a348b2d196a17ec65b850f0ac632e4761931f09721a4c2328e0d054e1b54346415980122f8c4e08421060a05645638b9919a60914a348a49159617ec56087d507ce055c0c98403158605d43588a9082b300245248be317321f8c1c8800915960f9c2f18be32bd6538ca5f8ac109aa06dc58b81588d630e847b04421987e27044d78009150a1ac4287800b2cbe0f2ca3f8103084217543ed8c53161e055c1c893992bd601b448985f08d6326bc18986b106f25482358c009150a26bc5cc8b0f0be201dc3ea8a51186e05d41f38fe28d371a7c692847d0d811a5e62c8ac88d2300245e8468f801638aa341c595093102260448aae8b4709bc6c245978436130c2cb4533a9aa487c9604007a40247cc003449d8a663eb222ac45513d2031c41d85a30939135e34f84d68c1f0e5cab543d98e663fba1d5c0c3009626e2127ce2d05820b920ddc6330c5a43ba086c3ab16060434612930728d2268460f81571f0504362f180f7160602f46028243021a06ec30780f3049e1e3c4d083d925322ffa307c1bb0d5a1f8c97782d70d7d04363ed85e301ee04343088c11049e002c1e54363aac61ab4355863b0df61bfc1b185f32cbe1bfc30789c50e5e1a061a48ee50a1d0d8e06186ad0d5600244c485cf2a1e123c0f4864d100e36644b98dd306c6007208fc649023d04066be8b7f020119e63be8785096d01e614480788cef030c633407b8eba1e5a03ccd7900f201ec5244675897e4902334c18119b214d48db4665860e2a5231bc009155d0f6e1ed8f4286ab05441f28354816702cc52e84aa8c6307bc58589368b77170c2dd89bc843b0874a02454d8a9a46fa315c7c30c6d18860618e58843b030c10e45df8c6248ba23ac62b2d6505f6009817c884718842ef423b8b4e08ea1ffc7e707fd0f2e2738eda85f71ab467f428588460f2a076c0ed193101860308aea84ff1f044ff4253850a185c129860b05f609fa1b7c47506dd197e6ac8ae48a731d5c15e436586ca197a200c4010a710fae1f5881e832f10040cb41c984ba0722329c0491345193659082bc8c6f1f1c38443c9a4160f222efc6170bbd17b65d28e5289931b4c00480050f821ec43dd874b0bda18ec311826f0991167671a8c908adf1bf4648450f8012255a27ec7770d12109a23fc69f08fd13c676a8ab688ff1f7c414447d8d56262211dc23b09f9119638f9621054e290c31a441798ea1f7c7fe875909e10eee5da8009000a1f7c3c883378df21a32126c9890d8106b63558009001628b20c5c3a715260eb20c4ca8b272905be2878c0f07ca2de2095c00900150396677859d19d102962b8856f0ca61192029c23907ca2a8449340038d6605bc09a86b3099a195c15c80028047008c3eb87d9195d008e68087db1961000e09a86b3099a195c4f681350d66213401180db099a116432b843f035a000c86890e31ebe43246e88fd5205a3ac423f803d082e09340298b01182a30640c5818928e6234441880a50256003447d80e482df133422c845d02dd07d6a0281f4855f14943fe4135835a1acc26680230cae1b045538b610521008e35980e9238606ec359884d099a116422e865701d206b48e193af0576088432b82b902de008c3f38657066e182ca5c86170e0a0de436083a728c63a2415786c3026a0fb41dd82812d290aee92582ba806b00d423e829d1c7111de02384768c5f023c00546018be22b2a296c0090125049e14e80331bfa20f48fe862d08fa049a264c6a90c01109e3f38426855f2c4c1928a4f05710a061408aa729d6166434f800902ba19d419b8b9d0d8a13243f38559064e0abc16d897d243a0fb410c44c992c21504a8294c2855f1f9c3f18281154e0acc34f800905ae0b540ae8337099214b4157870f16e914b6553815d05aa0b5c3f18e230d3e18bc29685428c5f017c3f387e309c6088456b881108ce14b64b0852c899300245168ad313d616e456b85d109c50a064bd869d1b5a0a0421c80131dc20ae471193f30012001432b8b9b160e2b3472284c909962a4c3719333063d0c9e6658e3300b2016c51f406584b60c9c0bd806100ca28fa314cac914922a7c5318ac28c0321441d345f99b4e329a2fbc6c50d5624fa2fad0f1218e3f6c1548eb68be3316c1828cc08bbf1c8c67c45d19ce62d522e2d229169a2c322d9c5d528fd115e665805d80ba115a2c9c23d121116267af853521c1122e265848a821308f42038881102a042406f8d111a1a167468545878af630922bbccef07ce329a062c7190189154e338925523ed069e30a860b034e25822a8c15116e1152e52d83e507b22e5a2a1c15d283625ea297ca292a5d148e0c28a5688ef017c23b4513912a388223bc48501250aa631682a929f6213a040c62d29c2080202ac62d055211dc02a8080843b0cac02c800f043a0784301450f87d60f9c5b5450d9ada08b224dc2030936449c34f913f227a1dac3488903120a223c4218e131d8a000414489e91fdd) (ReplayFast.packedGroup 6 0x206c660412f9f4234a207dc4270499025601082f681132e7c298407d9a56320c0cc8c9c80a3002403e8235012a02240288adb025e1cbc525847f0cba00245f780fb0e5e2a7c59684dd0c3e12f207dc65d0829025603e823500120144097872f14ea309460884dd044a01f411a805108fe268203ec051001a04bc04a872f149601f204ac167047501f6612800914ea08fc3ef8c29180a1ec404a882f17fe0f7407d807d0f1e4d4460f85990af60d14884887d1da63b54608892b119a13e4610843f0ac108d6004800b046908ee000812f001208ec54f839b14b108ee183812f0e5e00045258b2d00ea3b1211ad2c90019085e1d6808a80a3002400687e700a2002c3f6405199a600343f386ad0d7e014410b812f0e5e1a7411a94b9074a0aaa11ac009025e1cbc0288389042e0224000807f23ca0e942ff40518002014400482170112409403f40518186003450886ad001208d434c87e70d3a1c9434f8217011201441d7812f0e5e52e450f8439002637ec3d18e6b159a245211ace150019059e621812e80a3085c004800d0fce1ab45088235058e4ccc17c821b04260884028800902ce08d63328c8e82cf003409780090d5a2b8416382f904b602241a58235060e31c40b38b2c846b2a440b38a4880a309e402887611c8a1afa028c27913a60db40284217801229d40068c05047a1f9c09792c90d121a7c3db8c28839b0dcc65e412f825e309c0048ac9060e32fa097c10700120034508812f14ea30a43568b9d0e961354344869d00161a646ca874d180a08f40e6821713123094976939505aa0b2416b82c717fe0f745bb8d391846307c12f850104f6071210bc0c3039a0034356874b0fc651a434887731b4507360978c29001a1ab45ce84d5180a29d411e874b0d321a746ca874d14221a243f18b6f07d20a7c0e68c24840f383434841cd9a7a18d43a486e506f208120acc2050dca1a42097c0c3001a1d2c50886ad0fc601fc09783a304f239143b98690825f1d2c34c8a11140d041e9c981038d5a0032070c41f0d7e2ed43538bda80e706fc04d80291ade0daa014c1bf02a219545a4400d801227040ac803101c22a7c59680290206003400586c12726135430081cd01c230fc00689c10012002c36084e7196a13545968029020604bca9888dd11522cd421f88e3102605640188be303264e4c3008a9f01ba01cc19c8207020e01b410b8cb90e36107210bc48f0ae615b429f85470bd9081e0708c3f001a2704004800b0d82139c65a84d5165a00a4081812f2a6223744548b35087e2384488815900624e4c30087d7153e03fca258c710c1e216a006c009025e00a408187d701c205645968a9f046e30fc06e89dd13b201cc29289c10512143c03b945f09ba47c4a2588e111ba226c48888571152003423f8601040e1c6ca369361006e05c40b9853b0c3e1eac3888739046a0bc4134884b112e223c3fa8217014212049c6844a846b246414542078fae183a006c009025e00a408187d701c22a7c287945f11c2207426e8b2d00ee174c11b8c3f01ba0ff40068cb902ee07040c8400d81c2143c11a800d19760024097802902062a7c59684dd00ee512c63893d700e5003600480e1153e00a40818c3f01ba04bc596807723e2030405f87d702b2517c46e88d309ba0ff44ee89d900e614944e0803103463fcc2cf929302e205cc00688a7118e4e4c2be86010a0a081c98c4235801204bc01481030fae038454f850f28be23744548b2d09ba01dca258c71187e0f6c59a95b7197100a600480e1187e2cb4039812f1382056401887e70d8a135427784e90a1e32d41ed8cb9073e47e465d8339272600a43004231846e1122070c00901c208e4004812f04621a2434f87b70c0108c6004812f073a27040ac8031084e1b049c9810309aa2a043004073801201cc15a41958016597a097c1590b8103865878305149101ce039823701c217c44e081950012002c36084d502b2597c08181ff11d2220c4708911103a00c435f87cf0e3635bca1d8cbf196e04bc39b83710b5e055c29e87110519065603980e10be200240ac850f00ee065465f8c3f196e07443e8871b0e0e055c2d7946d1f5a206465e8bcb1be650144548cd308f21fbc7ff8cb4832b143c03b85f102b20c1434b8c5328764bdc2d741938012002ca3a40e193820564018939280e705640048ac915822a7c1ce89c1006201cc56393932bd62b2a039c009158205645648a85153e270401882890fce1b1426a84e909de2afc28780e10d4a0f6c3ec839d0dda055c0399669287629849838aca80e721f4440881d122221dc0ca8739097601cc402415993820a24210800917c60c4c0ac833903260c141f28b9914922b2c1c887d5287621f443d886311da08c456085ad0de208d4491877706aa19b4185423182a22f8c3f1800914a21d0c54886e50dee1bfc46d83eb1ad22a546ff8ac4832700240ac833917c6270454f82310326002c1e584652cbe09dc65b81030b522cb40e685eb19822384461881d0742101463841938012056419c8a9f084227045f1850f032632f45cc85f100122a7c6698cb509b217645f18b2d00ee05445cc823101ba1f8c11d86990d3a100c5ce856314a231c45b288a3073e1fda2b1c0c3196e026c7068be08807002454f84d917c61aa435c840301363e6a11dcbe300122a7c360841f28fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3304075800d27e620bc07cc199191d02260088021011101f600686ad27260034028807d04d60ae4006805100fa09ac91a82c701d603e407d81931cd64874004800b25921f3c17d82230e3601b490f8159088903ee13592350fe6084c10d86ad284a05a400480fb05ae0b540fa8a9280fb05343f383c7001a03ac3d8882f00a21f3c07c91dd0012088c03e840b110223940ac847328be0cfa0acc00900165984360414d8186003435680eb029a089454e80f923ba0024028828914221b14964800b053e2a9ca028093057609bc72287c90f0e2824111815925de0b547f680c722290566061821b042603cc4248333131216fc134414d81f20e9a03ec07d1a5102560088094825f18b41c040f981fe0de407c8051051a00340048d3302ce088c442812f0472102c484879f190e328469581750622502c0a6412f9492164c5a940ff80a20a2c00640f9818601440068a1101fe002435687e30e960c4c69981671492127c3448b53044608f407c40ff8186056407f812f001a3a14103874a82b3030c0ac80ff025e21ec47680eb00a2003450894690d5a1f8c742874b0626059c232849f0d12088c4c4874d07824bb49ca859905920b5416b826d038a07f20acc0ff025e21f440e814d1a561f6c44088e5001a549426a8e84829b003400482fb15964e7c677412f90f221bc075800d260e0fcc94c869f0fba16d43cc812f193a129c691412f90fa207409784051a2904be43c886f110223947b9846127fe326a07fc88111ca0a340758b1d01fe321c98383f30d3e1f7464185b50f3232047b98c7e81ff030c3b58051001a284411c86ad0fc61d2c1898167093e1a2411180f98e9a0562077c0292c7d03ae0048051001a284435680ef046a03e42cc80ff02d209ac9bc87f30a5648d445c821b044203ac097869d02ca2ed4341412f818616643928e49243a041424c87e7063503fe00686ad272603bc1d3812f00a203bc07f820509d2003417d91dd046a152c15b825b159a26ac1fa846e825f014407780ff02ca0814097814c82cb1a74213414daabe0af2097c0ef074d03fe07780f9040a135411a800d26f2152c09781cd12ba542412640f9846a152c08080ef00a2003407c814d02ca09ac9bc9235057e05ac07f81c11746323c660815107050706006805104d648d415f82fb26a221e443781c114c22e5c5e38bb100ee1d4ca0a897483834d4443c886f001a01441359235057e1fcc10d88b90886070465086eb09f907060d0932b07724dbc693874d106e346a0b5c00d00a209ac91a82bf15ea2c945a986eb0789059611a80ef02ca2bd458e8b25055625720b2c14d040a03e4274800d05f608d40b28ba3191e2a7c6538cb518e20fe40d085d901be08c20b2c0ef23ba053407c87e7001a014411a854b02021f649a8887b11da041c0b58c6d1722321c96486891aad053611a80ef193e2f145a881a1197e00349bc81651a5903fe028800d06f23f944b740f9840a135411a80ef001a03e49bc812e81f308d410284d501f21f6407f8bc3131a2d3a07fc20509aa08d42a580ef0e36538a07cc54b02020144144800d05ce2cb45d189d913ba323c54f8cbd06120fe40d089ad0ba61f5c96d885f137e02fc07f80f9018205343fa81730381081600686ad0d8a1f9c9d7810101de1b04344821913ee07343db8204846b03bc00686ad00a228441639333246a086c13782652d1a2d5c8e886c100a2003435686c50fce48d413591dd25da002c11a426580a2003416392ed04ca26243f3829f25910996028800d058e48d413580ef0d5a0e9c8ee933304360a240058bb507aa23d4112848904ca33341e1429f8d321a743568a11058e4ccc91a821b04de188c2bc86db16ad0a2e0618a1106261d2c3f186ad0e8a1dcc722826f056d03be006805102ce34cc50883130fc608140778748840b0a2c5e3416781861d2c34e8a1106261ab43f1849f058e3614137923481df030c00680510e961a6434e800b14220c4c35687e3093e3a1414680ef25da27d44c484c90c6903be061800d00a234cc1bc81df0202284418986ad0fc6127c3a6874b0d321a7400586891d0a135414682bf053e1b943b98e0d09921944102851901de059c1098221129d0a7e00686910e950a2e083829f0516077c6508d2d001a0b1c6608051246a096c1358c87125e2d4a14fc0c3051601440068a11053e328416386ad0fc61d2c1899235093e1a742d1428b820e0a2a155c357053e0aac11982b506f64782119c23316590ad60d083df05560ad4188800d05e221e443783b3076e0afc3d3835b04b648d2178c3df05562cb49a88b50856b0c44433886510e221e41db879d08162cb2155c31107be06840288289045e05440ba837f13160ad443382ab10e250843d483b6856b3b8c1ae8cbf0f3e59a2155c31107be06844358867105a218443881cb11b60d3c4db83b2853f1a7c3a5800c85170f7c1d783f519820a2c696828d190e0dec1888b5302a205d47c193fd00123784a108aca851b014400683a10e424d92145ccc104660ebc1fa83df00a2003439787d90726102c43e88690516321c1358b5300e605444c98f83087a3482145c72f075e0d5c1888b4312b909ee1bd8b1c84ef0e446984269add63334672424d99062b1c5e18d2912ca327211dc2db05ba002c6654235945a44d2112c2bd00a1059e6478ba3197a) (q (ReplayFast.packedGroup 6 0x62c07a40c38012354a033c00900ce012453680c309ce00243f18067009204c400281e103aa088c1028221113a1754086c7e30219081600492c90409030e3f1800900ce0e2409887430186354ca3384f68713001438e822d071205ea033c06702621f8c167c009000a175435f42c98fc620a2033c067073604c4164874b0c990b26098841f00361f8c16484e725921afc2348aff1e2a3662164c13100361f8c167406780ce00240028b1900ce04c43f182cf02621f8c35f84e700ce39bc30c816f148611a427785cf0fc60b242438131259213541db9555125a27b415c89a6876f4c5c3268a35243e3662167c4c50d7d043609886be80cf0024033806300be01a40bd82cf057227b408643b39c8e1afa164c2c90ce908b63dd871f04590e9602c84d2859731341658ab88577002415d439fac4215c411084e281fb00f43b680fc87271a5416e404f81ae013a072c4dd01c907e653081f9158d0d0602c82ce81ff0d0407f437f801a423a1bbc00d1e1e3f5487289c321910c5e02890d0860f474456a42f58dfa0eb2179d17b128a406a141c4b705050b9e4da894a859703741b94295801200146b4423186fe08c2106c37f0965080e1bf820c83030dfc3fc415982b23ad47e64159808200f47ac40d581aa126a070cee5091e143a06ac29504061e1434f8009000a13d4101869f07e60b7414a877d02b20eb434f83f305ba0a54101877d01c24de406a81590062380a0acc2e717b503569bc869f07e638b4004800505ca035c10181dd03d2056415c816700560b7414a877d0b86182c30a861705a20fc418b943528520354727867682b3080c34f83f305ca07a40ee80d705ba38b414a877d0f0a170c0708009000a19e4032830705960bcc17a89e30302056472f826b0c550c1e1418a3106360c1c01842038d3e0fcc27d40e187e61a7c07082dd118a13ea070c0e109360ddc545869f07e60b741c98203052a0eb48e882892b5a0fc4a8193bb0a4a0a6c58a43778726033c06b849b0d3e0fcc0048005260e1f7c964947509ee380c5da83ad074e286c1e683bd0572350c2dd85c306ed038634f83f30fba03821c9c69f09d50d862e193ba8237046c30389cf0e3a133a150c22b057108963358e0283030bcc1124147828e0d841504103830219a40818fa686df125c6724309803200442964305a70a11d2052c0a508c505be09887e30df600240028ec6826304c40b78a18826305bc348863b0fc6002400282ff0d1e002c16b82d925b22e7472e880d0d521b546bd854312ee04c43548009000a0e942878fc31efe0dba098c3a1074a143c7e1813106dd0bfe3f1873f08f618ec00480050dea35a432d416f80121a3c3488009075e1ae433b877b030e149431d87e30e7e11ec16c82d703660014311800b0726000417f807f0a0e21441d1839f02de033c06b84330612286c6a1845d098e00ac182957e873f5a84287891c85ff0e4c000869100120ebc35c86770ef6061c292863b0fc61cfc23d82d905ae06cc00286230cae3b94000800900160e8c15582ff0a1e0e7c7a5801f9306007c3c1439f98060e7c60d43af801200142e443938d721a440d98009000a2944347800b05ae1a647228313140e0ebc15983930cb10ebe39782b914ae09bc34043a593062f643c1439f87ce24721cdc1170727121c53d438980ce006c02481d503c20bea1c1c13d0bb64cea1c0c39f0f661ec4083437f801a375201dc03b24cd0dde002804301aa171c0bd802481ab07a40ee816701a9064603b80f926b206420bccbad02f104162c884c302090dce11e8bf286e31c1c0068d6f14060efa1b6d50105bd0dae3f386be86cb003414d435b830e390a1abc7e307990d568e0848e869f38dc362434b96b605445e7434580522ef21a1d24726e1030e0618630864f030c193433f81862e2a06ac0c301a90cee061850c8673030c246433381860dda116c0c30459031606180c4865b030c327431b81860cb2185c0c32019089e061822684fb030c13e40cb8186032a107c0c3041d0c26061865283b3030c0ec4307818614e2182c0c3147d0bee0618a0085f3030c32842f781862092178c0c310550246061809085cf030c33f42cf818625b2164c0c30cf90ad606184a88557030c1b2428d81861a1a136c0c3204d09a60618d6c84cb030c6fd424d81861ca211ac0c3129908ae0618942844b030c55242238186201a10cc0c30f99081e06187c4840b030c3df41f581861e8a0e6c0c30f29070e06187868383030c38c416b81861b2a0b3c0c30c05059606185e082b3030c6a441558186146a0a6c0c30455041ea1185091531040e29a849c81ff0d0c7d640fb9e623d6c7b182a91d0503e611b931081eb030c6f980f50d8d02262878983067501f65968075180901460048a2c801b01f40448cbf001a1d2c061807d011232fc596828d18e205d402880ff06f2040c0838cc101d6003400481670fc63a1454f800b191e1f14653831102aa32f4a348cb71c1a1bc4888408980fa041c66080eb00a2003404486150c1a1874165852b0a3209ac10d8c710332323c1f681c3059d0226397800d00a2040c044807d020e330407580f9084e51d45da8cbd105e323c0cc8c7102d209ac73584ab165a088c90e968b2a16189207cc0090e5e01f40838cc101d60144006800b01f631c40a686bb053e03e20a6c07d020e) (ReplayFast.packedGroup 6 0x26c1dd80d5004a130c25681d913cd009601680252a1a157c0204195805a0ebc0b18189032a0dfa020c0411e3e00e48014041808230220c4c357075e00b41db818902c60cac09c813704da0da20c4c3af03120edc12a82db00120cfc1b4425595160954004867b06d2006402f82d10d3a1f8c355831313490ede1ab84e700121f8c66984f686af0d5c1db43bb8136035434943b7805a00241db938124e50ee66f98092876f03c4049413581e2132c09a8466875f5bcc01e85dc850b521435786b30bae529a01bc285006e39d41db86a7075e0024002802d290a18fc51c43b78fc61afc73a8285006e13b45ce43af8e3a1f8c3548e5f173a13b45da40378f5a3bfc01b8f3681df03bc07143a589aa22fc51643998d5a1aacaeb43978a4a36dc29b439581aa038a1c7d5ad0a1d0e268ee837e870b087499d815f09c10e0e00690d084cf19c4133438180be0e921bdc2c507290bc638d837e821f1c3408782f086e30184247429d8c920a749f1935d26e10db6291931a829b075c0f1814c86c716c41c0435b9af201e42368b0281ff0d3407f9140814b131c052434186820d566718b3d01c633a46538aaf19ce33bc06f8470868318a426c87fa867b0a0c03f432d801a435217bc32d05ed0c9630b8324858f2b0c67384dd1a3d0a66a5c860b298509e606a809a8413012c06c868f1c5906e63f186ad259208d400480050fc64b242e481b90fc64b240048005051a1a420dcc6ad173a1f8c9648009000a182c30a871d0412390c50381b903060a644c485f3132e0a7c16383a304f248d20dcc1830fc64b2400480050c2a182c7218a070d5a2e7414c89890876084c2f781b907450a6630b939525da17a413783a2846b1a64096c009000a04b45ce87e30d3a0d6a00eceeb243e08d44de801d05323daa19cc583252d017649a91f6808f011c02e80928223172c5da8110812b0254757430d8ce6099a180c00f1b6504b60968b7a858b055c0ad8af2855b2c3413985c4854f26d49a7429182ba2a9c77041cf8e36072600480050392073c30e8379140d073e0e48009000a0de40e78615140d073e0e48009000a39120cac19506f212520e4c379178106561bc8009000a000452587e3032a1b04a3a8bb5083e2df496486bf00ca021435396510dae35a431f808b05060064186419594960de41d741838012002c3a5417782ee08dc03b818282ff1a7c7018a33077505e60048a9e81eb002418040e3974605fc07a80e3177e1c4c0ca8bc32d8a00346bf861109aa1b9469d8599039e2f1c34f8178832b2e8c57a80f50fb205fc0718bbf001a08e4531840f176221f440e88cd26420f8ca39417f81ea0e5c57a40e381ea2e8c071839d15e9038e0718bb102fe2f0c5d1800d12be0024530417f8fce002453080e3176203d45d18af5001a0f4c26c88ff1775038e07a800d001229840868bc317462bd44a984db177634dc5c8800914c204345e18ba301ea003457a895309b62eec2268c7d10fa207426a80e316e503d607a800914c22f140068ba302fe2eec0ca837912be0d5c5d84195832a05fc5dd86ab28fe2f120cacbc5130a17220bfcba3178a05fc0ca8a5106f62e420cac00914c203d426d8ba3001a18420bfc00914c2037c07a84db17461f6c5b7839915e903d65e28bc3001229840868bb119a62eec26c8af500ee037c0bf8bc717462bd400687d519b60de407a418389b20e3a0bfc98502fe33545bd417f821a2ec44c2817f0d561a9c35494851fc2150a0bfc12d05890436004819481eb0e142bf8b9081cf4bcc19e40e380da1242050c63901421152043c17b00b60d02033c131178101960988bc101c60194235806705661224006829080cf0194098806728fe002400294850baa021a032c0e700122624032832728ce38ca032c13101c61d2c073898914a2002408682b900ca2152073c131054d038e09887e30d7e558c09887e30d7e1a9ca3a841f0e96019c004800501ce05ec0718aef00fe1d0c2eb808726b636ba073c1310fc61afc3539475083e019c00480050e86175c07380d70fc604c4a3a8743083e1afc3538009000a175c6db80cf0d561d2c27b8099048a4bd46cc836d03ba07cc1b1969d067207246b4406580ca519c0bd40e78002021e247863f06a9018603384870906139c27780f502fe060c004806105a6062c0058bb502f611ac0438e030d525a646e982ad0f1a00fc32085c701ce0c1c21142ad9c062b5457f828900622c54102c5892161021e0c1806105a605fc2778483090e019c1028307010d0816169818b08d60eb414482b9143a0fd470c849905e50186241800902fe002c0c180f509de139c243846b00ce0b7410282b900c23a8415c92c105120b7471694750a6628742b582ad082e4e4c1de858112190ab61b888110a4a508c24c81df142d08160bf80670759060e033817f2016035c0678487090600240bf800b01ea139c0338005075a0ae4a3a80d52582074c0be837082ff120c243808b09de019c004817f0016113c15e8aff1c120ab20bfc4e70906121c04592c3258200240028b191aea0af48f240f589ce120c2438009000a012407a808b25864b040c1933b038a0e0c005947502fd060e96080a9015a4bbc15e818281eb139c241848700ce030c0f081d50446081406781e10092002400281c501ea4de4383420583c20124004803f1362))) (q (ReplayFast.packedGroup 6 0xb1c07280e7087e0de40068ca7081e21f440e88cd267a31e41bc800d008a10649908ced07420d6a073c4d500a200140d886ab09a203b410980f1038a041a072c4d500a2001406881b10d56023c07480f717aa0394a1884d1042603c407381f71182022c15e830a81ef1354028800501a2023c07481b10d5603dc268821301e2041e0fb80e7163103de305800501a2023c074931b08ba022c2c5806d036248e400680f70086394c0fe8a8d07ae011463c81a9194d03de4ea8baa81d31aac0af816114ba2e1c27180e508ba12940e240e784262994a00851105b22eb2072d4c32636022a068c1b10d56116c2848ed50b221eec3d884a50aea071422c85011a5e155a059c5e309aa01440fc804d1596169c5608aaf0d5600345ce93f31daa18a2026c5e3009a0394056c009036d013600480ad09ba013456240ad99d201362cf8394808b073c5968045169e1f6c0048a49001a48c444088e50c22598c26a8b470d564ebc0228b4f165a0034918888111ca002452487db2cc62d1c69d887d122201345a985a7169202cc372800b07962d44056944d169502ce4b3804d008a2d3c596800d0c22135469d859924622204472800914921f6cb318b472882111c5a985a7169202cc01f837e816706c491c8451002a10c42178bad190a07ec28884a301660df2056c599088e4f5c284946f12b901360228b4f165a0024524800d167a257c0e48009149201145a78b3d09ba2cb40068b510e362eba022c04519a62d1a022cb2d008a2d443ec87e70012292411e800d0962037c0268015011e0de46bb887910ae034426c8373017a2cb400492c905be0afc05640d1809a0054b2f8b3c809b01340868b3c810b00344da404d8012292426c80df165a01145a887d9001a0d94036871b19b501160048a49009a13a45a384d5021a011459680e901ce005404280d10e9601b45a98b0f07ce1a946d3825b057103a6524835b0109039e0048a49009a13a45a384d5021a2cf40228b2d010a01b41b240d192ce2e62042c0df047a003493083b110262d4c43f9307080e0f94071404d821a0134360404586f2263c04280e9167a0de46e28b4b008a2cb4068828b168e11040048a4909b20034587876301ce22cc03688590836022a068c379167a01143f380d081d313a402683fe81cf002452484d509d222c40738b46810b0de42bf8084809b2cf402687e301a300342fb40ad94922c3c1768b46814f0034092408f85e20116ab1801528fd010619789b2802b003431e808f0256287c21c8013014e1f9400a95630afe048c0228900802b023c31e812b014e1cbc21c8015001e0134276800d09d21a640dc86911a7a25c402084630691029e02684ed001a029c15e821e814f023c02684ed075a1a7c09582b9001a1ae435d84e904ca2b344f78ced19de1bac2fa408f8256013435d80ad009a13b4047800d08fa1a7c132872f037219341a4408f815a01344a4863d143e485423e80a704ca0134276800909aa00340dc808f13de2abc6538ceb1896304406e81cf00f2246a047c04d0c7a485450f8439001e02b44b880090372252405381b30dca005426a8689116e2c1c11680d100fe1d3453a8c251852023c11f84110b56145407140ad8c7a287c05640d986b63ac2056c00d01a5027640b809c814f003406a878b102e038a04ec1fd01c50136026863d013a52e490a8df8813b013407b800a811f29d46128c290b0e308c11f87510821015e75285b106810136006863d17c6013471193f301ea1a645538637086a10e415c82bd001e004414089ef0cae119c311850b020e35041cf404d801229d40058aa7011900c60ae850e800f001c00489c8800f0004003800900620b04144922d08d600344a290b480630b040bd803108ee02b4196805705660134235922c80af0034848404d801a430c8659059014e40ba01ec00d21c5001e004800708d638ca003c00d00120b04056817b000e18b40008289245a08ec005828702b225148e790ad216e0d0c41f40078012001c344817b0d8200c60219250800f001c0008477090a0a6490a86130c16506c08b811501d20dfc4988285074d001e004800706fe0b04056809d0d1e18b4000828905660824916828708d612240188f6521ae40c486281c7040100c601e90491f261924018403d8c8e00f418680311ea100f67a68031807a144a003c0010512001c018804d05821a3c0569189226641ac1598209219a412c143805705d23e6401e812e809b023c71591a08063010c24282991c5610dc90a860b0c26506c02690cd13ea11dc08b80e9050a00c2003c007019b002423b404d80be010c12c80ad05860364449817c800f1a2400382590d81001e0008007011e0454066947b242a184c310810f12f9001e160809d0d1218b4000828906fe0acc16e922d050e11ac0268201010220ec82390bb000e41a2026cf4f1f1e3d241338f5c808b34c413b827a808315b490f864d074500e601c804d008a003414d8045054a0af4608846b001a01140268039054a252a01cc00d009a044a019c8870c3a06f2012c03323f600cc0128e9a8067009401980391cf900961ab802509ca00241d7802d077251a49f44025801206241ab83af032a04e409e8a4f0912163493e802502be22442a78211008100960c48357032a0024527927d0b1a12241d78137027a006c0108005005a) (q (ReplayFast.packedGroup 6 0x24002800b014a099406083a719a61c947b581151c5636cc077801104e6277a08ad695028615642d88114806f1ae435d80bf0d321a7c34e812b001200142768037014a099406083a72d2a293c2ac8cd31b7e3dac66e40378012001405f86bb0d7213b408c8e450c861cbc098803701d6040e005828921c6063c33088fb108637f47ea40ef801602cc15c40ed80120014348828d0d72214409886990d3e04ac1fa82f901da26241248781041e0b6a076c12b0016334c1b180c881b31a6434e800b037202941d380c580120014392826b1cd5029635c86bb02560024002800b03823914062829f27ca09bc0b68207243a088405282aa818b0e9c00580c119a61aec35c80bf0d321a740958009000a1c946df82ab0192009c0628e2b03d9031634e8009000a1a6435c86bb1b7e070434f80c1017e002c095826519a60aac0648725004e09fc722845f02860314b538093006a0d943c140c1802a1aec34f86b904ca02fc34c869d001200142ae85cb16b2293205fc0bf0042030434f81870d721aec09593230d321a7400480050526070c72280d9020617342c2826904320abc5278ee481b30b1467b8fac818302fc35c8234817f030406c80a102564c8c00580bf0fce0d3c2fb8ce481b3002c09593231d0a2e744068ce502ba2b4432640c182564c8c0608e85173a203435480ed0a1e0b147af40c182564c8c34f800b014203043f3834f140503062e78102817f1a7c02085cf025600241b78838817306e41d340b78932172c05b40a18d3e1c1a04ad0b11e1e432487080a11fa9021eb50821480f3185c139808680e7003400a8ee506a9002e004800b0002002400680d880e31ae486840538d764342026c1190ed1008601081f700a634640388d6f0e0e0e9c006804d19ca04ac8798c53196e01e41358045012a0f848678d130cde42e44f280f480e3014c0108c53017201e406a807318fe05a403880df1a0d01ce029959b03ed014e0268ce50042060c6294021809a3394095805300420fb40d78073176a0f42039c05301aa1a14006804d19ca04ac01083ed214e01e403990a50c4e07dc1d08c7f0e5e32dc05c823d06f2346ca48888110fa21a406e83f705120c3c02288f502ea4fac1ac835d213e080c1308717026653a2039c00d1ade1c1c8544021996e02e411e81f706f2014c06a8d1b292221e4437887d10d2218c34280790512003464d875300e60c3c90e922b28ca011468a81a5004234646b7870706a610341f0835121be18cc28182008043326c0fb8379009a339403c83a118fe0c7c19096a5004204fc30e81b51a2635ac2554073996e02e411e81f706f2014c06a8d1b292221e4437887d10d21a140268ce5025601e41448a0b141e0034039872f0742011463f817506220d7484083b520fe191438b86710c4e1822039c05301aa346c3a98cb7017208f40fb8379292221e442b868501ba283c0068d191ade1c1c0cc840d222231fc18a804507c2344c6c5825b1b4e0bac15186a3022d014e05c80dd00a601c60fb8379196e003405c823d01c60f942038881105a0fdc0268ce5025601e41448a0b141e01141a2809b01de01cc7b283ef1936068410181cb02e605c405f80c10fd220ec5988f3080a707dc1bc8cb7001a02e411e80e307ca101c44080dd07ee013403c82891416283c39783a1008a0d1404d8c7f1ec605d41018053033e0674038806f0fd223cc2fe41f7808a32dc1c8837e809b0024560846b009a0dbc26c8cd31a0d013665b8045072200245608cb7008a00341e98d1900ee11ac506804d19a6341c06f81770762344c68d8dc519fa0bfc5bd404d801a345c308804d1a7502e60048ac080f3307c00680091582000491f8044806b334c004800d1d56429484b80351c2640ac4448acd23fa426403c8474816302c405c84d283eb092c1bf41ef8826119a0f6c7b104fe3d040fa41e18fce0c5a0ead0d100a206b41d2836f119e0cca0e9c2b9009e074a0e4c21b2705071e1b88492837b37e47708d5483372bfc8f2931b0336487a0dbcd03073a34ec02689528363187418c82d08353070426041a7949e501419f8228829b05341954195963e013444c4189a7da50fa0bec38d0e2905860b2875d0c0a1aa45ed40e5939a39ca024c0e11281007e0f081d502c208ac0f6825d01ca01240e2825701aa007c032817c81cb03940b081e10566007c0e68d9b00ca0e9a0b0c01f00ca05840f68049278203540bec70706610586067800901ca0e1415c40e5803e01941d6401f803e05f400f81ed04ba07540f081610312058407281e11b3607320b0c00903da07840f7801f273609740ea816081cb007c07283a683130a840e2417d81ca0eb20b0c52901ea48b2072c7e30262547c35e86f70dfe0a5200fc1ed001201249e086c101ea4f3409880e505ae1a7c0c5897b003e143c85040e78262019436040878c36039a041c083010d04be1178232804f009c0be412580120e62091c27d0561045e1288552822b070c1134113801a26a2087c4dd0851041e006832281ef186c0d340538722014a076c46b0a8503a616683c8819354b406440e78c1628ba072c00b043902ce3178aa6809b002402685e30b32135405980e506de16a41ca40e58eb6034400286f9179903463ef88028167178c0288005009a17942f3859909aa02cc26e8cef0b56169c0718ce501a2) (ReplayFast.packedGroup 6 0x3ab406c86a91fc200c200cc433030d005e0088003004a04ac06a80170d761ae42198265264600344da8a9a802f000c095800b004a005c00681e0802f4c7c02b401180061a74095802501aa004409887e31ede003c12686d327e610cc38540118256000c56680250012002c00882d705aa003c15c94051c8e0bf43cd8245002726240288382802304ac0018acd004a002400583a70572032402f8a4f0476506c7b583ed0649000e0048011007204ac012801f001e024c001869d143e005c00586ab0d32035400282db00263b9405881c5030e04b41c78a9a8027002c0048011007204ac012801f001e024c15c80030d761aac0028657263639140d981c300262e52008c0170256009400480050016006c01a84bf00221a3c16b80d7019e0e6c976801900560ae458386572636145c72240118036005c01a802503fa004409584ed26462524009c6910181004601280090016006c355803702561aec00b80350d3a001434c800f0676004c0f6802d00221eec04b804f05665b849ca83a71b521cbc3b28643001a040a01bc12b002e00d4004800f0016024c01b81b90c9900de004812b001e009400b80930d3a10e400d86bb0d5600d40028699067607f426a8cd301aa0de413280c10f7628ec80382930b42021a00bc12b05b2005a01ac0350d320094355800900361aec34e80050022035c0fe8ad709a63504635825f1b7e04b41d340358d32009435580090d3a04ac21c8035001e2b5c04984d31dca00dc096825f0ba100de00d86bb00161aac012812b01aa09941d38169055603a404440358d3a1a64004800500361aec01286ab001603540988265035239141d3872500d5006e66986ab004a1a640958009000a2e74001868f05b20b5c06b92ed0036057426684d103922e1c287923b096a084c11085b9298a07540a486d71acd006e0958003001229ec095800305b2002c9f9802505ae50dc97680cf00121a3c3558b9d01aa0ae40e9897b060e0db40d587af01110066078801b0d560e040e984d2802f000c01280d50032061c005800f0d761a7434c82d5002e1aac3488009000a0e9c6df897d03da293c18340198016009400780030d761a7434c82d5002e0fb435580d50012001400c80b3006a0e840248dbe806b000c35d86ab004a002400c922d0166002c159869d0962001414483a7062600d406585b917d2003404a40358d56000c35d8009000a002c01283a70626397c1f680190166003c34e869905aa005c06a82f906690066355800f05aa4bb400186bb00160ae418d802507da1a7434c801701aa002400280350872006401b804984ca0cd201bcaef0b1649ba01ac00f05aa000c35d800b004a1a7400b8015009d006618d843914ba00ac05d84a50099005e97683ed0d5603540048005143e00e4a0281f103ae078c15c831b002e057c0e28a5d01761004252926f1609005e4d894a1113a041426384c30091000e00780090016005c00194050d3a287c0b486ab173a009406a897b0a1e00640508a9a80331aac001800f001250140128b9d007200140af80c1170d000e00b8009000a000c7228019006a06145b39322806b005c00c8009000a000c722800b02d21aac5ce81851c462d9c2b880a105c625ec28780d28033002400280031c8a002c00b81690d562e74669800f004a03542338bd509a214bc1488213162e143c383932303a9000e00580170d321a743558b9d1c464fcc669800f004a002430b827300f203dc32c82b9000604d4059922d149e35046f18339055e3b4c1b78a23202207ac17b8dd6802f1aac5ce83a68007000c0f788be801f0064007869d087200d401b83a7004a0354004800500160c4c34881b901c201640c381b3051a09d400b40598fc6009475686c5035a434201bc035001e1a7421c8025003201a4031816d074e1f8c348803712f61b1428780711d5a06b201bc02501aa002400281870866117414640358016006413882b88033006401280d500120014005806d0566016402d805f02da0c0401a83a10d3a1a6432f87251c92005c0d886e116720b6c1eb814d012204742ad86de806b0c0402c800b056605b402d8025006a091457d809103b21e6a01ac05900160acc0b6805f0063002400283a70fc60c4c3488017063a06cc0d6803100e1009634e812b001200dc50f8d53007200d45c4807304920cac0b1872f02aa04945ce8989098e03cc0528aef004a190c0708102814b00dc0958009171200e401a824902aa01cc0b18125173a262407984c7000a002c1d083130fc6026c34e89a501d901ce01a8037007200246a986990d3e1a7409580050016092493186f302c60e9c0aa8139027a1c940628a1b04e6048c0398b07037901ce2cb84c7016d015e4c48051069e434201ac69d0d3200dc01c8cd30fce00240958a1f0d3e00149f492630656058c09b813d03ca118c7728783006a0b541fa8e1900e500de05f869f0d3a04ac0058009006e4fcc0528e2b016610e415c800f01b203ac86883a701823bac02b93ad0379015e00486ab00ae06b206cce850fc60e840a740c180160ae40958009000a4c6c32b8e452b5a142c58340a581d6002c01b80bf0a4a0a245b08b14806f02fc29280d9006e02943488009000a0a343218015001604c439782890c9a39d477280e121c624cc2128fcc814b036435c86bb017e1a6434f869d0256)))) (q (q (ReplayFast.packedGroup 6 0x2f8c2ce4093801207e2048c009149d022e004819681132f8c17d408797c63f82042cbe3118101fe004868a80f72f8c51340798012332a039c0091c5101c6004824880db0024563406b8fc61a3202cc009064d015e0048e328063003c1b54029801e51fa002c009000a2e6200cc01900d600c40078e030d52064c0b280d5001238a4b2f87df259200a4002878d0e02171c0078009049e38b416e82b9057a0b446b08d72803301640358031001e380c0738e370012597c3ef932d25920354014859909ae01b415b82b906f200fc6a9805700323cc2036c00902f6003c5da814f001238a43a3814680b30354004806b006205ec0078bb52cbe03d43ef92c909120ae415e814f06ce09241d540318fbe003c96480d5001205ec038806d0052016461380d5001252f4714854d075a292c01883d880db00040364071801e2ed419e406d838e01ae026847f0052003c03280d5001205ec03596190b7a4d6c3ef92c9176a0a0c10b406b805211fc2de935b01aa00240bd800f07fe1f7c00280231732109c1d989b48053003c27d807300d61f7c007800900e21dfc06a817f1c060134714817b1aa6317c3558e372d3201b403c802900c20eca03cc071009601e2014c00f2592002400280e30042149c36a8521190a098c01480fa80e701cc03583ac80e701cc041804312d101ce004800f01aa05ec039808b0096089403cc7df001200140078db70c7e0cda039c7df001e01c43bf92c9050501c6007822480db003c1f7807a80d7003c032816f175a324202cc00f00ca05bca8f405387fa215c46582ef0cce27cc05185651096060409987f4806f54c44718813031100b6653802d19d600dc1bc8023009a13a402c806d00b20134274800900d6040401b837900460034038872100e6101c440881506b600340294073801e0f5c0b0813a80e3008c1d6803680b3013427487e7001201ac080803714be2ac41bc800d07ca101c43c885700b101ae011802d00d6305c0048ab9168201d401b8379001a0eb406a8d03076203740dc8c4c80d7008c01b8379009a13a4983806b00db0034004835b19c61adc677406b80124c1c55e87d5006e0de40068a470472103c43c8857009a13a455887e700b3008c539800d001e4b2403f841b1505014e9308ce2806f008c0fa402d8046003412586108047003c011802d0d824b243f3803709aa044a01bc00f00464b243f3802d00a6329c038805319da003c01192c90fce1ec43e78053194e4d3c004800d006e08f4207887d10d2016406d820b02da1fcc12d835f18f10166653800f00464b243e78053269e003411e840f1102205436084d5021601b4ad6402380c6008a01bcab90ed61bac0a280372a8213c455a40238012014c653934f00460f5c03c8637001a312c43c88571102205400792e3017a037445882df00da0afc21682b880470a240078009001a0b94011806b04122474292805880d7003c011915d010a00347e590a700a64d3c84286c105ba0b94144801f1f0602041009099107e531c923922f2135008e00782e50d820b745da8053194e4d3c0048073010e1e0c06b81af276e008c18382bc804702f426a800d0126059c12280230c2201aa043c0d5144901ce0299503027601cc4c140858c5a189c7fd4079801a1024203823d157501ce007879706c23d12038c00d1a0a06dc5a2406b801a0b2a029c00f00121f8c02984f680c71354026405981360dec7c1405397c6003c3f180531e0a046c029cbe3001e51fc20f86a7095e014c1bc8be3001e51fc35080e7062601643f18289001200343a186e51a3a018c3c1809b06f61cd47b18f591c7217e45574063801a12e4a33859919de329c2bb883519d1017e007947480b3003c3a58c4a80af07cc0034051801a34a40288ac680a7003c5e040518ace261a023c05100120264026800f05120adc22b804717260dda023c00901320a240238085001a4d3c50240518076013e00782c88077013401d84ef0012011a01dc4ef0fce003c01d804f28ea1afca908acf1c6e0a9a01dc4ef09d213543f3800f28ea1afca908acf0d4e5bac0069089210e424c8488051051211d447c88f7111e491c01d8f092482177c8454051801a00240368f7f00fe309c6098c03142629ca027c4ef0169013600786c0806f2aec55c8abd15660f9c12085a72b29005600a8e9e805b382400ac03709aa000c00480050d32281c00a82910059003e0e7800e8073063c5c2866311f223ec4478843085637f47e64037806e00340298071007101267eb8eb321d20aa4860403980060af4152800d0d321a7c0048005140e309c1328920806f02cc00a8003006e0a2400680490072421c8488fc921120c144f440498d3200240028003140d00e601c812b269d00e60598015010900de09580b4802b000c095801505760054001812b0012001432b8e45263600dc7118699140e0af41c49365030a0b8c90f4037802a000c00480050d32281c095869d0d721aec15d931b055a0e2200ac00102561a6434e8003033600540454035839e0dfa018c0ff1ef9006600c8731123d006600c834a805b4d3c1bf402b881221f448884a0804b04ac170401b936a2c5200cc1572d35005e79880c71eb10046004817a801f000c1bf400b837256b2001c0030d3204ac01280d5001200140058011002e04c41d081b90d22003c00c93f3173a) (q (ReplayFast.packedGroup 6 0xde400a8009005e0f5c04e864d0066003414d802300a600541bc8009009600fc024803b0a9214cc15c404b80421c1c3c440098536003c01e8ec1001100be02684d50066003414d80230092003c01e8ec100a60de400a8005078e101c43c8857005e0a5c39882bf020d00be1e3804d09aa00140228049010600ac025802f0932024c4fb858f0a1231444a98d1e805f101c43c88571102205402281bf263a02b4040804f021600bc02e81072a12192a015c05b0081002602684d500460014308806d18ae4e4c35486a100be05940248083007a003c04a80d100ae002469486e507ae00ac46a8da680b74c742af405380660af2028c3a7071100ce0268289001a00cc243848905cd00ce006800f05ca0c2404880a30066260200ed02d21621cd471c401580be003c01887e719a6043435486a70046005400e80510112014c05283090122016c019954880a70ae456689ee80a3021c3a14015801a043401180310d52334c00a404f81be03749fa856712a62c4201dc48f006f3b94011401d80760af200ac9b528360a6a002c005009e329a002c17908d6001465c8037001a01140bb8015196900160278ca7003a038c0978005030a1cac01b8179001a011403b87e7002a021465a8c3f01be136493086a5101e215c050825b06ea0de49ce404f821a00da00ec005030a00dc122804f0fca51a4a338ead1b3a12e44de885d074217ec00e404f806e4c1c006804f03a2243a027c95b006d001601b8005048a013c2fd8ca6809f31c401b8005008a05d40bc8051187e0374006804f28d23ab401084d502ae01f2027c179006e00140228077046e4c1c6608c71197e1f440be895b03a100160bc8051187e0374638803700c601342778ca700a600dc02684ef194e038c0bc8051187e037463883631976068c0278005197e01c4022404f806e0d8c0718cbb034614740bc8051187e0374027405381c60034010804502ea054c03e4051811a00da027cc7103be0834022403780d632f4027804511c2207401b8cbf14a231c4202804b004100de0bc8037009232d40068cbd014e08fc02788e310264984022806f276600bc46e88a910ae0a2406f846b13b227740289387166a027c492805280a301140bc8037009232d40068cbd014e08fc02788e310264984235800f187e43948718627060621b4816826b18e1013e0bc8cbd006e029c0c68050806f013c0bc8cbd194e32fc26e818d11c6204c11f800d008a01ac03b803701f225bc06d80dd0fe630fa035c04502f232f411f800d00e6025c653806b09ba32fc5258036812f01cc0228179197a08fc00680a7009232d4930881311c654c4028ccbf02f232f4053823f001e07fc2f58cc10b32014406880970eb6166a035c04502f232f40068ca7000a3304121806a814f01246b14097914215ba046c7e70109014637a86fb001e014200ac4e90029022e00f80c28113003c2134085801e4b22041c00f1769020608480ac80ff35ec1c9407d846e0642039c07d02f101c61fd823080d701dc0874057801e13ea025c7e3001e0b3a015c38700550126273804c802f001c16e4003800e000c04b4007801a039c00380d5003e005c38380d2802f005c02b804d00c2039c00380d503e6007c024804b0aa9015e02684d501ce005c00180570536020c4784057805a008c1d4404b874e3bac4bf89808093001c00f81f30aba15540f3805709be01240b5804b0915015e05782b51a9e4902025c58b11ae05aa024c0830109005e00880170912013200bc00703ce076c00880170073033c15c80030d82039c273818b01160e9a00bc0e7075900460088017004602346084011800e07cc00f804b03b6079c2358247242a51ec2ab860b002227bc00bc08300f1004611183290ad215ac0138088800f000c1698011001a001c02b8017014e0ae401189ef159a0db40e683ff00e1005e00380110046003400380570535001e00680110512030c169800300321b040738bb52cbe018400b807f014e001c05980ab0b2a1264024401788d6056400b87070a4a2e1401c86471645005e001965f08d600fc02085cf152e005c874806b1fad001e03f846b06f2001c15980cd091204a2035c081069a465a008c00d00210156248800309de02cc24740118002030c03980b11faa004403589ef000606ec0ac91cf1082223c0698055091e35845b680fb02b613cc090406b81623f54061801100020b4c035805515fe071c4fa406b80020a6a02ac003037642c402a8e831e8e049c7b1405589fe14942a88eb1051e40b2008c0031faa06ec058806b0002030c1698073002201fc053804b1b7a02a402a80b5016e11ac9ad853f1ebe080441d90e7205a439482a90e3023e436a05bc0031d6202dc2418c10816f434481690c921ca0a7487140b584a61c0c57f40b3814e02ac03f811080ab0004035804b1b7a3f5405880c300aa0064059405593de2db47af814b0ffe208c0a880548167029c055807f00d60004001849109de0442058c001011901ae000808d001a030c03582051b72005a035c00d01860b4c001807f014e012c055839700d6038c60f80b10a8a164461185a505ea30a2058d0e51faa3d7c82a90e70ce203f2035c00d21c101465f1806a8013002402840a780121f82052c0092ae9028e00481a681430024053409b8012082204ccbe31631025e004824e812b) (ReplayFast.packedGroup 4 0x3c045800706120164048801714ca335c4ce80110012010c1598091133a01e40268059000e002c02f801308fa0e0401080e50a3e1e82005c0090016006c04582bc803700240058035003e000a008c031048a1b34b4e400b80160034292801b001201341cd8047004626d40088f5f21420d1c7ea401b8012013403084890512006a010c04306120e6c03d401da3223bb4154901a80170034005808f0012002c003809b009a002400e8061007a3ac47ea82a9217d0076004805f004627bc15c931b00d2009c04c401583d2077401c400b801a002c0e3800880170a6c01140098012002c0068009006a0acc9ca8015011a01341448013090e0b9a00ac01500123f940dc8050802b00540048a930171005600486ad009a2a7424480a48013003c00690e5002a002400682892192270c7ea4015801a3c3a004c009009a00cc00688b713de008c0248014801300cc0048015009a012425f8036802b1a5400782de8013014c006803300be0a6c01180090dca186401f8021140609e46b74009801a003c00a800921c9005602684d50066003414d8023009200ec21f805306f200542cc864d003a035400289790e62315c6868d29166a59bc6bb401d8066014c01d800d0536008c3268049007a0a24487803f0a82153c299801c801300cc006803b00a6))) (q (ReplayFast.packedGroup 3 0x22003c00f0d2a0b7c001c0070003000c0004007809a001c032800980060eb2003c067009a13540478003038e003414d802d07160dfa001c035000e0024005935b0046000c1b2400780060024003800b00320134144846b09de01840088041013601541794011809a002403084ef0092000c003800b0032020c01e801100fe00ac00e401180120054001c009000e002c02680190106000c02484ef00fe0044a86801302820092009c04d000613bc00580090032001c024807f01060044a86808b00be229428f88b480230024003804d0006012403f84ef08d6002c9e1801901060a2401582f28007002400182b30086) (q (ReplayFast.packedGroup 1 0x18cc03a83ce800f114c7ea4005800a000c00782e4800b001400384bf0099001600380490002002400683d719a600140ca85b68013023c00386ab0052) (ReplayFast.packedGroup 0 0x2011400680050006003c0038eb121923c3c7ea90e51386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37730 : (runProg 6 (evenMask 217) (s37730,get4 s37730 0) p37730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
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
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h76 h82 h86 h88 h90 h96 h102 h108 h116 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R (R (R Z7252 u44 44) u82 82) u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z727 15),Z4576,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5254,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),(R (R Z6474 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z165,Z3618,(R Z7499 u88 88),Z165⟩,⟨Z965,(R Z4802 u96 96),Z965,Z965⟩,⟨(R Z1840 u44 44),(R (R Z5620 u38 38) u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2743 113),(R Z6731 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z366,Z3813,Z7596,Z366⟩,⟨Z1187,(R Z4927 u76 76),Z1187,Z1187⟩,⟨Z2104,Z5784,Z2104,Z2104⟩,⟨Z3008,(R (R (R Z6912 u44 44) u82 82) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z555 79),(R Z4148 u96 96),Z7765,(R u79 Z555 79)⟩,⟨(R u26 Z1398 26),(R (R Z5093 u38 38) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2319,Z6139,Z2319,Z2319⟩,⟨Z3211,Z7121,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,(R (R (R Z7286 u44 44) u82 82) u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R (R Z4620 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5279 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),Z6548,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3665,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u1 Z201 1)⟩,⟨Z982,(R Z4851 u96 96),Z982,Z982⟩,⟨(R Z1896 u38 38),(R (R Z5679 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,(R Z6763 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z402 u88 88),Z3875,Z7642,(R Z402 u88 88)⟩,⟨(R Z1283 u90 90),(R Z4990 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2134,(R (R Z5806 u38 38) u102 102),Z2134,Z2134⟩,⟨(R u127 Z3051 127),(R (R Z7004 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4222,(R (R Z7810 u44 44) u108 108),(R u15 Z621 15)⟩,⟨Z1429,(R Z5138 u96 96),Z1429,Z1429⟩,⟨Z2354,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2354,Z2354⟩,⟨(R u63 Z3234 63),(R (R Z7158 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R (R Z7348 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u15 Z768 15),(R Z4734 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1770,(R Z5456 u96 96),Z1770,Z1770⟩,⟨(R (R Z2593 u82 82) u116 116),Z6626,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z258,Z3701,(R Z7535 u88 88),Z258⟩,⟨Z1037,(R (R Z4869 u38 38) u102 102),Z1037,Z1037⟩,⟨Z2006,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2006,Z2006⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),Z6820,(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4012,(R (R Z7681 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u26 Z1302 26),(R Z5017 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2168,Z5864,Z2168,Z2168⟩,⟨Z3110,(R Z7049 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z676,Z4454,Z676,Z676⟩,⟨Z1481,(R (R Z5160 u38 38) u102 102),Z1481,Z1481⟩,⟨Z2390,(R (R Z6330 u44 44) u108 108),Z2390,Z2390⟩,⟨(R u127 Z3256 127),(R Z7190 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R (R Z7429 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z935,(R (R Z4759 u38 38) u102 102),Z935,Z935⟩,⟨Z1812,Z5490,Z1812,Z1812⟩,⟨(R Z2669 u56 56),(R (R Z6682 u44 44) u108 108),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u15 Z320 15),Z3760,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u15 Z320 15)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4894,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5752 u96 96),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u113 Z2958 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z503,(R (R Z4078 u76 76) u96 96),(R (R Z7726 u44 44) u108 108),Z503⟩,⟨Z1369,(R Z5046 u76 76),Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z6016,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7091 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,(R Z4522 u96 96),Z708,Z708⟩,⟨(R u26 Z1507 26),Z5192,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6407,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7217 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z7256 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R (R Z4592 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1628,(R Z5262 u96 96),Z1628,Z1628⟩,⟨(R u49 Z2524 49),Z6494,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z179,Z3633,(R Z7503 u88 88),Z179⟩,⟨Z970,Z4806,Z970,Z970⟩,⟨Z1857,Z5642,Z1857,Z1857⟩,⟨Z2753,Z6740,Z2753,Z2753⟩⟩,⟨⟨Z377,Z3830,Z7617,Z377⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z4935 u76 76),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2110,(R (R Z5790 u38 38) u102 102),Z2110,Z2110⟩,⟨(R Z3015 u90 90),(R Z6947 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z567,Z4160,Z7774,Z567⟩,⟨Z1402,Z5098,Z1402,Z1402⟩,⟨Z2329,(R (R Z6152 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3220,(R (R Z7132 u44 44) u108 108),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R Z7308 u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z755 79),Z4648,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1735 u38 38),(R (R Z5284 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2543 49),Z6566,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R Z7521 u88 88),(R u65 Z221 65)⟩,⟨Z986,(R Z4855 u96 96),Z986,Z986⟩,⟨(R Z1919 u102 102),(R Z5709 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6794 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z406,Z3881,(R Z7649 u116 116),Z406⟩,⟨(R u26 Z1289 26),(R Z5001 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2142,(R (R Z5812 u38 38) u102 102),Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R (R Z7027 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z643,Z4246,(R (R (R Z7824 u44 44) u108 108) u116 116),Z643⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5142 u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2361,(R (R Z6222 u82 82) u116 116),Z2361,Z2361⟩,⟨(R u63 Z3239 63),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,Z7368,(R u65 Z66 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4742 u38 38) u76 76) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1789,(R Z5463 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2598 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3708,(R (R (R Z7541 u44 44) u88 88) u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1052 86),(R (R Z4874 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2015,(R Z5731 u96 96),Z2015,Z2015⟩,⟨Z2912,Z6830,Z2912,Z2912⟩⟩,⟨⟨Z455,Z4026,(R (R Z7700 u44 44) u108 108),Z455⟩,⟨(R u26 Z1306 26),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2172,(R (R Z5934 u44 44) u108 108),Z2172,Z2172⟩,⟨(R (R Z3122 u108 108) u116 116),Z7060,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z691,(R Z4470 u96 96),Z691,Z691⟩,⟨Z1492,Z5168,Z1492,Z1492⟩,⟨Z2397,(R Z6360 u88 88),Z2397,Z2397⟩,⟨(R u127 Z3260 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z7453,(R u65 Z130 65)⟩,⟨Z941,Z4764,Z941,Z941⟩,⟨Z1817,Z5505,Z1817,Z1817⟩,⟨(R Z2673 u56 56),(R (R Z6687 u44 44) u108 108),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u79 Z335 79),Z3764,(R (R Z7561 u88 88) u116 116),(R u79 Z335 79)⟩,⟨Z1130,Z4900,Z1130,Z1130⟩,⟨(R u120 Z2064 120),(R (R Z5756 u38 38) u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2977,Z6865,Z2977,Z2977⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7738 u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨Z1376,(R Z5053 u76 76),Z1376,Z1376⟩,⟨Z2229,(R Z6034 u82 82),Z2229,Z2229⟩,⟨Z3175,Z7096,Z3175,Z3175⟩⟩,⟨⟨Z712,(R Z4537 u96 96),Z712,Z712⟩,⟨Z1516,(R (R Z5213 u38 38) u102 102),Z1516,Z1516⟩,⟨(R Z2475 u44 44),Z6420,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3317,(R (R Z7224 u82 82) u116 116),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3394,(R (R (R Z7273 u44 44) u82 82) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R (R Z4596 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,(R (R Z5268 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2528 113),(R (R Z6516 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3641,(R (R Z7509 u88 88) u116 116),(R Z188 u76 76)⟩,⟨Z974,(R (R Z4829 u38 38) u102 102),Z974,Z974⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5656 u96 96),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6747,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z383,Z3860,(R (R Z7626 u44 44) u108 108),Z383⟩,⟨(R u26 Z1236 26),(R Z4958 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2116,(R (R Z5795 u38 38) u102 102),Z2116,Z2116⟩,⟨(R u63 Z3023 63),(R Z6955 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4176,(R (R Z7787 u44 44) u108 108),(R Z587 u44 44)⟩,⟨(R u26 Z1406 26),(R (R Z5118 u38 38) u102 102),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2343,(R Z6192 u82 82),Z2343,Z2343⟩,⟨Z3224,(R (R Z7140 u44 44) u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R Z7318 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4678,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1753,Z5302,Z1753,Z1753⟩,⟨(R u49 Z2547 49),(R (R Z6584 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3686,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u65 Z232 65)⟩,⟨Z990,Z4860,Z990,Z990⟩,⟨Z1977,(R Z5715 u96 96),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z3976 u76 76),(R (R Z7662 u44 44) u108 108),(R u1 Z421 1)⟩,⟨(R u26 Z1293 26),(R (R Z5005 u76 76) u96 96),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2146,Z5827,Z2146,Z2146⟩,⟨Z3082,(R (R Z7039 u82 82) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z648 79),Z4354,(R (R Z7836 u44 44) u108 108),(R u79 Z648 79)⟩,⟨Z1452,(R (R Z5148 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2375,(R Z6240 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3248 127),(R Z7171 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z88,Z3519,(R (R (R Z7389 u44 44) u108 108) u116 116),Z88⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4747 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1798,(R (R Z5473 u38 38) u102 102),Z1798,Z1798⟩,⟨(R u113 Z2633 113),Z6670,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z284,Z3724,(R (R (R Z7547 u44 44) u88 88) u108 108),Z284⟩,⟨Z1075,Z4883,Z1075,Z1075⟩,⟨Z2028,(R Z5739 u96 96),Z2028,Z2028⟩,⟨(R u113 Z2940 113),(R Z6836 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z471 26),Z4036,(R (R Z7713 u44 44) u108 108),(R u26 Z471 26)⟩,⟨(R u26 Z1310 26),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2182,(R Z5976 u88 88),Z2182,Z2182⟩,⟨(R u63 Z3127 63),Z7080,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z695,Z4498,Z695,Z695⟩,⟨Z1496,Z5176,Z1496,Z1496⟩,⟨Z2401,(R (R (R Z6381 u44 44) u88 88) u108 108),Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R (R Z7207 u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z152,Z3591,(R (R Z7482 u44 44) u108 108),Z152⟩,⟨Z951,(R Z4773 u96 96),Z951,Z951⟩,⟨Z1822,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1822,Z1822⟩,⟨(R u49 Z2707 49),Z6710,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,(R (R Z7565 u88 88) u116 116),(R u79 Z344 79)⟩,⟨Z1155,(R (R Z4910 u76 76) u96 96),Z1155,Z1155⟩,⟨Z2074,Z5763,Z2074,Z2074⟩,⟨(R u26 Z2984 26),(R (R Z6877 u44 44) u108 108),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4118 u76 76),Z7750,(R u15 Z513 15)⟩,⟨Z1389,Z5066,Z1389,Z1389⟩,⟨(R Z2238 u108 108),(R (R Z6082 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3199,(R (R Z7102 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z716,(R Z4546 u96 96),Z716,Z716⟩,⟨Z1536,(R Z5236 u96 96),Z1536,Z1536⟩,⟨(R Z2479 u44 44),(R (R Z6432 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3322,(R (R Z7235 u82 82) u116 116),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R Z7279 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R (R Z4606 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5275,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6538,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3651,(R Z7513 u88 88),(R Z192 u76 76)⟩,⟨Z978,Z4845,Z978,Z978⟩,⟨Z1886,Z5671,Z1886,Z1886⟩,⟨(R u120 (R u86 Z2783 86) 120),(R Z6752 u82 82),(R u120 (R u86 Z2783 86) 120),(R u120 (R u86 Z2783 86) 120)⟩⟩,⟨⟨Z394,Z3866,Z7636,Z394⟩,⟨Z1274,(R Z4965 u76 76),Z1274,Z1274⟩,⟨Z2128,(R (R Z5800 u38 38) u102 102),Z2128,Z2128⟩,⟨(R u63 Z3037 63),Z6985,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4202,(R Z7795 u116 116),(R Z591 u44 44)⟩,⟨Z1411,Z5130,Z1411,Z1411⟩,⟨Z2348,(R Z6211 u82 82),Z2348,Z2348⟩,⟨Z3228,Z7150,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,Z7332,(R u1 Z41 1)⟩,⟨(R u15 Z764 15),Z4706,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1761 u102 102),Z5449,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2551 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3691,(R Z7530 u88 88),(R u65 Z239 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4864,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2001,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2001,Z2001⟩,⟨(R u120 Z2888 120),(R (R Z6813 u44 44) u108 108),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3998,Z7677,(R u65 Z437 65)⟩,⟨(R u26 Z1297 26),(R (R Z5010 u76 76) u96 96),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2156,Z5848,Z2156,Z2156⟩,⟨(R Z3095 u44 44),(R Z7044 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4426 u96 96),(R (R (R Z7847 u44 44) u108 108) u116 116),(R u79 Z659 79)⟩,⟨Z1471,Z5155,Z1471,Z1471⟩,⟨Z2381,(R (R Z6276 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u127 Z3252 127),(R Z7177 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3543,(R (R Z7408 u88 88) u116 116),(R u65 Z115 65)⟩,⟨(R Z887 u22 22),Z4753,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1808,(R (R Z5479 u38 38) u102 102),Z1808,Z1808⟩,⟨(R Z2645 u116 116),(R (R Z6676 u44 44) u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z295 u102 102),Z3745,(R Z7551 u88 88),(R Z295 u102 102)⟩,⟨(R u86 Z1122 86),Z4889,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2037,(R Z5745 u96 96),Z2037,Z2037⟩,⟨(R u113 Z2952 113),Z6844,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u26 Z476 26),Z4048,(R (R Z7718 u44 44) u108 108),(R u26 Z476 26)⟩,⟨Z1362,(R Z5035 u76 76),Z1362,Z1362⟩,⟨(R Z2186 u108 108),Z6008,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7085 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z704,(R (R (R Z4517 u38 38) u96 96) u102 102),Z704,Z704⟩,⟨(R u26 Z1501 26),Z5183,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6396 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z160,Z3614,(R Z7492 u88 88),Z160⟩,⟨Z961,Z4779,Z961,Z961⟩,⟨Z1830,(R (R Z5608 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u113 Z2732 113),Z6719,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z356,Z3799,Z7577,Z356⟩,⟨(R Z1177 u88 88),(R Z4920 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2083,Z5773,Z2083,Z2083⟩,⟨Z2997,Z6891,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z525 15),Z4132,Z7758,(R u15 Z525 15)⟩,⟨Z1394,Z5072,Z1394,Z1394⟩,⟨Z2300,(R Z6102 u82 82),Z2300,Z2300⟩,⟨Z3203,Z7108,Z3203,Z3203⟩⟩,⟨⟨Z720,(R (R Z4554 u38 38) u102 102),Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5245,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2503 u108 108),Z6454,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3327,(R Z7244 u82 82),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R Z7253 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z730 15),Z4584,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5258 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),(R (R Z6475 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z173,Z3619,(R Z7500 u88 88),Z173⟩,⟨Z966,Z4803,Z966,Z966⟩,⟨Z1845,(R (R Z5621 u38 38) u102 102),Z1845,Z1845⟩,⟨(R u113 Z2744 113),(R Z6734 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z369,Z3816,Z7604,Z369⟩,⟨Z1188,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1188,Z1188⟩,⟨Z2105,Z5785,Z2105,Z2105⟩,⟨Z3012,(R Z6913 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z556 79),Z4152,(R Z7766 u116 116),(R u79 Z556 79)⟩,⟨Z1399,Z5094,Z1399,Z1399⟩,⟨Z2326,Z6147,Z2326,Z2326⟩,⟨Z3214,(R (R Z7123 u44 44) u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3445,(R (R Z7290 u82 82) u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z752 79),Z4634,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,(R (R Z5280 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2540 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3666,(R Z7518 u88 88),(R u1 Z211 1)⟩,⟨Z983,(R Z4852 u96 96),Z983,Z983⟩,⟨Z1911,Z5692,Z1911,Z1911⟩,⟨(R u63 Z2824 63),Z6767,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z403 u88 88),Z3878,Z7643,(R Z403 u88 88)⟩,⟨(R Z1285 u90 90),(R (R Z4991 u76 76) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2135,(R (R Z5807 u38 38) u102 102),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R (R Z7017 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4230,(R (R Z7811 u44 44) u108 108),(R u15 Z622 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5139 u38 38) u96 96) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2355,(R Z6218 u82 82),Z2355,Z2355⟩,⟨(R u63 Z3235 63),Z7159,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R Z7350 u116 116),(R u65 Z62 65)⟩,⟨(R u79 Z786 79),(R Z4739 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1783,(R Z5457 u96 96),Z1783,Z1783⟩,⟨Z2594,Z6628,Z2594,Z2594⟩⟩,⟨⟨(R Z268 u22 22),Z3703,(R (R Z7536 u88 88) u116 116),(R Z268 u22 22)⟩,⟨(R Z1046 u22 22),(R (R Z4870 u38 38) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2007,(R Z5726 u96 96),Z2007,Z2007⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6822,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4014 u38 38) u102 102),(R (R Z7692 u44 44) u108 108),(R u65 Z449 65)⟩,⟨(R u26 Z1303 26),(R Z5019 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2169,Z5865,Z2169,Z2169⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7050 u82 82) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z688,Z4456,Z688,Z688⟩,⟨Z1483,(R (R Z5161 u38 38) u102 102),Z1483,Z1483⟩,⟨Z2393,(R (R Z6332 u44 44) u108 108),Z2393,Z2393⟩,⟨(R u127 Z3257 127),(R Z7191 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,Z7433,(R u65 Z127 65)⟩,⟨Z936,Z4760,Z936,Z936⟩,⟨Z1813,Z5495,Z1813,Z1813⟩,⟨(R Z2670 u56 56),(R (R Z6683 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u79 Z328 79),Z3761,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u79 Z328 79)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4896,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5753 u38 38) u102 102),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2961,(R Z6853 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4079 u76 76) u96 96),(R Z7727 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1370,(R Z5047 u76 76),Z1370,Z1370⟩,⟨(R Z2211 u44 44),(R Z6018 u116 116),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z709,(R Z4524 u96 96),Z709,Z709⟩,⟨Z1510,Z5209,Z1510,Z1510⟩,⟨Z2454,Z6410,Z2454,Z2454⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7218 u82 82),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u1 Z15 1)⟩,⟨(R u15 Z735 15),(R (R Z4593 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,(R Z5264 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2525 113),Z6504,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z180,Z3635,(R Z7504 u88 88),Z180⟩,⟨Z971,Z4811,Z971,Z971⟩,⟨(R (R Z1865 u108 108) u116 116),Z5649,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6743 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z378,Z3847,(R (R Z7618 u44 44) u108 108),Z378⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z4955 u76 76) u96 96),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2112,(R (R Z5791 u38 38) u102 102),Z2112,Z2112⟩,⟨(R Z3016 u90 90),(R Z6948 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z576,Z4164,(R (R Z7777 u44 44) u108 108),Z576⟩,⟨Z1403,Z5100,Z1403,Z1403⟩,⟨Z2338,(R Z6174 u82 82),Z2338,Z2338⟩,⟨Z3221,Z7133,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R Z7309 u88 88),(R u65 Z34 65)⟩,⟨(R u79 Z757 79),Z4656,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1736,Z5288,Z1736,Z1736⟩,⟨(R u49 Z2544 49),Z6568,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3682,(R Z7522 u88 88),(R u65 Z225 65)⟩,⟨Z987,(R Z4857 u96 96),Z987,Z987⟩,⟨(R Z1920 u102 102),(R Z5710 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6795 u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3931 u96 96),Z7651,(R u1 Z411 1)⟩,⟨(R u26 Z1290 26),(R (R Z5002 u76 76) u96 96),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2143,(R (R Z5813 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4250,(R (R Z7826 u44 44) u108 108),(R u79 Z645 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5144 u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2364,(R Z6226 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,Z7375,(R u65 Z68 65)⟩,⟨Z811,(R Z4743 u76 76),Z811,Z811⟩,⟨Z1791,(R (R Z5464 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u49 Z2608 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3716,(R (R Z7543 u88 88) u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1053 86),(R (R Z4875 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2016,(R Z5734 u96 96),Z2016,Z2016⟩,⟨(R u49 Z2920 49),Z6832,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z4028,Z7701,Z459⟩,⟨(R u26 Z1307 26),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2179,Z5954,Z2179,Z2179⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7063 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z692,Z4474,Z692,Z692⟩,⟨Z1493,Z5170,Z1493,Z1493⟩,⟨(R Z2398 u102 102),(R Z6362 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3261 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z139,Z3578,Z7466,Z139⟩,⟨Z948,Z4766,Z948,Z948⟩,⟨Z1818,Z5508,Z1818,Z1818⟩,⟨Z2700,(R (R Z6688 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z340 79),Z3765,(R Z7562 u88 88),(R u79 Z340 79)⟩,⟨Z1150,Z4903,Z1150,Z1150⟩,⟨Z2065,(R (R Z5757 u38 38) u102 102),Z2065,Z2065⟩,⟨(R u26 Z2978 26),(R Z6866 u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4106 u76 76),Z7740,(R Z510 u90 90)⟩,⟨Z1381,(R Z5062 u96 96),Z1381,Z1381⟩,⟨Z2230,(R Z6035 u82 82),Z2230,Z2230⟩,⟨Z3177,Z7097,Z3177,Z3177⟩⟩,⟨⟨Z713,(R Z4538 u96 96),Z713,Z713⟩,⟨(R u26 Z1519 26),Z5215,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2476 u44 44),Z6426,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3318,(R Z7226 u82 82),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R Z7274 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R (R Z4600 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5269,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6520,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3642,(R Z7510 u88 88),(R Z189 u76 76)⟩,⟨Z975,(R Z4838 u96 96),Z975,Z975⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5659 u96 96),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6748 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z386,Z3861,(R Z7631 u116 116),Z386⟩,⟨(R u26 Z1241 26),(R Z4960 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2119,(R (R Z5796 u38 38) u102 102),Z2119,Z2119⟩,⟨(R u63 Z3024 63),(R (R Z6966 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4182,(R (R (R Z7788 u44 44) u108 108) u116 116),(R Z588 u44 44)⟩,⟨(R u26 Z1407 26),(R Z5127 u96 96),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2344,(R Z6194 u82 82),Z2344,Z2344⟩,⟨Z3225,Z7143,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R Z7319 u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z761 15),Z4680,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1758,Z5308,Z1758,Z1758⟩,⟨(R u49 Z2548 49),Z6598,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3688,(R Z7527 u88 88),(R u65 Z233 65)⟩,⟨Z1004,Z4861,Z1004,Z1004⟩,⟨Z1978,(R Z5716 u96 96),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R Z6802 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3978,Z7665,(R u1 Z424 1)⟩,⟨(R u26 Z1294 26),(R (R Z5006 u76 76) u96 96),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2153,Z5833,Z2153,Z2153⟩,⟨Z3086,(R Z7040 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),Z4356,Z7839,(R u79 Z656 79)⟩,⟨Z1468,Z5150,Z1468,Z1468⟩,⟨Z2377,Z6256,Z2377,Z2377⟩,⟨(R u127 Z3249 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R Z7400 u88 88),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4749 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1799,(R (R Z5474 u38 38) u102 102),Z1799,Z1799⟩,⟨(R u113 Z2634 113),Z6672,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3733,(R Z7548 u88 88),(R u86 Z285 86)⟩,⟨(R u86 Z1110 86),Z4884,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2029,(R Z5741 u96 96),Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6839,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,Z4042,Z7714,Z472⟩,⟨(R u26 Z1311 26),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2183 u108 108),Z5978,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7082 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,Z4510,Z697,Z697⟩,⟨Z1497,Z5177,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7208 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z156,Z3595,(R Z7489 u88 88),Z156⟩,⟨Z952,Z4774,Z952,Z952⟩,⟨Z1824,(R Z5604 u96 96),Z1824,Z1824⟩,⟨(R u49 Z2719 49),Z6713,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,(R Z7566 u88 88),(R u79 Z346 79)⟩,⟨Z1167,(R Z4911 u76 76),Z1167,Z1167⟩,⟨(R u120 Z2075 120),Z5764,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2986,(R Z6882 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z517 15),Z4122,(R Z7751 u116 116),(R u15 Z517 15)⟩,⟨Z1390,Z5067,Z1390,Z1390⟩,⟨(R Z2240 u108 108),(R (R Z6083 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3200,(R Z7104 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z717,(R Z4548 u96 96),Z717,Z717⟩,⟨(R u86 Z1546 86),Z5237,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2495,Z6434,Z2495,Z2495⟩,⟨Z3324,(R Z7237 u82 82),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R (R Z4608 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5276,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6540,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3654,(R Z7514 u88 88),(R Z193 u76 76)⟩,⟨Z979,Z4848,Z979,Z979⟩,⟨(R Z1892 u38 38),(R (R Z5673 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u120 Z2790 120),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z397,Z3868,(R (R Z7638 u44 44) u108 108),Z397⟩,⟨Z1277,(R (R Z4980 u76 76) u96 96),Z1277,Z1277⟩,⟨Z2130,(R (R Z5801 u38 38) u102 102),Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R (R Z6987 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,(R Z4210 u96 96),(R (R Z7798 u44 44) u108 108),Z618⟩,⟨Z1412,Z5132,Z1412,Z1412⟩,⟨Z2349,(R Z6212 u82 82),Z2349,Z2349⟩,⟨Z3229,(R (R Z7153 u44 44) u108 108),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R (R Z7338 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4714,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1762,Z5453,Z1762,Z1762⟩,⟨(R u113 Z2572 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z244,Z3694,(R Z7531 u88 88),Z244⟩,⟨(R (R Z1021 u88 88) u116 116),Z4866,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2002,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2002,Z2002⟩,⟨(R u120 Z2899 120),Z6817,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4002,(R (R Z7678 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R u26 Z1298 26),(R (R Z5011 u76 76) u96 96),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2160 u44 44),Z5852,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3096 u44 44),(R Z7046 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4430,(R (R Z7848 u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1478,(R (R Z5157 u38 38) u102 102),Z1478,Z1478⟩,⟨Z2384,Z6280,Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,Z7411,(R u65 Z116 65)⟩,⟨Z917,Z4756,Z917,Z917⟩,⟨Z1809,(R (R Z5480 u38 38) u102 102),Z1809,Z1809⟩,⟨Z2661,(R (R (R Z6678 u44 44) u108 108) u116 116),Z2661,Z2661⟩⟩,⟨⟨Z300,Z3756,(R (R (R Z7552 u44 44) u88 88) u108 108),Z300⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4890,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2039,(R Z5746 u96 96),Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R Z6845 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4050 u76 76),(R (R Z7723 u44 44) u108 108),(R u26 Z478 26)⟩,⟨Z1363,(R Z5038 u76 76),Z1363,Z1363⟩,⟨Z2187,(R (R Z6010 u44 44) u108 108),Z2187,Z2187⟩,⟨(R u127 Z3153 127),(R Z7086 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,(R (R (R Z4518 u38 38) u96 96) u102 102),Z705,Z705⟩,⟨Z1503,Z5186,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6398 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z161,Z3615,(R Z7494 u88 88),Z161⟩,⟨Z962,Z4780,Z962,Z962⟩,⟨Z1831,Z5613,Z1831,Z1831⟩,⟨(R u113 Z2733 113),Z6720,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z359,Z3800,(R (R Z7583 u44 44) u108 108),Z359⟩,⟨(R Z1179 u88 88),(R Z4922 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2084,Z5775,Z2084,Z2084⟩,⟨Z3002,Z6894,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z531 15),Z4138,(R (R Z7759 u44 44) u108 108),(R u15 Z531 15)⟩,⟨(R u26 Z1395 26),Z5090,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2312,Z6110,Z2312,Z2312⟩,⟨Z3208,Z7112,Z3208,Z3208⟩⟩,⟨⟨Z721,(R (R Z4556 u38 38) u102 102),Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5247 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2505 u108 108),Z6458,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3328,(R Z7246 u82 82),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,(R (R Z7254 u82 82) u116 116),(R u1 Z6 1)⟩,⟨(R u15 Z731 15),Z4586,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1621,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1621,Z1621⟩,⟨(R u49 Z2521 49),(R (R Z6476 u44 44) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨Z174,Z3620,(R Z7501 u88 88),Z174⟩,⟨Z967,(R (R Z4804 u38 38) u102 102),Z967,Z967⟩,⟨Z1848,(R (R Z5623 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u113 Z2745 113),Z6735,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z372,Z3817,(R (R Z7607 u44 44) u108 108),Z372⟩,⟨Z1190,(R Z4930 u76 76),Z1190,Z1190⟩,⟨Z2107,Z5788,Z2107,Z2107⟩,⟨(R Z3013 u90 90),(R (R Z6927 u44 44) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4154 u38 38) u102 102),(R Z7767 u116 116),(R u79 Z557 79)⟩,⟨Z1400,Z5095,Z1400,Z1400⟩,⟨Z2327,(R (R Z6150 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3215,Z7127,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R (R Z7291 u82 82) u116 116),(R u65 Z30 65)⟩,⟨(R u79 Z753 79),Z4636,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1733 u38 38),(R (R Z5281 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2541,(R (R Z6552 u44 44) u108 108),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z212 1),Z3668,(R (R Z7519 u88 88) u116 116),(R u1 Z212 1)⟩,⟨Z984,(R Z4853 u96 96),Z984,Z984⟩,⟨Z1912,Z5704,Z1912,Z1912⟩,⟨(R u63 Z2826 63),(R Z6776 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z404 u88 88),Z3879,Z7646,(R Z404 u88 88)⟩,⟨(R Z1286 u90 90),(R (R (R Z4993 u38 38) u76 76) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2136,(R (R Z5809 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u127 Z3057 127),Z7018,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4234,(R (R Z7818 u44 44) u108 108),(R u15 Z630 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5140 u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2358,(R Z6219 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3236 63),Z7162,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7352,(R u65 Z63 65)⟩,⟨(R u79 Z788 79),(R (R Z4740 u76 76) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1786,(R Z5460 u96 96),Z1786,Z1786⟩,⟨(R u49 Z2596 49),(R (R Z6635 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3704,(R Z7537 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1048 u22 22),(R (R Z4871 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2009,(R Z5728 u96 96),Z2009,Z2009⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),(R (R Z6824 u44 44) u108 108),(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4016 u38 38) u102 102),Z7693,(R u65 Z450 65)⟩,⟨(R u26 Z1304 26),(R Z5020 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2170,Z5871,Z2170,Z2170⟩,⟨(R Z3119 u116 116),(R Z7052 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z689,Z4464,Z689,Z689⟩,⟨Z1490,(R (R Z5163 u38 38) u102 102),Z1490,Z1490⟩,⟨(R Z2395 u102 102),Z6346,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3258 127),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z7443,(R u65 Z128 65)⟩,⟨Z937,Z4761,Z937,Z937⟩,⟨Z1814,Z5499,Z1814,Z1814⟩,⟨Z2671,(R (R Z6684 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u79 Z331 79),Z3762,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u79 Z331 79)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4897,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2061,(R (R Z5754 u38 38) u102 102),Z2061,Z2061⟩,⟨Z2965,Z6855,Z2965,Z2965⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4080 u76 76) u96 96),Z7734,(R Z507 u76 76)⟩,⟨Z1371,(R Z5049 u76 76),Z1371,Z1371⟩,⟨(R Z2212 u44 44),Z6028,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3165 127),(R Z7093 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,(R Z4530 u96 96),Z710,Z710⟩,⟨(R u26 Z1512 26),(R Z5211 u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2468,Z6412,Z2468,Z2468⟩,⟨(R u127 Z3296 127),(R Z7220 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R Z7264 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z741 15),(R (R Z4594 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1630,(R Z5266 u96 96),Z1630,Z1630⟩,⟨(R u113 Z2526 113),Z6512,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z183,Z3637,(R Z7505 u88 88),Z183⟩,⟨Z972,Z4812,Z972,Z972⟩,⟨(R Z1867 u116 116),(R Z5653 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2775 u22 22) u56 56),Z6744,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z379,Z3854,(R (R Z7623 u44 44) u108 108),Z379⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z4956 u76 76),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2113,(R (R Z5792 u38 38) u102 102),Z2113,Z2113⟩,⟨(R Z3017 u90 90),(R Z6949 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z579,Z4170,(R Z7779 u116 116),Z579⟩,⟨Z1404,Z5101,Z1404,Z1404⟩,⟨Z2339,(R Z6184 u82 82),Z2339,Z2339⟩,⟨Z3222,Z7136,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R (R (R Z7315 u44 44) u88 88) u108 108),Z35⟩,⟨Z758,Z4660,Z758,Z758⟩,⟨(R Z1737 u38 38),Z5296,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2545 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3683,(R Z7523 u88 88),(R u65 Z226 65)⟩,⟨Z988,(R Z4858 u96 96),Z988,Z988⟩,⟨(R Z1922 u102 102),(R Z5711 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6796 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3959,(R (R Z7655 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R u26 Z1291 26),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2144,(R (R Z5816 u38 38) u102 102),Z2144,Z2144⟩,⟨Z3068,(R (R Z7030 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),Z4332,Z7829,(R u79 Z646 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5146 u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2367,(R Z6230 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3242 63),(R (R Z7166 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R (R Z7378 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4744 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1796,Z5469,Z1796,Z1796⟩,⟨(R u49 Z2610 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3719,(R Z7544 u88 88),(R u86 Z276 86)⟩,⟨(R u86 Z1057 86),Z4881,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2024,(R Z5736 u96 96),Z2024,Z2024⟩,⟨(R u49 Z2921 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z460,Z4030,(R Z7702 u116 116),Z460⟩,⟨(R u26 Z1308 26),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨Z3124,Z7066,Z3124,Z3124⟩⟩,⟨⟨Z693,(R (R Z4478 u38 38) u102 102),Z693,Z693⟩,⟨Z1494,Z5173,Z1494,Z1494⟩,⟨(R Z2399 u102 102),(R Z6372 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3263 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z141,Z3579,(R (R Z7469 u44 44) u108 108),Z141⟩,⟨Z949,Z4767,Z949,Z949⟩,⟨Z1819,(R (R Z5589 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u49 Z2705 49),Z6700,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3767,(R Z7563 u88 88),(R u79 Z341 79)⟩,⟨Z1153,(R Z4906 u76 76),Z1153,Z1153⟩,⟨(R u120 Z2066 120),(R (R Z5759 u38 38) u102 102),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u26 Z2981 26),(R (R Z6874 u44 44) u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4114 u76 76),(R (R Z7743 u44 44) u108 108),(R (R Z511 u76 76) u90 90)⟩,⟨Z1382,Z5063,Z1382,Z1382⟩,⟨(R Z2236 u108 108),(R Z6036 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3194,Z7098,Z3194,Z3194⟩⟩,⟨⟨Z714,(R Z4539 u96 96),Z714,Z714⟩,⟨(R u86 Z1534 86),Z5218,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2477 u44 44),Z6428,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3320,(R Z7227 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R Z7277 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z745 79),(R (R Z4602 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5271,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6534,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z190,Z3644,(R Z7511 u88 88),Z190⟩,⟨Z976,(R (R Z4840 u38 38) u102 102),Z976,Z976⟩,⟨Z1871,(R (R Z5663 u38 38) u102 102),Z1871,Z1871⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z6750 u82 82) u88 88),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z390,Z3863,Z7633,Z390⟩,⟨(R u26 Z1242 26),(R Z4962 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2121,(R (R Z5797 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z6975,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4186,(R (R Z7790 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u26 Z1408 26),Z5128,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2345,(R Z6196 u82 82),Z2345,Z2345⟩,⟨Z3226,Z7144,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z7320,(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4688,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1759 u102 102),Z5309,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2549 49),Z6608,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3689,(R (R Z7528 u88 88) u116 116),(R u65 Z237 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4862,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1990,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R (R Z6803 u88 88) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3980,(R (R Z7668 u44 44) u108 108),(R u1 Z426 1)⟩,⟨(R u26 Z1295 26),(R (R Z5007 u76 76) u96 96),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2154,Z5834,Z2154,Z2154⟩,⟨(R Z3092 u44 44),(R Z7042 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4364,(R (R (R Z7843 u44 44) u108 108) u116 116),(R u79 Z657 79)⟩,⟨Z1469,Z5151,Z1469,Z1469⟩,⟨Z2378,Z6264,Z2378,Z2378⟩,⟨(R u127 Z3250 127),(R Z7175 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4750 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1800,(R (R Z5476 u38 38) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2635 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3735,(R (R Z7549 u88 88) u116 116),(R u86 Z287 86)⟩,⟨(R u86 Z1111 86),Z4885,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2030,(R Z5742 u96 96),Z2030,Z2030⟩,⟨(R u113 Z2946 113),Z6841,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z473 26),Z4044,(R Z7715 u116 116),(R u26 Z473 26)⟩,⟨(R u26 Z1314 26),(R Z5030 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2184 u108 108),Z5990,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3138 63),(R Z7083 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z702,(R Z4514 u96 96),Z702,Z702⟩,⟨Z1499,Z5179,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z158,Z3596,(R Z7490 u88 88),Z158⟩,⟨Z953,(R (R Z4775 u38 38) u102 102),Z953,Z953⟩,⟨Z1825,(R Z5606 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2727 113),(R Z6714 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z349,Z3794,Z7567,Z349⟩,⟨Z1168,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1168,Z1168⟩,⟨(R u120 Z2076 120),Z5770,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2992,(R Z6884 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z518 15),Z4129,(R (R Z7754 u44 44) u108 108),(R u15 Z518 15)⟩,⟨Z1392,Z5068,Z1392,Z1392⟩,⟨Z2241,(R (R Z6084 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3201,Z7106,Z3201,Z3201⟩⟩,⟨⟨Z718,(R Z4550 u96 96),Z718,Z718⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5238 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2501 u108 108),(R Z6438 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3325,(R Z7241 u82 82),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R u65 Z26 65)⟩,⟨(R u79 Z749 79),(R (R Z4618 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5277 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6542,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z194,Z3661,(R Z7515 u88 88),Z194⟩,⟨Z980,(R Z4849 u96 96),Z980,Z980⟩,⟨(R Z1893 u38 38),(R (R Z5676 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 (R u86 Z2792 86) 120),(R Z6760 u82 82),(R u120 (R u86 Z2792 86) 120),(R u120 (R u86 Z2792 86) 120)⟩⟩,⟨⟨(R Z400 u88 88),Z3873,Z7639,(R Z400 u88 88)⟩,⟨Z1280,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1280,Z1280⟩,⟨Z2131,(R (R Z5802 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R (R Z6996 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4214,(R (R Z7808 u44 44) u108 108),(R u15 Z619 15)⟩,⟨Z1413,Z5134,Z1413,Z1413⟩,⟨Z2351,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z7154,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R Z7340 u116 116),(R u1 Z43 1)⟩,⟨(R u15 Z766 15),Z4718,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1763 u102 102),(R Z5454 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2573 113),Z6616,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z247,Z3697,(R Z7532 u88 88),Z247⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4867,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2003,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2003,Z2003⟩,⟨(R u120 (R Z2906 u116 116) 120),Z6818,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4006 u96 96),(R (R (R Z7679 u44 44) u108 108) u116 116),(R u65 Z441 65)⟩,⟨(R u26 Z1299 26),(R (R (R Z5012 u38 38) u76 76) u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2162 u44 44),Z5858,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3097 u44 44),(R Z7047 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z669,(R (R Z4436 u38 38) u102 102),Z669,Z669⟩,⟨Z1479,(R (R Z5158 u38 38) u102 102),Z1479,Z1479⟩,⟨Z2386,Z6310,Z2386,Z2386⟩,⟨(R u127 Z3254 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,Z7412,(R u65 Z117 65)⟩,⟨Z922,(R Z4757 u96 96),Z922,Z922⟩,⟨Z1810,Z5484,Z1810,Z1810⟩,⟨Z2667,(R (R (R Z6679 u44 44) u108 108) u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u15 Z308 15),Z3758,(R Z7553 u88 88),(R u15 Z308 15)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4892,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2048,(R Z5748 u96 96),Z2048,Z2048⟩,⟨(R u113 Z2955 113),Z6847,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z481,(R Z4054 u76 76),(R (R (R Z7724 u44 44) u108 108) u116 116),Z481⟩,⟨Z1364,(R Z5040 u76 76),Z1364,Z1364⟩,⟨(R Z2188 u108 108),(R (R Z6011 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7087 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z706,(R (R (R Z4519 u38 38) u96 96) u102 102),Z706,Z706⟩,⟨Z1504,Z5188,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6400 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7215 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z163,Z3616,(R (R (R Z7496 u44 44) u88 88) u108 108),Z163⟩,⟨Z963,Z4782,Z963,Z963⟩,⟨Z1834,Z5615,Z1834,Z1834⟩,⟨(R u113 Z2738 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z360,Z3810,Z7587,Z360⟩,⟨(R Z1180 u88 88),(R Z4924 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2095,Z5778,Z2095,Z2095⟩,⟨Z3003,(R (R Z6896 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z550 79),Z4142,(R (R (R Z7760 u44 44) u108 108) u116 116),(R u79 Z550 79)⟩,⟨(R u26 Z1396 26),(R Z5091 u96 96),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2317,(R Z6114 u88 88),Z2317,Z2317⟩,⟨Z3209,(R (R Z7113 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z722,Z4566,Z722,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5248,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6464,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3333,(R Z7247 u82 82),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R Z7255 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R (R Z4590 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1627,(R Z5261 u96 96),Z1627,Z1627⟩,⟨(R u49 Z2522 49),(R Z6482 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨Z177,Z3632,(R Z7502 u88 88),Z177⟩,⟨Z969,Z4805,Z969,Z969⟩,⟨Z1851,(R (R Z5624 u38 38) u102 102),Z1851,Z1851⟩,⟨Z2750,Z6738,Z2750,Z2750⟩⟩,⟨⟨Z375,Z3823,(R (R Z7613 u44 44) u108 108),Z375⟩,⟨Z1199,(R Z4933 u76 76),Z1199,Z1199⟩,⟨Z2108,(R (R Z5789 u38 38) u102 102),Z2108,Z2108⟩,⟨(R Z3014 u90 90),(R Z6946 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4156 u38 38) u102 102),(R (R Z7771 u44 44) u108 108),(R Z562 u76 76)⟩,⟨Z1401,Z5096,Z1401,Z1401⟩,⟨Z2328,(R (R Z6151 u44 44) u108 108),Z2328,Z2328⟩,⟨Z3216,Z7131,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R Z7307 u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z754 79),Z4644,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1734 u38 38),(R (R Z5283 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2542 49),(R Z6558 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3670,(R Z7520 u88 88),(R u1 Z213 1)⟩,⟨Z985,(R Z4854 u96 96),Z985,Z985⟩,⟨(R Z1918 u102 102),(R (R (R Z5708 u38 38) u96 96) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6793 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3880,(R (R Z7647 u44 44) u108 108),(R Z405 u88 88)⟩,⟨Z1287,(R Z4998 u76 76),Z1287,Z1287⟩,⟨Z2141,(R (R Z5810 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u127 Z3061 127),(R (R Z7022 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4238,(R (R Z7823 u44 44) u108 108),(R u15 Z634 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5141 u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2360,(R Z6220 u82 82),Z2360,Z2360⟩,⟨(R u63 Z3237 63),(R (R Z7163 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7362,(R u65 Z65 65)⟩,⟨(R u79 Z793 79),(R Z4741 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1788,(R Z5462 u96 96),Z1788,Z1788⟩,⟨(R u49 Z2597 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3706,(R Z7538 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1051 86),(R (R Z4872 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2010,(R Z5730 u96 96),Z2010,Z2010⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),(R Z6826 u116 116),(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4024,Z7698,(R u65 Z452 65)⟩,⟨(R u26 Z1305 26),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2171,Z5910,Z2171,Z2171⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7054 u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z690,Z4466,Z690,Z690⟩,⟨Z1491,(R (R Z5164 u38 38) u102 102),Z1491,Z1491⟩,⟨(R Z2396 u102 102),(R Z6352 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3259 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R (R Z7448 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z940,Z4762,Z940,Z940⟩,⟨Z1815,Z5504,Z1815,Z1815⟩,⟨(R Z2672 u56 56),(R (R Z6686 u44 44) u108 108),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u79 Z334 79),Z3763,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u79 Z334 79)⟩,⟨Z1129,Z4899,Z1129,Z1129⟩,⟨(R u120 Z2062 120),(R (R Z5755 u38 38) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u26 Z2972 26),(R (R Z6864 u44 44) u108 108),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4086 u38 38) u76 76) u102 102),(R (R Z7736 u44 44) u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨Z1375,(R Z5052 u76 76),Z1375,Z1375⟩,⟨(R Z2214 u44 44),Z6030,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),(R Z7094 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z711,(R Z4534 u96 96),Z711,Z711⟩,⟨(R u26 Z1513 26),Z5212,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2469,Z6414,Z2469,Z2469⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R (R Z4595 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1631,(R Z5267 u96 96),Z1631,Z1631⟩,⟨(R u113 Z2527 113),(R (R Z6514 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z186,Z3639,(R (R (R Z7507 u44 44) u88 88) u108 108),Z186⟩,⟨Z973,(R Z4827 u96 96),Z973,Z973⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R (R Z5654 u38 38) u96 96) u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6746,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z380,Z3858,(R (R (R Z7624 u44 44) u108 108) u116 116),Z380⟩,⟨Z1235,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1235,Z1235⟩,⟨Z2115,(R (R Z5794 u38 38) u102 102),Z2115,Z2115⟩,⟨(R u63 Z3019 63),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z586,Z4174,(R (R Z7782 u44 44) u108 108),Z586⟩,⟨(R u26 Z1405 26),(R Z5116 u96 96),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2342,(R Z6190 u82 82),Z2342,Z2342⟩,⟨Z3223,Z7137,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R (R Z7317 u88 88) u116 116),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4672,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1752,Z5299,Z1752,Z1752⟩,⟨(R u49 Z2546 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R Z7524 u88 88),(R u65 Z227 65)⟩,⟨Z989,(R (R Z4859 u38 38) u102 102),Z989,Z989⟩,⟨Z1923,(R Z5713 u96 96),Z1923,Z1923⟩,⟨(R u127 Z2846 127),(R Z6799 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3974 u76 76),(R Z7657 u116 116),(R u1 Z415 1)⟩,⟨(R u26 Z1292 26),(R (R Z5004 u76 76) u96 96),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2145,Z5817,Z2145,Z2145⟩,⟨Z3071,(R Z7031 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4334 u38 38) u102 102),(R (R Z7833 u44 44) u108 108),(R u79 Z647 79)⟩,⟨Z1447,(R Z5147 u96 96),Z1447,Z1447⟩,⟨(R Z2369 u38 38),(R Z6232 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3247 63),Z7169,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3517,(R (R Z7388 u44 44) u108 108),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4746 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1797,Z5471,Z1797,Z1797⟩,⟨(R u113 Z2632 113),Z6660,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3721,(R Z7545 u88 88),(R u86 Z281 86)⟩,⟨(R u86 Z1058 86),Z4882,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2027,(R Z5737 u96 96),Z2027,Z2027⟩,⟨(R u49 Z2932 49),Z6835,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z465 26),Z4034,(R (R Z7707 u44 44) u108 108),(R u26 Z465 26)⟩,⟨(R u26 Z1309 26),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2181,(R Z5974 u88 88),Z2181,Z2181⟩,⟨(R u63 Z3125 63),Z7074,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,(R (R Z4480 u38 38) u102 102),Z694,Z694⟩,⟨Z1495,Z5174,Z1495,Z1495⟩,⟨(R Z2400 u102 102),(R Z6380 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3264,(R (R Z7206 u82 82) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z146,Z3589,(R (R Z7479 u44 44) u108 108),Z146⟩,⟨Z950,Z4772,Z950,Z950⟩,⟨Z1821,(R Z5598 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2706 49),(R Z6706 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3773,(R (R Z7564 u88 88) u116 116),(R u79 Z343 79)⟩,⟨Z1154,(R Z4909 u76 76),Z1154,Z1154⟩,⟨(R u120 Z2073 120),(R (R Z5760 u38 38) u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u26 Z2983 26),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z512,(R Z4116 u76 76),(R (R Z7749 u44 44) u108 108),Z512⟩,⟨Z1388,(R (R Z5064 u38 38) u102 102),Z1388,Z1388⟩,⟨(R Z2237 u108 108),Z6062,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3198,Z7100,Z3198,Z3198⟩⟩,⟨⟨Z715,(R Z4540 u96 96),Z715,Z715⟩,⟨(R u86 Z1535 86),Z5220,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2478,(R (R Z6430 u44 44) u108 108),Z2478,Z2478⟩,⟨Z3321,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R (R (R Z7278 u44 44) u82 82) u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z746 79),(R (R Z4604 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5273,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6536,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3649,(R Z7512 u88 88),(R Z191 u76 76)⟩,⟨Z977,Z4843,Z977,Z977⟩,⟨Z1885,Z5668,Z1885,Z1885⟩,⟨(R u120 Z2781 120),(R Z6751 u82 82),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z392,Z3864,Z7634,Z392⟩,⟨Z1273,(R Z4964 u76 76),Z1273,Z1273⟩,⟨Z2125,(R (R Z5798 u38 38) u102 102),Z2125,Z2125⟩,⟨(R u63 Z3031 63),(R (R Z6977 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4194,Z7793,(R Z590 u44 44)⟩,⟨(R u26 Z1410 26),(R (R Z5129 u38 38) u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2347,(R Z6204 u82 82),Z2347,Z2347⟩,⟨Z3227,(R (R Z7147 u44 44) u108 108),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,Z7321,(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4694,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1760 u102 102),(R (R Z5434 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2550 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3690,(R Z7529 u88 88),(R u65 Z238 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4863,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1998,(R (R (R Z5718 u38 38) u96 96) u102 102),Z1998,Z1998⟩,⟨(R u127 Z2852 127),(R Z6805 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3982,(R (R Z7673 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u26 Z1296 26),(R (R Z5008 u76 76) u96 96),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2155,Z5845,Z2155,Z2155⟩,⟨(R Z3094 u44 44),(R Z7043 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4368,(R (R Z7845 u44 44) u108 108),(R u79 Z658 79)⟩,⟨Z1470,Z5153,Z1470,Z1470⟩,⟨Z2380,(R (R Z6274 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u127 Z3251 127),(R Z7176 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R Z7407 u88 88),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4751,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1801,(R (R Z5477 u38 38) u102 102),Z1801,Z1801⟩,⟨(R u113 Z2636 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3743,(R Z7550 u88 88),(R u86 Z290 86)⟩,⟨(R u86 Z1112 86),Z4888,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2035,(R Z5743 u96 96),Z2035,Z2035⟩,⟨(R u113 Z2947 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4046,Z7717,(R u26 Z475 26)⟩,⟨Z1341,(R Z5032 u76 76),Z1341,Z1341⟩,⟨(R Z2185 u108 108),Z5994,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7084 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,(R Z4516 u96 96),Z703,Z703⟩,⟨Z1500,Z5181,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z159,Z3613,(R Z7491 u88 88),Z159⟩,⟨Z960,Z4777,Z960,Z960⟩,⟨Z1828,(R Z5607 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2731 113),(R Z6717 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z353,Z3795,(R (R Z7573 u44 44) u108 108),Z353⟩,⟨(R Z1176 u88 88),(R Z4917 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2078 u102 102),Z5772,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2994,(R Z6887 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z519 15),Z4131,Z7755,(R u15 Z519 15)⟩,⟨Z1393,Z5069,Z1393,Z1393⟩,⟨Z2295,Z6098,Z2295,Z2295⟩,⟨Z3202,Z7107,Z3202,Z3202⟩⟩,⟨⟨Z719,(R Z4552 u96 96),Z719,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5243,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2502 u108 108),Z6446,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3326,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3436,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z750 79),(R (R Z4619 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5278 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),Z6546,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3663,(R Z7516 u88 88),(R u1 Z200 1)⟩,⟨Z981,(R (R (R Z4850 u38 38) u96 96) u102 102),Z981,Z981⟩,⟨(R Z1894 u38 38),(R (R Z5678 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 (R u86 Z2794 86) 120),(R (R Z6761 u82 82) u116 116),(R u120 (R u86 Z2794 86) 120),(R u120 (R u86 Z2794 86) 120)⟩⟩,⟨⟨Z401,Z3874,(R Z7640 u116 116),Z401⟩,⟨(R Z1282 u90 90),(R Z4989 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2133,(R (R Z5803 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u127 Z3050 127),Z6997,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4218 u38 38) u102 102),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u15 Z620 15)⟩,⟨Z1414,Z5137,Z1414,Z1414⟩,⟨Z2352,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2352,Z2352⟩,⟨(R u63 Z3233 63),Z7157,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,Z7342,(R u1 Z44 1)⟩,⟨(R u15 Z767 15),(R Z4733 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z6624,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z249,Z3699,(R (R (R Z7534 u44 44) u88 88) u108 108),Z249⟩,⟨Z1023,(R (R Z4868 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2004,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2004,Z2004⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),Z6819,(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4008 u96 96),(R (R Z7680 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R u26 Z1301 26),(R Z5014 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2167,Z5859,Z2167,Z2167⟩,⟨Z3101,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨Z1480,(R (R Z5159 u38 38) u102 102),Z1480,Z1480⟩,⟨Z2387,Z6328,Z2387,Z2387⟩,⟨(R u127 Z3255 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,Z7423,(R u65 Z118 65)⟩,⟨Z934,Z4758,Z934,Z934⟩,⟨Z1811,Z5486,Z1811,Z1811⟩,⟨(R Z2668 u56 56),(R (R (R Z6680 u44 44) u108 108) u116 116),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u15 Z309 15),Z3759,(R Z7556 u88 88),(R u15 Z309 15)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4893,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R (R Z2051 u38 38) u56 56),(R Z5749 u96 96),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u113 Z2956 113),Z6849,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z492,(R (R Z4077 u76 76) u96 96),(R (R Z7725 u44 44) u108 108),Z492⟩,⟨Z1366,(R Z5043 u76 76),Z1366,Z1366⟩,⟨Z2209,(R (R Z6012 u44 44) u108 108),Z2209,Z2209⟩,⟨(R u127 Z3162 127),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z707,(R (R (R Z4520 u38 38) u96 96) u102 102),Z707,Z707⟩,⟨(R u26 Z1506 26),Z5189,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6402,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7216 u82 82),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨Z164,Z3617,(R (R Z7498 u88 88) u116 116),Z164⟩,⟨Z964,Z4783,Z964,Z964⟩,⟨Z1837,(R (R Z5618 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2739 113),Z6727,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z365,Z3811,(R (R Z7592 u44 44) u108 108),Z365⟩,⟨Z1181,(R (R Z4926 u76 76) u96 96),Z1181,Z1181⟩,⟨Z2096,Z5779,Z2096,Z2096⟩,⟨Z3005,(R Z6907 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z551 79),(R Z4146 u96 96),(R (R Z7762 u44 44) u108 108),(R u79 Z551 79)⟩,⟨(R u26 Z1397 26),Z5092,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2318,Z6130,Z2318,Z2318⟩,⟨Z3210,Z7117,Z3210,Z3210⟩⟩,⟨⟨Z723,Z4574,Z723,Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5249 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),(R (R Z6473 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3341,(R Z7251 u82 82),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37730 ok37730)
