import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s34254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018081) (lf 9002902895471056437256) (lf 57349)) (node (lf 1026919682161262724) (lf 963877534855512118) (lf 13556596804) (lf 1026919682161262724)) (node (lf 119310502125705) (lf 8855355975473992138780) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 9298167937122211463254) (lf 6778560549) (lf 6778560549))) (node (node (lf 900799099506311300) (lf 3547567) (lf 7748542319452104507412) (lf 900799099506311300)) (node (lf 92487031319406406334308386) (lf 963883583041880142) (lf 8707854110164899299410) (lf 92487031319406406334308386)) (node (lf 1089988771729391762) (lf 113255335444520) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135039063399416036) (lf 945860936114782244) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013707411) (lf 3285391) (lf 134151425392676) (lf 12013707411)) (node (lf 135801968418983) (lf 100059182333976) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426767385) (lf 8265123228703135580212) (lf 66526426767385) (lf 66526426767385)) (node (lf 139104933028083) (lf 1004418177973239864) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8043618171440365453450) (lf 878304192388087836) (lf 11409358890) (lf 8043618171440365453450)) (node (lf 434205) (lf 119852807913496) (lf 434205) (lf 434205)) (node (lf 123709890863261) (lf 1080987063388209216) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980598971) (lf 1004423677678944344) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204363) (lf 3522833) (lf 990866691792273416) (lf 1204363)) (node (lf 8486322024707295297670) (lf 981886984287633466) (lf 118754235842628) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 837768490630152232) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642343) (lf 1004403881100640264) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10537279627) (lf 3375437) (lf 8707836061681529323540) (lf 10537279627)) (node (lf 3825639475) (lf 1117010368419266646) (lf 3825639475) (lf 3825639475)) (node (lf 64327403610181) (lf 1135030259721961512) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194287) (lf 1004411579695415334) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840616371656237074) (lf 3506553) (lf 93469628776486) (lf 83418980840616371656237074)) (node (lf 31339772715033) (lf 98960341893144) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357961290) (lf 7896107283534492270646) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147479) (lf 122610042732612) (lf 8121147479) (lf 8121147479))) (node (node (lf 270351) (lf 95668450738216) (lf 1062947375842623538) (lf 270351)) (node (lf 581699) (lf 85766202261532) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 8043744296414825070664) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 7969660047360073564168) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1220741) (lf 3178789) (lf 6567788569145960087572) (lf 1220741)) (node (lf 102816082649227) (lf 5637693504) (lf 990900776652734534) (lf 102816082649227)) (node (lf 1495254456089550916) (lf 1080963973643681832) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 7315742795) (lf 74773770788872) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154239499) (lf 3424599) (lf 9002758795676143108132) (lf 3154239499)) (node (lf 3557072917) (lf 702640709391581200) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748167) (lf 837768491032854580) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248952557) (lf 891806191083634730) (lf 17248952557) (lf 17248952557))) (node (node (lf 5838921751) (lf 878304191582781456) (lf 1098969576328691750) (lf 5838921751)) (node (lf 12416630964) (lf 1116992771199516696) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956382669815962) (lf 1008908577555349562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926621122665) (lf 1004423676470984774) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1826967) (lf 123156241842216) (lf 945857082321043512) (lf 1826967)) (node (lf 98531217821735768226848834) (lf 9297969746852769595420) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876647) (lf 1135019264605585484) (lf 876647) (lf 876647)) (node (lf 974959) (lf 8117315064743311228936) (lf 974959) (lf 974959)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 828743699860488212) (lf 13356032135)) (node (lf 11745452175) (lf 981894683016511560) (lf 14093713490) (lf 11745452175)) (node (lf 1071978770998050958) (lf 131948912050216) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584194667) (lf 1004393987374891044) (lf 7584194667) (lf 7584194667))) (node (node (lf 149534722342920) (lf 3440993) (lf 11006410788) (lf 149534722342920)) (node (lf 1098979476296319124) (lf 981863889644453904) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106603545) (lf 918833285667848244) (lf 48934106603545) (lf 48934106603545)) (node (lf 9224480056519836713138) (lf 1004418177570586674) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252200188107210760) (lf 13086752792) (lf 801734199140040746) (lf 84628054252200188107210760)) (node (lf 9224227823600260169882) (lf 918844280247222296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555702301) (lf 981896874993221696) (lf 53332555702301) (lf 53332555702301)) (node (lf 136905641107641) (lf 14764728412) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15100813469) (lf 1135014320159031342) (lf 9002956965054864048184) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 927827290380304412) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925315) (lf 1008923970718318676) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 8117396129536604045320) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 548869) (lf 3219847) (lf 118756383326216) (lf 548869)) (node (lf 88859811120685952419553314) (lf 1116999922186387510) (lf 14093533252) (lf 88859811120685952419553314)) (node (lf 118760746303624) (lf 8265069172313467502620) (lf 118760746303624) (lf 118760746303624)) (node (lf 134156258156708) (lf 9298276029010826690656) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 2885902347) (lf 3260741) (lf 8707773011286746021908) (lf 2885902347)) (node (lf 100617462112403) (lf 1135020368882270286) (lf 9003002018643323879512) (lf 100617462112403)) (node (lf 48933972369477) (lf 123151745450024) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135039063399366860) (lf 1004421475165995044) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12013756563) (lf 3457393) (lf 8117540260117842952228) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 113254932480024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 9298239976024551850036) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028021) (lf 1004423675531460664) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6241361941) (lf 900827138327379996) (lf 9002956957358282653738) (lf 6241361941)) (node (lf 11658900736126495391772) (lf 138546787287064) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 1008927827197264028) (lf 1135039055815114816) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 16846250171) (lf 120959097700444) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3326229) (lf 1098953083654569992) (lf 1597587)) (node (lf 31338833174537) (lf 1080966176089964602) (lf 1062970465587003460) (lf 31338833174537)) (node (lf 8043708269824413548682) (lf 927840484519739432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731273269289) (lf 1004411577682149384) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 13758505093) (lf 3408207) (lf 9003001981259928535060) (lf 13758505093)) (node (lf 3557187621) (lf 1117012567442522202) (lf 3557187621) (lf 3557187621)) (node (lf 51132995510293) (lf 9150395804158429397038) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911023) (lf 14966636582) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626131) (lf 3375485) (lf 97867675353126) (lf 99516339626131)) (node (lf 35737953542169) (lf 963869282075574296) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139091) (lf 963870381587464246) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130803) (lf 129757338239044) (lf 16712130803) (lf 16712130803))) (node (node (lf 86441664369572614215221262) (lf 107214597963816) (lf 115460666966066) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 963856087935942684) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095537184) (lf 9150566955237920948296) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345131228) (lf 9002677715489687502856) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 7969741118750436147220) (lf 1543577607)) (node (lf 1053937981793255562) (lf 119859854393408) (lf 118760812511306) (lf 1053937981793255562)) (node (lf 15906611405) (lf 900822184887795752) (lf 15906611405) (lf 15906611405)) (node (lf 109412288176133265261412394) (lf 1004392886789505044) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731956875) (lf 3178841) (lf 8707628904894762926116) (lf 9731956875)) (node (lf 101716973740197) (lf 79169132494864) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 9297996781644673400884) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679251) (lf 11409285162) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642887) (lf 107212048072720) (lf 115459861659686) (lf 14429642887)) (node (lf 16644513974) (lf 1116994970222805016) (lf 16644513974) (lf 16644513974)) (node (lf 68725987057755) (lf 900822185693216826) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926621024313) (lf 13556768842) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1318945) (lf 138551552344104) (lf 1062950674377506872) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 9150404801462079504412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942187) (lf 9298140910026889052236) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 7305676339897124077576) (lf 2105591) (lf 2105591)))) (node (node (node (lf 22541666230281) (lf 3424567) (lf 8707691946493453205524) (lf 22541666230281)) (node (lf 8781505959233624260750) (lf 1080973874818842696) (lf 14496366680) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 927851479636181032) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389533805) (lf 860288694903832612) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187983) (lf 3539297) (lf 90166933356580) (lf 1187983)) (node (lf 1499191) (lf 85764591550488) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 9150503893848021368884) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867109) (lf 1062947375842844722) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6107144219) (lf 113262784528408) (lf 828755796904312874) (lf 6107144219)) (node (lf 8389140539) (lf 1117002666804314136) (lf 8389140539) (lf 8389140539)) (node (lf 68725718556701) (lf 1135019264605519936) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812229816) (lf 1826920) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 319523) (lf 963877534721294388) (lf 8707854095871248138296) (lf 319523)) (node (lf 1646665) (lf 1116978477548437532) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 1008926169741606996) (lf 1597603) (lf 1597603)) (node (lf 8658067553) (lf 909801896486141960) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 134149546344456) (lf 1138821)) (node (lf 100617059360903) (lf 900827140340645946) (lf 15838576708) (lf 100617059360903)) (node (lf 50033081294923) (lf 1080949679992766492) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274535) (lf 860268901815189512) (lf 7047274535) (lf 7047274535))) (node (node (lf 1269899) (lf 3211591) (lf 129752305074196) (lf 1269899)) (node (lf 102816619585683) (lf 119859854393428) (lf 1098999263142936668) (lf 102816619585683)) (node (lf 64327672045651) (lf 1008923970718318632) (lf 64327672045651) (lf 64327672045651)) (node (lf 7584211023) (lf 90166933577764) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 3178869) (lf 990882084955062308) (lf 1220629)) (node (lf 1515577) (lf 131948911853592) (lf 1515577) (lf 1515577)) (node (lf 136354476007638) (lf 918834384642506806) (lf 136354476007638) (lf 136354476007638)) (node (lf 9298276040563618513076) (lf 1099000916973879352) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14832345243) (lf 107212853379100) (lf 9003001993354556440618) (lf 14832345243)) (node (lf 516151) (lf 1135024762163740696) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 9298077857433082495048) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 129749620686943) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 738671707312914452) (lf 2483101701)) (node (lf 57728185999397) (lf 1135014320964337722) (lf 1099008059235991620) (lf 57728185999397)) (node (lf 1679437) (lf 1116991671687872552) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 14966390792) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918820095555354756) (lf 3162451) (lf 6789149506826970382372) (lf 918820095555354756)) (node (lf 64324987412517) (lf 1135030264486920288) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 918829987132964910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 91266445205542) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 98966516703378) (lf 3359103) (lf 7969822193439333613606) (lf 98966516703378)) (node (lf 66524279119897) (lf 100059853537304) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139035) (lf 9150593966940080570422) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577880279) (lf 13289119814) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564833) (lf 13086752808) (lf 129754318340146) (lf 1564833)) (node (lf 97926090784102505085681668) (lf 1116978477548240924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961569) (lf 9150666034429723279432) (lf 123709890961569) (lf 123709890961569)) (node (lf 1139548161054703836) (lf 7969732104954111623176) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 6789167512429386874900) (lf 9597689991)) (node (lf 7315218469) (lf 136352529055808) (lf 134153975529546) (lf 7315218469)) (node (lf 12322848423038629232654) (lf 1135009369000722472) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906726059) (lf 1004411578487455764) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222795) (lf 3391835) (lf 9002812838871671652388) (lf 11745222795)) (node (lf 134702322573477) (lf 1116971880478474256) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 1080962874132135988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846332147) (lf 105015306387506) (lf 16846332147) (lf 16846332147))) (node (node (lf 31338296188949) (lf 1135014318145765392) (lf 129753513033766) (lf 31338296188949)) (node (lf 3959840795) (lf 113254932676632) (lf 3959840795) (lf 3959840795)) (node (lf 51133398294557) (lf 9298077849736501100602) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643491687329514818043960) (lf 111063493050442) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6509830173) (lf 107214061174830) (lf 111063023042616) (lf 6509830173)) (node (lf 127008023060679) (lf 7600896313666168111132) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 981897974504915022) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 765686710423339016) (lf 2056439) (lf 2056439)))) (node (node (node (lf 79791760533807327459983364) (lf 3522875) (lf 945837291111743508) (lf 79791760533807327459983364)) (node (lf 16107552912) (lf 927853686511222860) (lf 129757136912476) (lf 16107552912)) (node (lf 102157552558725185994768402) (lf 1117002666804314152) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104396091627) (lf 891817740586237988) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1812111379) (lf 3309923) (lf 8707755005684329529380) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 85766202163224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769429) (lf 9150512901047276126260) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305913909) (lf 122607895085112) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537361547) (lf 119859854393368) (lf 945849385739649066) (lf 10537361547)) (node (lf 1024059) (lf 981896874993221656) (lf 1024059) (lf 1024059)) (node (lf 105181121531399715324264476) (lf 119852807913536) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2056315) (lf 16376389748) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 1116999922052169780) (lf 9003074058645175894072) (lf 1400995)) (node (lf 57730333745223) (lf 7896107269240841109532) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852597349) (lf 1117015860944044116) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 990866690986770440) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138823) (lf 3522827) (lf 9002956938666584981512) (lf 1138823)) (node (lf 819750800901554310) (lf 927848738104918074) (lf 115455700910148) (lf 819750800901554310)) (node (lf 50033081278475) (lf 9298140883638609985564) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781959) (lf 860280996443275272) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3424585) (lf 945837292588253204) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 138551552344148) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135158293) (lf 1117012562409111592) (lf 64327135158293) (lf 64327135158293)) (node (lf 7449731119) (lf 1004396186532397094) (lf 7449731119) (lf 7449731119))) (node (node (lf 46731190542357) (lf 3375481) (lf 6567806593440074252326) (lf 46731190542357)) (node (lf 66524279136309) (lf 95661806960664) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 1080963973643763766) (lf 1794139) (lf 1794139)) (node (lf 1135043461982748852) (lf 1564740) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14832345237) (lf 1080971123422527516) (lf 9002839868166017318962) (lf 14832345237)) (node (lf 1564847) (lf 1117024657037197336) (lf 1564847) (lf 1564847)) (node (lf 778319) (lf 1008916274136907848) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 6789068426640514777096) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 8117306064141126238228) (lf 4630814725)) (node (lf 10920940896786378424328) (lf 112163272884288) (lf 13288407110) (lf 10920940896786378424328)) (node (lf 59929625468997) (lf 918834384642424872) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807751456828358694338600) (lf 972882532000006152) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112160656195716) (lf 3293523) (lf 7748380198661611896868) (lf 112160656195716)) (node (lf 7852204085) (lf 79167521751056) (lf 7852204085) (lf 7852204085)) (node (lf 47834326425623) (lf 819754092523339828) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657395039200723052) (lf 860288695306485802) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1237015) (lf 13086916643) (lf 945847186716393510) (lf 1237015)) (node (lf 66524279021593) (lf 100061195714584) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 918836583665762362) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577650871) (lf 1004418178912763974) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564827) (lf 113262784528424) (lf 8707836078174203740210) (lf 1564827)) (node (lf 1630279) (lf 6862999529118679597084) (lf 1630279) (lf 1630279)) (node (lf 1153045214564941984) (lf 981896874993287244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056879) (lf 6272640657369000624136) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 97866467393556) (lf 11208351879)) (node (lf 1433647) (lf 927851487487967304) (lf 9002983996548232970314) (lf 1433647)) (node (lf 113813078204559) (lf 5637668904) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 1004418175557320724) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892968591) (lf 3277149) (lf 8117396144929766834212) (lf 13892968591)) (node (lf 134702591025301) (lf 1116971880478670864) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 7896107282434980642868) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 1004413779524010034) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846089) (lf 107214061027352) (lf 8707836071577133973542) (lf 48932092846089)) (node (lf 855786745484361882) (lf 123151745286168) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332555767885) (lf 109956800512064) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905775554745) (lf 14966997074) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 4362346513) (lf 1008913530592428078) (lf 129754720993336) (lf 4362346513)) (node (lf 118211393151111) (lf 9150422815860589019164) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990887) (lf 8855419053356566134862) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 828737102790721544) (lf 2023663) (lf 2023663)))) (node (node (node (lf 79791760605869320014209028) (lf 3440961) (lf 1062930883168206868) (lf 79791760605869320014209028)) (node (lf 1466419) (lf 1008918479804039244) (lf 134156257230956) (lf 1466419)) (node (lf 120410953375891) (lf 1008918473160097832) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507057823949) (lf 1004413778584485924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5570256915) (lf 3309929) (lf 118758262374436) (lf 5570256915)) (node (lf 101717107859607) (lf 1008892084880637976) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 1116991671688134708) (lf 66526426865689) (lf 66526426865689)) (node (lf 112434676557187077582258228) (lf 12819300408) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14698111123) (lf 138551552344088) (lf 1062942977796112426) (lf 14698111123)) (node (lf 8389140533) (lf 1135019264605519896) (lf 8389140533) (lf 8389140533)) (node (lf 139103053766861) (lf 138546787287104) (lf 139103053766861) (lf 139103053766861)) (node (lf 8255135803) (lf 115461539561554) (lf 8255135803) (lf 8255135803))) (node (node (lf 88255274414891845003001860) (lf 900827140072210486) (lf 972886377069330500) (lf 88255274414891845003001860)) (node (lf 48933166948361) (lf 918820091528314908) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 1135043453861691476) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 108860778528776) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90117) (lf 17248952545) (lf 111059801817096) (lf 90117)) (node (lf 1026919682161262724) (lf 981891933365026870) (lf 972888576092618820) (lf 1026919682161262724)) (node (lf 14497161414) (lf 9150503880653881835548) (lf 14497161414) (lf 14497161414)) (node (lf 16443613413) (lf 9298167939321234718810) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960357789828) (lf 3178821) (lf 7969903248337021779988) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 1008919579315667022) (lf 9003002015344788996178) (lf 92487031301390908245950482)) (node (lf 1089990970752647314) (lf 1117005965339246632) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1080994218402152652) (lf 945846088077295652) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14161191059) (lf 3375473) (lf 7969939285930133831716) (lf 14161191059)) (node (lf 135801968418967) (lf 4295295000) (lf 135801968418967) (lf 135801968418967)) (node (lf 103971162662587912732344344) (lf 9150566944242804670516) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641320629) (lf 972882535221231672) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1286173) (lf 89620667170844) (lf 129753781469226) (lf 1286173)) (node (lf 1024053) (lf 123151745450008) (lf 1024053) (lf 1024053)) (node (lf 139103322218653) (lf 1117015860944044096) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315739) (lf 118760074444888) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335435) (lf 3178773) (lf 8707854069482969071624) (lf 1335435)) (node (lf 31338833174565) (lf 981891933633462330) (lf 1062968266563715140) (lf 31338833174565)) (node (lf 129206509478091) (lf 98960341893160) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454243881) (lf 105012487815176) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13758505099) (lf 3391821) (lf 9002983966861419020308) (lf 13758505099)) (node (lf 31339638579237) (lf 1135024766928781398) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 1117024657037197352) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943823) (lf 1004413778718703654) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980840614172431630340) (lf 3539321) (lf 8117333095634495160358) (lf 83418980840614172431630340)) (node (lf 66524279136297) (lf 900818886352863256) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961242) (lf 9150485880549023481910) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147447) (lf 122610311200836) (lf 8121147447) (lf 8121147447))) (node (node (lf 778273) (lf 107214061027368) (lf 1098976173398458418) (lf 778273)) (node (lf 614467) (lf 900805692213231644) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 8265105225299742343240) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 8117233999950018412552) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1351813) (lf 3195173) (lf 747678906567671828) (lf 1351813)) (node (lf 129205167055019) (lf 13086916672) (lf 1062958370959196230) (lf 129205167055019)) (node (lf 130306960629963) (lf 1116992771199516712) (lf 130306960629963) (lf 130306960629963)) (node (lf 7315742763) (lf 1062954524547579912) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723147) (lf 3473751) (lf 93469494558756) (lf 5301723147)) (node (lf 7852171301) (lf 7526974222785304559632) (lf 7852171301) (lf 7852171301)) (node (lf 135804250415315) (lf 7379535397975390371892) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753663541484) (lf 1004411579963850794) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12282159251) (lf 107212047908880) (lf 108862791794726) (lf 12282159251)) (node (lf 136351858475188) (lf 1135007169977434136) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810525) (lf 1080966172667019322) (lf 1810525) (lf 1810525)) (node (lf 66528306077785) (lf 108864469794886) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1564815) (lf 123158389325864) (lf 972878680487919672) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 819740898383806492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942183) (lf 8265105227498765598796) (lf 942183) (lf 942183)) (node (lf 909407) (lf 8707610875103090622472) (lf 909407) (lf 909407)))) (node (node (node (lf 7305658333200028598407) (lf 3309875) (lf 101165002326036) (lf 7305658333200028598407)) (node (lf 16040452267) (lf 1008916278633300040) (lf 129756465823826) (lf 16040452267)) (node (lf 1071978770998018190) (lf 136347495432232) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7315742797) (lf 860280998322323492) (lf 7315742797) (lf 7315742797))) (node (node (lf 149535729000462) (lf 3473761) (lf 945846087204765732) (lf 149535729000462)) (node (lf 9002839869819446395028) (lf 1116971880478834704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 8043699249423435006004) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 1004421476105519154) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107194376) (lf 109964249595928) (lf 828755794488393770) (lf 84628054252200188107194376)) (node (lf 4362559541) (lf 109956800512024) (lf 4362559541) (lf 4362559541)) (node (lf 68725987057693) (lf 1008918473160097856) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956054201) (lf 14967079004) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15100813457) (lf 107214463828020) (lf 972878681561825336) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 85767544635420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 1080981565829988436) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 828737105206640648) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 120955406614536) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1135014320695902262) (lf 14496235588) (lf 88859811084653856798556166)) (node (lf 118760746303624) (lf 963856087936303132) (lf 118760746303624) (lf 118760746303624)) (node (lf 1892455) (lf 122606687084582) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3293509) (lf 115458653700116) (lf 5033517067)) (node (lf 133602945179827) (lf 117653516222499) (lf 1062968266563846232) (lf 133602945179827)) (node (lf 64327403610195) (lf 131948912214056) (lf 64327403610195) (lf 64327403610195)) (node (lf 1957999) (lf 990896932388569124) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3482023) (lf 972867686445547556) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 5637472280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 9298276004821570879540) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641205941) (lf 105015709335608) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164982626875818004) (lf 918823944650850332) (lf 8117540263416377835562) (lf 10478164982626875818004)) (node (lf 1564735) (lf 1008923970718318616) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520860) (lf 1135043453861691456) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846119099) (lf 1062972122370768988) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 9003074032256896827400) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1080971125435793466) (lf 1098999263142838340) (lf 57728185999399)) (node (lf 8634004080183119200394) (lf 98961684070440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 909832137216704520) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758603409) (lf 3457359) (lf 1098959680724336660) (lf 13758603409)) (node (lf 3557187605) (lf 1135026965952036954) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045589) (lf 819750793988456494) (lf 64327672045589) (lf 64327672045589)) (node (lf 16040714415) (lf 1004418176765280294) (lf 16040714415) (lf 16040714415))) (node (node (lf 99516339626117) (lf 3391869) (lf 8707664934791293583398) (lf 99516339626117)) (node (lf 66524816023605) (lf 1008905279020367896) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439131) (lf 1008906378532257846) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130791) (lf 134153237332036) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319067) (lf 102265520603176) (lf 118759201898546) (lf 1319067)) (node (lf 1728707) (lf 981870486713860124) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695200) (lf 8855446071655795523656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975724) (lf 6272631650169745866760) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 8117315071340380995604) (lf 2617319431)) (node (lf 1053944578863022218) (lf 123156241842240) (lf 120959835799626) (lf 1053944578863022218)) (node (lf 129757137707210) (lf 918836583665713192) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040960235) (lf 1004393986301149204) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 3211609) (lf 6789203550022498926628) (lf 9731956871)) (node (lf 101716973740181) (lf 900799095143464976) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 900818886352961588) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679219) (lf 1004423674591936554) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429905047) (lf 1008913528579162128) (lf 118758396592166) (lf 14429905047)) (node (lf 16644513972) (lf 1135009369000722456) (lf 16644513972) (lf 16644513972)) (node (lf 53332555816989) (lf 8265042167208377647162) (lf 53332555816989) (lf 53332555816989)) (node (lf 66527500640313) (lf 14966931530) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214830105) (lf 878301994572759086) (lf 1098979471933341752) (lf 2214830105)) (node (lf 118211393167559) (lf 837755296893321244) (lf 118211393167559) (lf 118211393167559)) (node (lf 106994141370981130044981282) (lf 9150593979034708475980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 7453250292487068925960) (lf 2105583) (lf 2105583)))) (node (node (node (lf 40133852274697) (lf 3506487) (lf 9002839851673342902292) (lf 40133852274697)) (node (lf 16174669969) (lf 1117002669690388552) (lf 129756868477016) (lf 16174669969)) (node (lf 63228026216531) (lf 109956800512040) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584194637) (lf 828752497765449764) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187977) (lf 3162467) (lf 1062939679261229092) (lf 1187977)) (node (lf 31339772796967) (lf 810733698323546136) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106505241) (lf 9298077846437966217268) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727597867093) (lf 1062972119552196658) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107127827) (lf 13086916632) (lf 891806189405896746) (lf 6107127827)) (node (lf 483381) (lf 1135017065582231576) (lf 483381) (lf 483381)) (node (lf 68725718491165) (lf 113255335444544) (lf 68725718491165) (lf 68725718491165)) (node (lf 1121531563521802424) (lf 15839256684) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 417827) (lf 1008913530995081268) (lf 9003002001051137835064) (lf 417827)) (node (lf 48933166964805) (lf 1134992876326354972) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 1080983764853276756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 9127362568) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 7969939270536971042824) (lf 1204357)) (node (lf 127005875364007) (lf 918836589504331834) (lf 16375513156) (lf 127005875364007)) (node (lf 58829174317131) (lf 1116978477548601372) (lf 58829174317131) (lf 58829174317131)) (node (lf 6912794663) (lf 860277697908342792) (lf 6912794663) (lf 6912794663))) (node (node (lf 1400971) (lf 3227975) (lf 134150351650836) (lf 1400971)) (node (lf 133603213631667) (lf 123158389325908) (lf 9003074078436385194076) (lf 133603213631667)) (node (lf 51132995624981) (lf 1117010363385823272) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584210991) (lf 1062954526426628132) (lf 7584210991) (lf 7584210991))) (node (node (lf 46730922074131) (lf 3277173) (lf 9003001990056021557284) (lf 46730922074131)) (node (lf 35737953558581) (lf 136347495235608) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354006221000) (lf 927841584031465526) (lf 136354006221000) (lf 136354006221000)) (node (lf 1135043461982863540) (lf 108864469516356) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10805813397) (lf 963877533110681628) (lf 1062942977796407338) (lf 10805813397)) (node (lf 516143) (lf 1080987063388209176) (lf 516143) (lf 516143)) (node (lf 794719) (lf 927851480038883400) (lf 794719) (lf 794719)) (node (lf 8389566573) (lf 1099008066416705644) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 90169885884436) (lf 4630585349)) (node (lf 57727112224777) (lf 109962102112320) (lf 115462009143366) (lf 57727112224777)) (node (lf 51132458688581) (lf 1135006070465789992) (lf 51132458688581) (lf 51132458688581)) (node (lf 108807751488355205487820872) (lf 945860934235734024) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112159850840196) (lf 3195219) (lf 747687702660694052) (lf 112159850840196)) (node (lf 64324987412501) (lf 1117024662070427760) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 1008901980485746734) (lf 1761367) (lf 1761367)) (node (lf 70926084186217) (lf 1062972118746890278) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 98966046916740) (lf 3383707) (lf 8707691956389057855526) (lf 98966046916740)) (node (lf 35737953443865) (lf 900819985864507416) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855819) (lf 9150666024534118629430) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577880247) (lf 13288333382) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826977) (lf 109962102112296) (lf 134152364916786) (lf 1826977)) (node (lf 97926681079912863791333380) (lf 1134992876326158364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942040) (lf 9298239987019668127816) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1153060609204256988) (lf 8117306057544056471560) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 93468420816916) (lf 10134560903)) (node (lf 892971) (lf 138549404860480) (lf 7969939306820854759498) (lf 892971)) (node (lf 12322920488879339945998) (lf 109955995140136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943819) (lf 9932890132) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 3440987) (lf 828752495953510436) (lf 13892706443)) (node (lf 134702322573461) (lf 810727103401459728) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 1116991671687970868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662547) (lf 122607492431922) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759285257) (lf 107212852920344) (lf 134151559610406) (lf 31337759285257)) (node (lf 94905178124557991190806554) (lf 5637668888) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605901) (lf 1008908577555513402) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643749955258445145505848) (lf 1062972121162809418) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 2214797329) (lf 900827139535339566) (lf 115461069619256) (lf 2214797329)) (node (lf 118210990497927) (lf 837755298235498524) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 1008919572671791182) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 8707628889501600137224) (lf 2056431) (lf 2056431)))) (node (node (node (lf 79791760605864921497911300) (lf 3326269) (lf 972858889278619668) (lf 79791760605864921497911300)) (node (lf 16107552912) (lf 112163272949836) (lf 134155183489116) (lf 16107552912)) (node (lf 102158438002440724053245970) (lf 1135017065582231592) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057873101) (lf 891802892548751396) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 3342691) (lf 111061680865316) (lf 3422724115)) (node (lf 101717107957927) (lf 900805692213133336) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 963869282075836468) (lf 53332287332377) (lf 53332287332377)) (node (lf 68727329169461) (lf 891817741928415288) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12550643867) (lf 123158389325848) (lf 972870983906525226) (lf 12550643867)) (node (lf 8389091357) (lf 1008918473160097816) (lf 8389091357) (lf 8389091357)) (node (lf 123709890977997) (lf 123151745450048) (lf 123709890977997) (lf 123709890977997)) (node (lf 8389615707) (lf 972892974609006674) (lf 8389615707) (lf 8389615707))) (node (node (lf 1466531) (lf 1135014320561684532) (lf 909835981346619460) (lf 1466531)) (node (lf 48933166964745) (lf 9150485866255372320796) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258181) (lf 1135030259721961556) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 74773770567688) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 8117540244724680163336) (lf 1204359)) (node (lf 1035927981531652258) (lf 102265520816186) (lf 1062964968028782660) (lf 1035927981531652258)) (node (lf 58829174300683) (lf 8855446047466539712540) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577781927) (lf 860285394489851912) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3457353) (lf 9002956945263654748180) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 981902379597906006) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133264076869) (lf 1135026961187029032) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194347) (lf 1004400584578973734) (lf 16175194347) (lf 16175194347))) (node (node (lf 46732801155093) (lf 3424633) (lf 6789167522324991524902) (lf 46732801155093)) (node (lf 35737953558569) (lf 95663149137944) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 1116992771199598646) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023543) (lf 778308) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489084564) (lf 1116999920441557020) (lf 11945934898) (lf 990879889489084564)) (node (lf 11806492703664705568800) (lf 1135039055815114776) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1843423) (lf 1080973869248577608) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 666607516205088776) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122437) (lf 3473695) (lf 738671709728833556) (lf 1122437)) (node (lf 1400875) (lf 113260637044800) (lf 129755660517446) (lf 1400875)) (node (lf 12249124504285601153092) (lf 927841584031383592) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 108807751488355205487591464) (lf 1004421473286946824) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1171471) (lf 3424597) (lf 7969741127546529169444) (lf 1171471)) (node (lf 31339638464533) (lf 79169132363792) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 7379517383576880857140) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657395039200723048) (lf 105014769516586) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3691192343) (lf 107212047581200) (lf 972868784883269670) (lf 3691192343)) (node (lf 94298575369917379513745432) (lf 963870381587218456) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8191345281055680184474) (lf 927843783054721082) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9150697582724241866934) (lf 972886383981690950) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1826971) (lf 13086916648) (lf 8707854092572713254962) (lf 1826971)) (node (lf 47834058006599) (lf 810733699129049116) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564909216) (lf 1008918473160163404) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1056863) (lf 747672309497905160) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355835527) (lf 3162419) (lf 7748434233061047418900) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 109962102210632) (lf 8707854105766852788298) (lf 11142328850567594852366)) (node (lf 131405532684431) (lf 117653516058664) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 1004421474092253204) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 828752498369429540) (lf 7600842263877932630150)) (node (lf 134702322458773) (lf 900799095949033488) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 8265042163909842763828) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315731) (lf 12819251250) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054144109948558278664) (lf 107214463729688) (lf 990883184466690086) (lf 84628054144109948558278664)) (node (lf 1126004372998078634) (lf 131948912050200) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725987057749) (lf 1117002666804314176) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775325369) (lf 14497079384) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6509830161) (lf 1080971124630487086) (lf 134152767569976) (lf 6509830161)) (node (lf 127007486173319) (lf 9297996768450533867548) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892547) (lf 9298140911126400680014) (lf 1892547) (lf 1892547)) (node (lf 2023647) (lf 7305739390291907379208) (lf 2023647) (lf 2023647)))) (node (node (node (lf 110510650499207) (lf 3473729) (lf 1098959680724041748) (lf 110510650499207)) (node (lf 32439284441139) (lf 1117004870861127756) (lf 8117540285406610391122) (lf 32439284441139)) (node (lf 133605361344659) (lf 1080976068271767592) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104396091597) (lf 12819136548) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5570453523) (lf 3342697) (lf 120957285662756) (lf 5570453523)) (node (lf 135802102669479) (lf 1116978477548142616) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 1135006070466052148) (lf 66526963769417) (lf 66526963769417)) (node (lf 112434528969722038816768052) (lf 12348809272) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12550627467) (lf 107212853018652) (lf 1098971775351947306) (lf 12550627467)) (node (lf 532509) (lf 113255335444504) (lf 532509) (lf 532509)) (node (lf 121510733389981) (lf 1008923970718318656) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599027) (lf 115455701016658) (lf 16980599027) (lf 16980599027))) (node (node (lf 125906229436549) (lf 918841538581725238) (lf 108858631045188) (lf 125906229436549)) (node (lf 57729259970569) (lf 7896125283639350624284) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 9298140915524447191126) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 7969885227341442498568) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8707773004689676255240) (lf 155653)) (node (lf 1368103) (lf 1008913531129298998) (lf 111057654333508) (lf 1368103)) (node (lf 118760746303624) (lf 9298077833243826683932) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906676901) (lf 9298276025712291807322) (lf 15906676901) (lf 15906676901))) (node (node (lf 109960827576454) (lf 3195205) (lf 8117477200926966628372) (lf 109960827576454)) (node (lf 92487031319405306755432466) (lf 1080977173353726030) (lf 1098993765584797778) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 117653516222504) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135039063399416012) (lf 1004418176631062564) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 12013723795) (lf 3408241) (lf 8117513238520078680100) (lf 12013723795)) (node (lf 135801968320663) (lf 109955994943512) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 9150593965840568942644) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664576181) (lf 1004421476508172344) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946378261) (lf 107212853215260) (lf 134151828045866) (lf 1946378261)) (node (lf 8389042205) (lf 131948912214040) (lf 8389042205) (lf 8389042205)) (node (lf 139103053652125) (lf 1135030259721961536) (lf 139103053652125) (lf 139103053652125)) (node (lf 16846315707) (lf 1062972122102333528) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597579) (lf 3277077) (lf 9003001974662858768392) (lf 1597579)) (node (lf 22542605918217) (lf 1008908582051905594) (lf 1098997064119550020) (lf 22542605918217)) (node (lf 120410282221707) (lf 900818886352863272) (lf 120410282221707) (lf 120410282221707)) (node (lf 66527500755017) (lf 122604673859592) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13758603403) (lf 3457357) (lf 990873288862040084) (lf 13758603403)) (node (lf 31339638579221) (lf 1008926176385433690) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 1135039055815114792) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040943791) (lf 12819152934) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 765703203097755686) (lf 83418980840616371454885892)) (node (lf 66524279136281) (lf 918833285130780696) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357895706) (lf 8265060179407863906358) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986896983) (lf 12818645060) (lf 7986896983) (lf 7986896983))) (node (node (lf 188431) (lf 107214463729704) (lf 8707755013380910923826) (lf 188431)) (node (lf 680003) (lf 918820090991149084) (lf 680003) (lf 680003)) (node (lf 12987084341976450695256) (lf 9150548940839411433544) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224653533) (lf 666607518621007880) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 91269397528596) (lf 11074183301)) (node (lf 837765199679471754) (lf 117660831105088) (lf 1098987168515031110) (lf 837765199679471754)) (node (lf 14832738507) (lf 1135007169977434152) (lf 14832738507) (lf 14832738507)) (node (lf 8255266859) (lf 1098983321566609416) (lf 8255266859) (lf 8255266859))) (node (node (lf 5301723143) (lf 3490135) (lf 7969759141945038684196) (lf 5301723143)) (node (lf 7852171285) (lf 810727101253877776) (lf 7852171285) (lf 7852171285)) (node (lf 119311441748119) (lf 837768492375031860) (lf 119311441748119) (lf 119311441748119)) (node (lf 1990771) (lf 1004413778987139114) (lf 1990771) (lf 1990771))) (node (node (lf 14429642899) (lf 900827137522073616) (lf 891803992664358950) (lf 14429642899)) (node (lf 136351858475188) (lf 102258876825624) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555817045) (lf 1116994970222854202) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528306077753) (lf 1062972120894373958) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1826959) (lf 131954482479144) (lf 990893079265837112) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 7527091322972686172188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843843) (lf 9150548943038434689100) (lf 843843) (lf 843843)) (node (lf 115457138689183988937637950) (lf 6789167505832317108232) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1122313) (lf 3326259) (lf 7748461254658811691028) (lf 1122313)) (node (lf 11745419407) (lf 1008916280780783688) (lf 134154512400466) (lf 11745419407)) (node (lf 8781650092016033906830) (lf 138546787123240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194661) (lf 860285396368900132) (lf 7584194661) (lf 7584194661))) (node (node (lf 1224996691971784712) (lf 3490145) (lf 972867685371641892) (lf 1224996691971784712)) (node (lf 1098977826827436180) (lf 1134986279256752144) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769431) (lf 8265060178308352278580) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867123) (lf 1004423675128807474) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269787) (lf 112161125400600) (lf 101166478721066) (lf 1269787)) (node (lf 532539) (lf 963880277192015896) (lf 532539) (lf 532539)) (node (lf 68725718556749) (lf 1080976068271767616) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153058410315284696) (lf 1564776) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 123156108116112) (lf 900827139937992756) (lf 8707836081472738623544) (lf 123156108116112)) (node (lf 8486466154191170060422) (lf 1008892084880932892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 1117010363385823316) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 8707691939896383438856) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 9127657480) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 102265520652346) (lf 14764703812) (lf 88859811120682653817520134)) (node (lf 14497161352) (lf 981870486714220572) (lf 14497161352) (lf 14497161352)) (node (lf 7986815079) (lf 122608834625599) (lf 7986815079) (lf 7986815079))) (node (node (lf 9814001136677396004875) (lf 3342661) (lf 120956211920916) (lf 9814001136677396004875)) (node (lf 102816485367955) (lf 117653516222531) (lf 1098997064119681112) (lf 102816485367955)) (node (lf 48933972369429) (lf 136347495596072) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584211051) (lf 1004423674189283364) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161436819) (lf 3506545) (lf 8707836070477622345764) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 117653515862040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570696) (lf 7527109351664846848054) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664461493) (lf 101162049855544) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537361557) (lf 918841536836894748) (lf 8707836073776157229098) (lf 10537361557)) (node (lf 532543) (lf 1080981565829988376) (lf 532543) (lf 532543)) (node (lf 1135028616763637916) (lf 918844280784126024) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9298289549712696230074) (lf 1099000919389798492) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1089541) (lf 3424537) (lf 6567779561946705330196) (lf 1089541)) (node (lf 57727112241161) (lf 1116999922454822970) (lf 129749620686916) (lf 57727112241161)) (node (lf 8634058123378647646346) (lf 963869282075574312) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642281) (lf 12818907144) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13758603397) (lf 3490127) (lf 9003074038853966594068) (lf 13758603397)) (node (lf 7852171315) (lf 1080987068958376032) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 95663149285422) (lf 64327135043605) (lf 64327135043605)) (node (lf 8855513644349823500462) (lf 1004421475300212774) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 810733704834072708) (lf 3416479) (lf 828753595465138214) (lf 810733704834072708)) (node (lf 31339638497305) (lf 1080962874132037656) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139083) (lf 1080963973643927606) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130775) (lf 134155384815684) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319063) (lf 107214866432040) (lf 120958225186866) (lf 1319063)) (node (lf 46734412161093) (lf 1008892084880736284) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450662432) (lf 9150593976835685220424) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153060609606975708) (lf 6789140484234552836104) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 747678908983590932) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 123158389325888) (lf 13556842570) (lf 8633913991695749628042)) (node (lf 1695823) (lf 102260219002920) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 122605479165972) (lf 16846266603) (lf 16846266603))) (node (node (lf 11745239183) (lf 3277145) (lf 801730898189238308) (lf 11745239183)) (node (lf 134702591025331) (lf 79170474672144) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 918833285130879028) (lf 135804116066455) (lf 135804116066455)) (node (lf 7718199347) (lf 105014769811498) (lf 7718199347) (lf 7718199347))) (node (node (lf 963870385950048390) (lf 1080971122617221136) (lf 120957419880486) (lf 963870385950048390)) (node (lf 1531963) (lf 109955995140120) (lf 1531963) (lf 1531963)) (node (lf 51133398294605) (lf 9298059835337991585850) (lf 51133398294605) (lf 51133398294605)) (node (lf 113643749955258445950943320) (lf 1004418179181199434) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 2214830097) (lf 837765199141748782) (lf 108863999754296) (lf 2214830097)) (node (lf 127007486189767) (lf 7379535384781250838556) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 9298167931624653324364) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 93467615510536) (lf 2105567) (lf 2105567)))) (node (node (node (lf 40134926016521) (lf 3522871) (lf 909808493555908628) (lf 40134926016521)) (node (lf 1425552) (lf 1117002671837872200) (lf 134154915053656) (lf 1425552)) (node (lf 50033618214931) (lf 1008916274136809512) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389501005) (lf 105014366863396) (lf 8389501005) (lf 8389501005))) (node (node (lf 1319057) (lf 3195235) (lf 1098968476817063972) (lf 1319057)) (node (lf 31339772698647) (lf 819740897712504856) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882073) (lf 927840484922605620) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727597867061) (lf 1099000916571226162) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107389979) (lf 117658683621400) (lf 909820588183814186) (lf 6107389979)) (node (lf 8389091381) (lf 112155823800344) (lf 8389091381) (lf 8389091381)) (node (lf 105181121531399715726983244) (lf 1117005965339246656) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153058410315055288) (lf 15838576735) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1351843) (lf 1080971125033140276) (lf 1062950674377801784) (lf 1351843)) (node (lf 57729259987013) (lf 7527172387765978988572) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1135026961187029076) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 945830694041976840) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 8117513223126915891208) (lf 1335429)) (node (lf 127005338427527) (lf 918841538850160698) (lf 972892974139195460) (lf 127005338427527)) (node (lf 58829979623499) (lf 1134992876326518812) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911047) (lf 1004392885984198664) (lf 16040911047) (lf 16040911047))) (node (node (lf 1663115) (lf 3260743) (lf 7969939277134040809492) (lf 1663115)) (node (lf 6863008549520194945170) (lf 131954482479188) (lf 1099008059235991656) (lf 6863008549520194945170)) (node (lf 64327135158341) (lf 1135024762163740712) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449960527) (lf 1098983323445657636) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944596496389) (lf 3309941) (lf 1062939679261524004) (lf 15944596496389)) (node (lf 31339772813353) (lf 138546786926616) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454570696) (lf 100061195796534) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1117027414004498612) (lf 122608834625604) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 121506840682645) (lf 981891931620196380) (lf 1098971775352242218) (lf 121506840682645)) (node (lf 1564859) (lf 1117015860944044056) (lf 1564859) (lf 1564859)) (node (lf 778331) (lf 963880277192114248) (lf 778331) (lf 778331)) (node (lf 8389566557) (lf 6051198663690790535176) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 7748371182666264117268) (lf 2483200005)) (node (lf 57728185999369) (lf 109964249595968) (lf 118760544075846) (lf 57728185999369)) (node (lf 59928551710789) (lf 100059853537320) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487820840) (lf 945830694914506760) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112160656195722) (lf 3227987) (lf 7305658340891777351716) (lf 112160656195722)) (node (lf 3825639461) (lf 1135039060579942512) (lf 3825639461) (lf 3825639461)) (node (lf 48934106587207) (lf 1080959575597416494) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577380161132323242088) (lf 1099000915765919782) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 810733704834072708) (lf 3506559) (lf 909818389160558630) (lf 810733704834072708)) (node (lf 66524816023593) (lf 918834384642424856) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855771) (lf 9298276005921082507318) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577781975) (lf 14966898758) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269911) (lf 109964249595944) (lf 8707809056576439468082) (lf 1269911)) (node (lf 97926681115941660810297348) (lf 783712102706954268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764448) (lf 927853679062138956) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1056891) (lf 8707601867903835865096) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 6789203541226405904404) (lf 11208302727)) (node (lf 892965) (lf 138551552344128) (lf 8117513259410799607882) (lf 892965)) (node (lf 12322920488879339913230) (lf 112155286831144) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943787) (lf 14966489108) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3490139) (lf 101166076067876) (lf 11745222791)) (node (lf 101716973625493) (lf 9150395787665754980368) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1135006070465888308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443662515) (lf 891817741525762098) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945329673) (lf 10939072536) (lf 9002956955159259398182) (lf 48929945329673)) (node (lf 102816351084699) (lf 117653516058648) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398229021) (lf 1135009369000935482) (lf 51133398229021) (lf 51133398229021)) (node (lf 113643749955257345633878072) (lf 1099000918181838922) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 4362346521) (lf 918841538044854318) (lf 118759604551736) (lf 4362346521)) (node (lf 127007083520135) (lf 8264979100320919928860) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876131) (lf 1117005965339295822) (lf 1876131) (lf 1876131)) (node (lf 2056415) (lf 97865662087176) (lf 2056415) (lf 2056415)))) (node (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 990873288056537108) (lf 79791760605869319544422404)) (node (lf 16107552912) (lf 963882483530252364) (lf 15838576744) (lf 16107552912)) (node (lf 102158438020455122562727954) (lf 112155823800360) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104127639757) (lf 1004411579561197604) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5570207763) (lf 3178857) (lf 7969903257133114802212) (lf 5570207763)) (node (lf 101717107957911) (lf 918820090991050776) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 981883680853753908) (lf 66526426865737) (lf 66526426865737)) (node (lf 112434676557187077582389332) (lf 1004411580903374904) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14698127515) (lf 131954482479128) (lf 990885382684442666) (lf 14698127515)) (node (lf 532533) (lf 1080976068271767576) (lf 532533) (lf 532533)) (node (lf 139103322218715) (lf 131948912214080) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 1004421478253002834) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 878304194132918326) (lf 13288128580) (lf 1351717)) (node (lf 57729259986953) (lf 9298059818845317169180) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 1117024657037197396) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 1062924286098440200) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 972852293282758664) (lf 1335431)) (node (lf 1035923583015338118) (lf 107214866645050) (lf 1098993765584617540) (lf 1035923583015338118)) (node (lf 99740291233317385855918146) (lf 9298167905236374257692) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15503777959) (lf 1004400582565707784) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624369291) (lf 3162443) (lf 8117540251321749930004) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 1008923977362178134) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672078421) (lf 1080987063388209192) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194343) (lf 1004403883113906214) (lf 16175194343) (lf 16175194343))) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 765703200681836582) (lf 83417800140907063963435012)) (node (lf 35737953558553) (lf 819754091852234776) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626072694859) (lf 1135007169977516086) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121147507) (lf 1826884) (lf 8121147507) (lf 8121147507))) (node (node (lf 270363) (lf 1134996726765027356) (lf 972875381953036338) (lf 270363)) (node (lf 1597507) (lf 810733698323644444) (lf 1597507) (lf 1597507)) (node (lf 1827035) (lf 1117002666804412488) (lf 1827035) (lf 1827035)) (node (lf 139105067245789) (lf 81372987424776) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 9002749779680795328532) (lf 10000343173)) (node (lf 3959808043) (lf 113262784528448) (lf 134153707094086) (lf 3959808043)) (node (lf 1495245658989871172) (lf 100061195714600) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 108807751488355205353373736) (lf 990896930509520904) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3154255887) (lf 3359063) (lf 8117315080136474017828) (lf 3154255887)) (node (lf 64325255864357) (lf 1008885487810838544) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 819754093865517108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657395039200706664) (lf 122606955561002) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5838675991) (lf 878287698908119056) (lf 91266444984358) (lf 5838675991)) (node (lf 94300641405253634983526424) (lf 1008906378532012056) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956933029675162) (lf 102260219052090) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2039929) (lf 1004421477447696454) (lf 2039929) (lf 2039929))) (node (node (lf 1237135) (lf 117660831105064) (lf 1062947375842918450) (lf 1237135)) (node (lf 56630687948871) (lf 810733700471226396) (lf 56630687948871) (lf 56630687948871)) (node (lf 843877) (lf 1080976068271833164) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 91268592222216) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208417415) (lf 3195187) (lf 801722104512135188) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 109964249694280) (lf 118761349382226) (lf 11142328850567594819598)) (node (lf 1071978770998051014) (lf 119852807749672) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224444023324234301610) (lf 105013293416468) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 3375457) (lf 8707691955289546227748) (lf 1187857)) (node (lf 828761849185206420) (lf 8043708236831480463376) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106603593) (lf 9150485879449511854132) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846315699) (lf 11946156082) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107210772) (lf 107214597963800) (lf 1062940778773151782) (lf 84628054252200188107210772)) (node (lf 1126004372998078618) (lf 136347495432216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555767837) (lf 1135017065582231616) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956283609) (lf 14496292952) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6510092321) (lf 1116999921649516590) (lf 8117513249515194957880) (lf 6510092321)) (node (lf 127008023044231) (lf 900805692213428252) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892515) (lf 8855446074954330406990) (lf 1892515) (lf 1892515)) (node (lf 2023615) (lf 101164197019656) (lf 2023615) (lf 2023615)))) (node (node (node (lf 79174032212100) (lf 3506497) (lf 891794097059708948) (lf 79174032212100)) (node (lf 63225610002451) (lf 1135019269370642508) (lf 9002984000946279481426) (lf 63225610002451)) (node (lf 1089990970954113218) (lf 1117004865827602472) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104127590605) (lf 11006631972) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 3539307) (lf 11006705700) (lf 10134659219)) (node (lf 135802102669463) (lf 1134992876326060056) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287234073) (lf 8265105214304626065460) (lf 53332287234073) (lf 53332287234073)) (node (lf 112434676543674628493180980) (lf 14966784056) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14698111115) (lf 878301993364799516) (lf 8707755008982864412714) (lf 14698111115)) (node (lf 1024065) (lf 1117005965339246616) (lf 1024065) (lf 1024065)) (node (lf 139103053766813) (lf 1008926169741606976) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 1062972121699680338) (lf 16980599019) (lf 16980599019))) (node (node (lf 98967120789636) (lf 927848737836482614) (lf 1062958370958917700) (lf 98967120789636)) (node (lf 57730333745161) (lf 8043699236229295472668) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564549) (lf 8855446079352376918102) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 891787499989942280) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 115457848393736) (lf 286725)) (node (lf 30239724216359) (lf 1080971125167358006) (lf 1062960569982206020) (lf 30239724216359)) (node (lf 13490503816) (lf 927827290783072284) (lf 13490503816) (lf 13490503816)) (node (lf 16443547813) (lf 9150666047623862812768) (lf 16443547813) (lf 16443547813))) (node (node (lf 109960827576452) (lf 3227973) (lf 909808495569223700) (lf 109960827576452)) (node (lf 102816619602099) (lf 1117005970372755534) (lf 990910672257384536) (lf 102816619602099)) (node (lf 51133264076883) (lf 119852807913512) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135037413930598604) (lf 972882533879054372) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161207443) (lf 3441009) (lf 9002956954059747770404) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 112155286634520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930391) (lf 9150666023434607001652) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104933028069) (lf 990896933730746424) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2214830101) (lf 900809546141335580) (lf 8117513241818613563434) (lf 2214830101)) (node (lf 1024029) (lf 136347495596056) (lf 1024029) (lf 1024029)) (node (lf 1135030266232520908) (lf 1117024657037197376) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16846250203) (lf 1099000919121363032) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1335443) (lf 3293461) (lf 1062924286098735112) (lf 1335443)) (node (lf 57727112241189) (lf 1008913531397734458) (lf 120953259130948) (lf 57727112241189)) (node (lf 8634058124478226456770) (lf 918833285130780712) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66527500754985) (lf 891817738707189768) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10537279621) (lf 3359055) (lf 8707854076080038838292) (lf 10537279621)) (node (lf 64325255864371) (lf 1080983770423492698) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 1135043453861691432) (lf 64327672045637) (lf 64327672045637)) (node (lf 16040911055) (lf 11140849702) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840616371656237060) (lf 3219847) (lf 9002776811174164250662) (lf 83418980840616371656237060)) (node (lf 35737953542185) (lf 98961684070424) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439179) (lf 9150512902146787754038) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986667575) (lf 129755190755396) (lf 7986667575) (lf 7986667575))) (node (node (lf 778255) (lf 100066497314856) (lf 111062620389426) (lf 778255)) (node (lf 1630403) (lf 85767544438812) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517664) (lf 8265123239698251857992) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139104664527069) (lf 8707529810309797806088) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1105927) (lf 3309861) (lf 7748380189865518874644) (lf 1105927)) (node (lf 1053944579064422562) (lf 119857706909760) (lf 115462277578826) (lf 1053944579064422562)) (node (lf 15906480331) (lf 102258876825640) (lf 15906480331) (lf 15906480331)) (node (lf 7181262891) (lf 860277698713649172) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3539287) (lf 765702103586127908) (lf 5301985295)) (node (lf 64324987297813) (lf 819734300642836496) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 9150422829054728552500) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255348851) (lf 12819185706) (lf 8255348851) (lf 8255348851))) (node (node (lf 12282159239) (lf 918841536031588368) (lf 8707755006783841157158) (lf 12282159239)) (node (lf 136351858475188) (lf 102260219002904) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555817037) (lf 1135009369000771642) (lf 53332555817037) (lf 53332555817037)) (node (lf 66528305946681) (lf 1099000917913403462) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8191210140627507527822) (lf 136352529055784) (lf 101162049634360) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 819740899725983772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843811) (lf 8265123241897275113548) (lf 843811) (lf 843811)) (node (lf 2105595) (lf 765686708007419912) (lf 2105595) (lf 2105595)))) (node (node (node (lf 22541666164743) (lf 3359031) (lf 828743702276407316) (lf 22541666164743)) (node (lf 16040452263) (lf 1080973872671359048) (lf 120960775323736) (lf 16040452263)) (node (lf 1728595) (lf 918844280247222312) (lf 1728595) (lf 1728595)) (node (lf 68727060930637) (lf 1004400584444756004) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 149535729000456) (lf 3514795) (lf 990882084149559332) (lf 149535729000456)) (node (lf 1098979476296204436) (lf 9298140877041540218896) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348761) (lf 8855355988668131672116) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306159701) (lf 1062954527366152242) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1946378251) (lf 112163272884248) (lf 7969822195638356869162) (lf 1946378251)) (node (lf 4362559517) (lf 1008916274136809496) (lf 4362559517) (lf 4362559517)) (node (lf 51132995575837) (lf 1117004865827602496) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153058410315284664) (lf 852063) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 303139) (lf 107214463991860) (lf 990893080071340088) (lf 303139)) (node (lf 8486466157489704943750) (lf 1080949679992602652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 1135024762163740756) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 891787497708224520) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 129751499767816) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 107214866481210) (lf 852036) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1008892084881096732) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 108864469721158) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171595) (lf 3162439) (lf 9932963860) (lf 1171595)) (node (lf 133603213615283) (lf 117660831105108) (lf 9003074076237361938520) (lf 133603213615283)) (node (lf 51132995625029) (lf 138546787287080) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584211047) (lf 105014367158308) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 9002983975657512042532) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 123151745089560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687688) (lf 900819985864589366) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135043461982863588) (lf 1062972119954849848) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121506572230805) (lf 927848736091652124) (lf 9002983978956046925866) (lf 121506572230805)) (node (lf 516155) (lf 1117010363385823256) (lf 516155) (lf 516155)) (node (lf 1135030266232406172) (lf 8855355999663247949896) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2072701) (lf 129755190755432) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3473689) (lf 6789140490831622602772) (lf 1409359877)) (node (lf 31338833158153) (lf 1135009371618508858) (lf 134148204068932) (lf 31338833158153)) (node (lf 8634058124478159274122) (lf 1008905279020367912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 9127583752) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 85771571773572) (lf 3539279) (lf 6272640672762163413028) (lf 85771571773572)) (node (lf 29140480991253) (lf 1117015865977405536) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 900815588623450158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 1004423674323501094) (lf 1974385) (lf 1974385))) (node (node (lf 85771907383428) (lf 3506557) (lf 101166210285606) (lf 85771907383428)) (node (lf 66524279119913) (lf 1116991671687872536) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733373595) (lf 1135007169977679926) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130743) (lf 1004413780866187334) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319055) (lf 10939269160) (lf 11946229810) (lf 1319055)) (node (lf 97926681115943860034904130) (lf 1080949679992406044) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345474265) (lf 9298167929425630068808) (lf 141302345474265) (lf 141302345474265)) (node (lf 1153060609606910172) (lf 90169080578056) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 9002758786880050085908) (lf 4765048839)) (node (lf 352293) (lf 131954482479168) (lf 129755928952906) (lf 352293)) (node (lf 61028197556295) (lf 1116994970222805032) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 891817739512496148) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892722831) (lf 3359067) (lf 97867541135396) (lf 13892722831)) (node (lf 99517816152213) (lf 1008885487810969616) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 98961684168756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 1004403883919212594) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301653) (lf 1116999919636250640) (lf 11140923430) (lf 31337759301653)) (node (lf 3959840811) (lf 112155286831128) (lf 3959840811) (lf 3959840811)) (node (lf 68725718605909) (lf 8265060181606887161914) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643749955258445950812216) (lf 1004421477716131914) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 4362346525) (lf 95668450885678) (lf 8707755016679445807160) (lf 4362346525)) (node (lf 113812943986823) (lf 7527109337371195686940) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925349) (lf 963883575726997582) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 8117333079141820743688) (lf 2105535) (lf 2105535)))) (node (node (node (lf 40134926082057) (lf 3277113) (lf 9932668948) (lf 40134926082057)) (node (lf 1966254) (lf 1135017070347386952) (lf 14764802140) (lf 1966254)) (node (lf 102158438020456222141603906) (lf 1080973869248479272) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 110016824881924623630630988) (lf 122606552907812) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1204243) (lf 3260771) (lf 108862657576996) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 837755296490422296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 8043708256622689763380) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528306045013) (lf 105015709040696) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10537361555) (lf 117660831105048) (lf 11409063978) (lf 10537361555)) (node (lf 483357) (lf 963882476215304216) (lf 483357) (lf 483357)) (node (lf 105181121517887267174711324) (lf 117653516222528) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1153058410180837560) (lf 16375513183) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1368227) (lf 1116991674574110772) (lf 1098979471933636664) (lf 1368227)) (node (lf 40136939708425) (lf 900805693018800156) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 1080987063388209236) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 972852292208853000) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 945830695518486536) (lf 1597573)) (node (lf 127005875298439) (lf 927843788759089210) (lf 990907372917112900) (lf 127005875298439)) (node (lf 58829979639883) (lf 8265123215508996046876) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 1004393985495842824) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3342663) (lf 8117513229723985657876) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 136352529055828) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 46734814781461) (lf 1008926169741606952) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927759) (lf 1099000915631702052) (lf 7449927759) (lf 7449927759))) (node (node (lf 29139004497941) (lf 3252619) (lf 1098968476817358884) (lf 29139004497941)) (node (lf 31339772813337) (lf 819750793317302296) (lf 31339772813337) (lf 31339772813337)) (node (lf 136354476007624) (lf 1008906378532094006) (lf 136354476007624) (lf 136354476007624)) (node (lf 1135041812513980596) (lf 122609103093828) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14832378013) (lf 1008913529384468508) (lf 101167015591986) (lf 14832378013)) (node (lf 1564855) (lf 1135030259721961496) (lf 1564855) (lf 1564855)) (node (lf 778327) (lf 981894675970031688) (lf 778327) (lf 778327)) (node (lf 8389501021) (lf 6567707497755597504520) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 7969732111551181389844) (lf 4630683653)) (node (lf 10920940896786378440712) (lf 112161125400640) (lf 120959567364166) (lf 10920940896786378440712)) (node (lf 59929625469003) (lf 900819985864507432) (lf 59929625469003) (lf 59929625469003)) (node (lf 108807456308923179341512744) (lf 1004418174752014344) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112160656146564) (lf 3277139) (lf 91270471270436) (lf 112160656146564)) (node (lf 3825639445) (lf 1135043458626453624) (lf 3825639445) (lf 3825639445)) (node (lf 65426781003847) (lf 6863008549512073887796) (lf 65426781003847) (lf 65426781003847)) (node (lf 1657386792662171752) (lf 860285396771553322) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 98966516703364) (lf 3539327) (lf 11140628518) (lf 98966516703364)) (node (lf 66524816023577) (lf 927841584031383576) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407790235) (lf 900822184887844922) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577781943) (lf 945864786217418822) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269903) (lf 113260637044776) (lf 9002956961756329164850) (lf 1269903)) (node (lf 97926681115943859833552900) (lf 6715425576528734748700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005191840) (lf 963882476215369804) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056887) (lf 9002749773083725561864) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 801722102096216084) (lf 13355786375)) (node (lf 164933992267812) (lf 918844288233209928) (lf 9002956974950468698186) (lf 164933992267812)) (node (lf 131405532717255) (lf 113254932676648) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 945837291984273428) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706439) (lf 3244381) (lf 7969822192339821985828) (lf 13892706439)) (node (lf 134702591025317) (lf 1008885487811166224) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 900818887158333492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880275) (lf 1004411580500721714) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846101) (lf 13086556184) (lf 972868785957175334) (lf 48932092846101)) (node (lf 138001260109995) (lf 119852807749656) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 918844280247222336) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554777) (lf 14093639762) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6509830169) (lf 107214061338670) (lf 12348883000) (lf 6509830169)) (node (lf 127008023109831) (lf 8855274910680699322396) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925351) (lf 1135020364117213262) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 8707664918298619166728) (lf 2056383) (lf 2056383)))) (node (node (node (lf 79791760605869320014209030) (lf 3375425) (lf 81370840334356) (lf 79791760605869320014209030)) (node (lf 1966224) (lf 981896882039767116) (lf 16375513192) (lf 1966224)) (node (lf 102158438020456222074355730) (lf 981896874993221672) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104396091621) (lf 909832139095752740) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422740499) (lf 3211625) (lf 115459727441956) (lf 3422740499)) (node (lf 135802102669491) (lf 85767544340504) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972287513) (lf 1008905279020630068) (lf 48933972287513) (lf 48933972287513)) (node (lf 112434676557187077582389300) (lf 1004413779926663224) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12550627475) (lf 136352529055768) (lf 93465468239914) (lf 12550627475)) (node (lf 4362510365) (lf 1117004865827602456) (lf 4362510365) (lf 4362510365)) (node (lf 123709890977949) (lf 136347495596096) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255266875) (lf 1004423677276291154) (lf 8255266875) (lf 8255266875))) (node (node (lf 3557105701) (lf 107214598045750) (lf 945864778902454340) (lf 3557105701)) (node (lf 57730333745221) (lf 7600977378459460927516) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852630117) (lf 1135039055815114836) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 1098953083654275080) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1597575) (lf 3490065) (lf 8707836055084459556872) (lf 1597575)) (node (lf 1035927981061849222) (lf 963877535123947578) (lf 990910671452045380) (lf 1035927981061849222)) (node (lf 99740291233316286277107722) (lf 819754091852234792) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1108016365720617126) (lf 860288693024784392) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624500363) (lf 3244363) (lf 972858890352525332) (lf 13624500363)) (node (lf 1482805) (lf 1080981571400237142) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 1117015860944044072) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194319) (lf 122606687125542) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980732527781374738436) (lf 3473785) (lf 7305676356389798494246) (lf 83418980732527781374738436)) (node (lf 66524816023607) (lf 837768490630152216) (lf 66524816023607) (lf 66524816023607)) (node (lf 50033349713947) (lf 900819986669961270) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147495) (lf 122609640030276) (lf 8121147495) (lf 8121147495))) (node (node (lf 270359) (lf 1135014318951071772) (lf 97863514751026) (lf 270359)) (node (lf 565315) (lf 837755296490520604) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 1135017065582329928) (lf 1827031) (lf 1827031)) (node (lf 139105067180253) (lf 7748299118475156291592) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 6272640663966070390804) (lf 11074084997)) (node (lf 58827831861259) (lf 5637668899) (lf 972886378143219782) (lf 58827831861259)) (node (lf 1495254456089550922) (lf 1008906378532012072) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 1925227) (lf 105012488110088) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3408215) (lf 8707610890496253411364) (lf 5301739535)) (node (lf 64325255864341) (lf 1116971880478343184) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 9150404814656219037748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175194349) (lf 891817740988891178) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838659603) (lf 107212047712272) (lf 1062940778772856870) (lf 5838659603)) (node (lf 136901614297269) (lf 1080963973643681816) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029609626) (lf 981886979388473402) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528440393833) (lf 990900782491205702) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1564823) (lf 119859854393384) (lf 12348588088) (lf 1564823)) (node (lf 47834057990151) (lf 9150395794262824747036) (lf 47834057990151) (lf 47834057990151)) (node (lf 942181) (lf 1117004865827668044) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 7969741112153366380552) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355901063) (lf 3227955) (lf 9002812830075578630164) (lf 13355901063)) (node (lf 11745452199) (lf 963880284506996808) (lf 120960372670546) (lf 11745452199)) (node (lf 999912930287337614) (lf 123151745286184) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1941613) (lf 1099000914557960212) (lf 1941613) (lf 1941613))) (node (node (lf 1224996691971784712) (lf 3408225) (lf 9002839860469435924516) (lf 1224996691971784712)) (node (lf 1098979476296319140) (lf 8265069165716397735952) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882133) (lf 9298059832039456702516) (lf 66526426882133) (lf 66526426882133)) (node (lf 16309182643) (lf 14966734898) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252196339615170568) (lf 107214866432024) (lf 97867943788586) (lf 84628054252196339615170568)) (node (lf 1126004372998013082) (lf 138546787123224) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725987057741) (lf 112155823800384) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956283577) (lf 14967046232) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805813393) (lf 1135002774548742190) (lf 8707809059874974351416) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 918820090991345692) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990891) (lf 981902372551442516) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 7969822176946659196936) (lf 1958111) (lf 1958111)))) (node (node (node (lf 900799099506311300) (lf 3522881) (lf 111060607123476) (lf 900799099506311300)) (node (lf 63225878437907) (lf 113262784577614) (lf 990907373722501202) (lf 63225878437907)) (node (lf 981902380672499858) (lf 1135019264605519912) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298240007368016167116) (lf 14966620196) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10403094675) (lf 3244397) (lf 129753378816036) (lf 10403094675)) (node (lf 100617327796375) (lf 98959536488472) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 9150548929844295155764) (lf 66526963769369) (lf 66526963769369)) (node (lf 112434676557187076642734132) (lf 945860937456959544) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14698373275) (lf 837759151358033948) (lf 115460130095146) (lf 14698373275)) (node (lf 8389140509) (lf 117653516222488) (lf 8389140509) (lf 8389140509)) (node (lf 139103322218701) (lf 1135026961187029056) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599003) (lf 1099000918718709842) (lf 16980599003) (lf 16980599003))) (node (node (lf 125355399856260) (lf 107214598209590) (lf 1098987168514752580) (lf 125355399856260)) (node (lf 12101532535098123534344) (lf 8265060165114212745244) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7852564517) (lf 9150593984532266614870) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 8707754990291166740488) (lf 17249018097) (lf 17249018097)))))))
set_option maxRecDepth 524288 in
private def p34254 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174c0ff53b18bb6007c98f53af8b261fdc2d453aba756122c25284a120e14eae9d58499092a41ca9d5d095095a48529b8d3ab26e22c1418e8c36a6e30ccc9b853ad8efe15f43d653ab969a343c1908c5289030eac2405049a75644ec2569048a75712942509042a08f4eac82384ad22714eae24c849520854ea62e681fea74f126490b53a5895a126490c53a382da1de42348522a7431e041ad5039a072438c818849321cd16b62c985ac971713e427884df17154a1e910909f09524a1a9cfc69d0d3617aa9cec8e11237247448d539b8b2607442ae85a8a7334e649cd8b03063e2c029cdc337064a30d29ccc33906460cd45985397a72e255c19b89b0a72f0ce419a8960a72b01549c9c03d00f94e4683d9225091a48728a0d0a92456125c9414d458f921f443d44c43873e00dc09193550769120636f84809683310c5a04bd99a8a2fa41b28bd8a09f413c8aa849722814e3e72f8f7f092e3cb2240c10d09012b8e6468b8700d22b8a5a4cb5d06ca2d229c6c7fb260e4de42f549c7938e29441998976a71729441b38a2ca713010404353878bb6007c10f435d872a0d7268dc03f00aa01f2621cd1b06660c746214d1b98c60c8468d4b4196822c4c18d8b5ca70b005c00f807ca70700f40979381803601f29bfc59f0b3614429bec055043d4dee2ce859f08f94de630d86170fc50a0e0f582829a8b0dbc1bd8d44a6ef0eac0818480a6eb1e041ae5039a6ea40d42479038a6eb12a424b9104a60f1fec9835373875612029b8cb3306362d329b7c60503fd4db6307804d0c724dae03a936991f2205646d8814a58f00f40414855a58e21529b3c0bd04b90d7e1ca835ea6cb0e543c0835ea6c7196c04f824aa6c307a4025820ea47f17cc31c46a58d521a942f543b1873e0ec22ddc8030b7547e691f922107ea47e291fc3fb07de48fa9afc5011b454d7627684e709d636b2956c3fb0be60ed2828cfc520a205548b34cbfa55a4d749af8cb9066e32fa9afc31d064a334a9aed2ad165e2c7418f8b20825b0114096535b8fa21f1c3b65359872a1b4436a835a840707b410153578bf20eda445c8db1115209e46d882683fb010c0fe42038086080a9aac88d105321d44145353a02a409424a8ff0a6a3175c2ec878ca69f173c2e8878c8e33187438c534d8fae1f4c3e88213061e06f4134534b8fae1f4c10a8268a69313c42d444618b36033c23053478b261fcc2d5420183da0b6c1005345a6421fe43f15343874e16842cf83e6a68305542528122a67f09a404c80d908554b1636584a501e61bf4962828490b7249442d533d83da0b54100c04504014ce699c9211267717f493c53398bee17e49095337821a1212177c39105dd4cd64088884a667136c2738b6ca6170e34985533180660eca997c3a700b603641f3421d83de0184133821ca65b0bcc38c532b89b6139c5c44429812a10a2994c17502e210a2993c59f0d1200ac0b781c6a64b24cc42a53238b2616ac0c588df106724b441953218efa1dec2f540b98ca61ab205ac0b5002202e298fc1ef04394c7604a842a8e3307bc38c531b9fd6400e807843520054c663bf857d0f5d4c5e0b48524a59f168406c92cea62b025421653138b26077498585ab262321f4472c8e711c94c3e02181fea61b0e4418d930b83ba0e6a984c04125a200aa3c4c3950f124c1e34d87e2a60b16741ca878b0fc54c0e36785eb0e561c52980c2b3095a03cc0924d1186660c8468852ff8bea07e297ec07325f7210c408c92710214be6075807ca5ef060c28c878f0b191dbe3c087e28ed71dbc3e4876aa5eb201c44152f3807603ac05952f1815e06340c981c6a5df221c47fc91711fd4bb63c986fc9017202c48986fca5d71ce40a5830a913b22744928882a5d3066409752e78bfa00dc25683b6a5cb126407a8124a5c71ce40a584d2a5c307440d485a9106a24cc46e52df908a20964808824a5bb058496dc753124320c44738920826f1dfc29e4131826e004c0984087812602ba042c087001e021296cc59b0b754b5e1d4865b013e10aa965c78906b5001e003800525954b56049825f04914b4e096802125a203b405752d181fe03f40e352c590b6249448852c38c224b1431c884ba586212a967c6ab08c11ece12990c28f631ec43e387b2a59b017c01552a783e60b4c95352cb8d960a0a964c5a108c14b1e4998902911f249444e4807900e223a962c0070002184410552c3924a23d2452c90b11494b06129916ea2db190c320916c916f202c45b48f78c1e0f12404c80911ed218640588609123202444852bf83da0b540fe52bd83da07f209ac101026907fe0f681fea577249442552b983da080a95bc0e7256b238c40ec90b10391a260a2814900551a1634485cf0d094ace0a3814300554ac63bf81750a794abe05e80e48e33018410f47138e32174438952ada55a4abc198831916614abe9568d1b062e2d72956c32b06260ca45a052ab89e613c426d8b8e9a7f0dd4954836b1a82151469f52a986d634f2953c1010daa0a626e2cb771b96139c6e252a582e205d421652a3a546465c15691daa5470ae415091b2a543129c24791e0a3330fb41fd83f71ff543468cc82b905420ad4868529f94ee29d62348a74a53b1f3c3e3817306b946668cc82ad0586432a8ccd0df0552466294dc329065625da94cc04102694a5e244849b212d) (ReplayFast.packedGroup 6 0x1fcc9e9936d11be238c42988a311fa095c22086b90d6e08cc300868f03f250e491f543d808a4ae2a1dc63928732024421543790fa50d647285aca86702f43499356a7b34f640715431817a038aa17c5630fd216aaa16c8030b7150ae3288246a8530eb4900489b9136238aa13d3e50d7150962d693cf02c1508e3fe857f27cd50860fc941f90922232a0ec06b09fa039c95ad2b50b59506e992881aa8331de42088524a82f4f840b05415a5660c32a09c0c708a950463c58540a81f1c9c0a084bea81b174414c4837906620daa05c16d0a49502602a931ea80f04f40b054058c0a080aa01c1750a7d50063488452a7ff18741f253fd8ee614929fdc233201d4fe63488cf0a7ef1084967481f83b602fc34886b9121a239440f88ad0b5a039422a84d900ca0ee420246bd82fe1e2c29f46b78d7a1ee435b53f58aee16e29f9c6a10d854fc640f887c99f3156467c53e38b064f8a9f7c03f25714fb647e86baa7d7025405b53e98efe14fa487c87f121d4f9e0f185b8a7cb4f6c2d653e383c216e29f0c83110f94f7e34886baa7bb16ac9edc8e512194f66453881aa7af1a6412e534981ca4d2435d53d5916e22229dfc8e1118212f29d1c1e125b14e6647688dca72f025c04f92c8a56f076c95b85aaa723014402981c6a71b003441d536da56e4f4a9b3c1a911dd4d5e07186b92693208448753418d3e118a99fc03b015e4cc600c807ca64717f49e3531791e2172a989c69f0d854c361e584d4a60f02fc0725301807e4af2438c87111d14bfe08686df05354bc60f7938ca5a7010496952e180824bc296ac59325c14b161fa936ca55f07ac96252ad83a24c8a5a0c3a9267d271e0f793be926f4eac9c84935805e4d02499c7ef269124c61c69312925b16549d1492b80664ab2493c77d260d24969cb89c6923b0e4c9b34917a7322d02489c39f26ad242e1cf93309213165498b48f7874223da480c1e725fd239e3fb930c91b700dc98048d583e24b521cdc38d0735096e1c9825a9103076495745ab8b2616aa1e0c3a107810f1e1d083c685e30e44178420d83d20832104c1e90411082e0f4820a841f07a4107425d872609720fcc1e703f10a160f58284850307ac14043b3873e0eca1d7c39f075d0ede1cf83b688e70e9423943c387420f0a1e2c3a107890f261d083c888df0e942374477874a11da238c3a508e114962ca852488a7166422945218b2a148241ac88110690236440808c90ff220443f4871910221c2436c88110d9208644088208353239c0d448ad91ce22b243ac8e711a9207e473881e9063239c418487390ea21ca424c8751091205e43a881690cb21d4432400d91b6003245cc8db117123f648589089157242c455489b9216226a45dc91d1175230648e88c09133247444c48f3925a24aa468c92d11a1228e49688a290a724b442948ed926623b2406c9331019233e49988ce917b24cc45e48a79266229a433c93310cd23c6480891291b3240446c48cd92022332437c90110dd235e48b88d6913f245c44f48cb924e232a41fc925107d201649288049163249445847c5926e1f12477c9350f8923b649887c48c9323f432445cb91de172a475c8ed0b9520fe47585ca907b23cc2e5483b91e2172a0d4c83d035120e641d81a8906b20fc0d44819907206a2406c8350351023640c808c801b20340064805900a00321a9c38f06a5148e2ca8522897b165c25e44bb8b2e12ea25fc597097d11462cc845088ab166422a441f8746107a20ec3a3083911d61d284748b53164c2d445a58b2616922d3c5930b4d4a5e2519296a78307c49e053b98b3a4ee29d7c1dd275d4e861ca93a0826f167409b45bb8b3616ea9bec1ef26f94dd61ca9374a65b187499641fd83da07f29e9c1db268d4c2e3fb930aa69703549a5532987524ca2214c3a908514cde36f9336a62b0ea498a52e7873e4b9a98ec3a926394b2e1ca92caa56315f495852bf808a4afa134c39904d111962d08464848b07c4122424983e20922123c1f1048d14e62ce8538885f0ea421744278752109a22fc5a108bd11762d0845c88c716842314309872e0c22186c39706190c3e1cb830e88fb0eac23e4361872a0d821adc39506b50d661ca8358843f07bc10f421b83de086a110c1ef0441092e0f8824a852b07cc14a429983e60a62242c3ab090911fe1d5847e843307bc10c43e5874e0f9226bc59f09ad13562cf84d489a7167c2694307872e0c1a185c39706150a760f9829c852f07cc14b429b83e60a6a126c1f104990f9e1d383e687c70e9c1f143df874e0f7a1f0c3a707c110ae1d4842a885b0ea421644838756120a267c59f099d13462cf84d08b6f166c2db45418b3a150229ec59d0a7914ee2ce853a8a7f167429f52a587524a922dac59b0b6916ce2cd85b28b73166c2dc53b7874e4eda9c3c605261d4dee1d5937aa6c707c49b145e98bd24e1a100c60704014b8e2cf92e2a5d70e5c97553d182ba4f3e470882d923a20b210ec61d043920de41b81a8a79b00dc1da53cb824a4f269aa83b490a3247442848c591ce2312434c91d10d14f1e37d93c5876a4f0e4458914a09f03cc6215047a08e413a9e0c261012e0922413c82712294efe02c80d1263d4ef630d8766a77719c433b85eaa77305f409b53b780c218741f353b583e61e043bd829c81a30354068802a876b0e7c1da53b3802e)) (q (ReplayFast.packedGroup 6 0x9fc358d4c71c2509fe0f59511072a0e5c1cc86b10466086410d8e6d1ce23a4c02380190bae1764305839f00660fec1268e630c8609f473b842b089a23dc4038891110623ac48586cd28d63a0213ec643073e07ac1ca8397086a022c1d98883107e201413f827d1a191ac635895111e611ac63588e7aa8d70e5c1cc84391d16149c04a8483085a006c9ecc5d704411ac678c8f6b07ea1ac44854f6b8062183c1fa804d073222344428817101201cca3586368d6300c47b584352a36183c1fa804d1082211c4218807102a202447b807500e618dc0e980bf0d624f62a8dc2a9120154661ca83990cb6027c12654978b9a086aa1ac031056224026e2d4390c6d370e6e28dc3292e2dba6e2c4b31b8a13942768b72995750d443549359956209c49a4cab8be20acc65555178bea50ec48041a98b32031c0d44cab8d9632aaa8ac8b9108d544e366883eaa230e5c1cc950f8c3a018411054e5806a0aec0a994e4aa1b193c98a550b803202c2a84c60f0781541e2939314aa0b1304a81c05707c935561b3837f1aa932ae3a184a50df52c661cb839919560c9458c5501872a0e5ca7fc10d0dbe0a72a7ecd87064a3462a7dc60703fd53e61ca839929cd53de3e787dd0ecd53d69c386c2a9e70e541cc942aa9e31b5414b54ef872e1d841a254d5a9aa07e2a76c199253153ae3d38712a9d31d0c12154e781260912a72c12325be2402a71c3f50c1e01341e354e187da183c91f54df89824ddaa6ec6cd01f611caa6dc03d29b3040c09954d7872e32ee65d8b23063a332aa6ac6fb11e22112a69c01325710d0ea668342a8d70374a3553bf8952125c9df93aea9a3534418d83211641534657f831d1845533e1cb8340a99b1f3c1cb87dd06821d9aa65c03f2993181c95c54c7872e0e6402a8218a95b1a4c35c543f89da52b21c7c38f0eea23b21b6c36d19960da4661436d86da0de469b46dd8dba50faa62d06323b60b1c86a54c390064f9aa60c1e30b75510e0639442a97f01d497d81f8a97b012c0198075266a0ec2966c1c702164b32a5dc17f0f1614f2064c0c9019600aa9f8d3f1073552e63f485490b5552de2a38411249552d60f085b6a967078c96c546d83b651b2a58c1db0b5952be393814105e152b609e8721097952ae2b18c8ea95318041da54a7a56600ac144830aa613024c0f89308a0d33f940aa9068a94b155c2a88df2a9170c94a4554a3864a04ec39182f0a6bf13b427c8de0a6bb4d749af8dfea92352445c384ef16d152863158ca6a93f18b49ef549d8296135aa12c1d72849526e0eb8160a9331c843a7548b8276522aa4bc4ff1b89042e0858107038d525631783fe973719ac5cd549389fa13cc6ce549189f613c45b1548f8abe15842ac8c14a91b18b4943548b8fde075c27f9424a9130e540b981c6a893035c34f9448a90f05cc1af548580d6517240fc2490d46207aa41c6ab01b2118a37ad3c30de95206167943ca8ff024ca05c65104911de63bc940aa8fb05cc9ba54778daa1c52a33c8770735517e3f981db28cd20e641c80e2a88300ec057541d8c061c42a0bc04b04194fe60358160a79f00f403f4d0b82860c1a683c14b09a934161d583a90a75340e0b9819a884b10940be853e99ff10843e387cb0a7e06dc9644cf9905a2062678c041015d33a631c8cdd90122212669c1e12859331ea0b839a98634b440994bbf872a5102597c03d272200aa56ad39100f927c6063823b10a527be41688790735207e32d92c8897707442798119279e4e6a233c67b0d85090e1218bbf19a602ac0758ce91a164f8c6828c3103fa119c67c87f7201651cc49844679862334c5df8d0b27c634143fb854328be24c2139c03d0265096e2e785df0e29095e303820284872efc669824302e60d94663424384b609cc1cc8cd304862efc68589f113de095c68387fb0d420d94663878106be0d743d787ad01261b5405993bb0026010414c819b0e6e06cc3f1425784b633a41398bbf1a164f8c6828cd30fee090c56a81db0cd64fe41b28cc70f020d7c11d809304c602cc0168041033606cc597941d19ba095c40f854719e2340c23192b107720f2c2338cff09ce04f42d684bb2897230447053d9a7b2114a139cbbf1a16334c121944b04e551261e784629953430c12a91828487090c669425b84ee2efc6698d0b0ff6512433d947684872efc68593e31a0a1fdc56a81db0a8616142be85ab06ca238c663881d04b605cc3c0835f01c632a41218241017e10b49678cf09a17342c1be8cd2a8f740347d782271f7951e6282847ca8ef1f4c3614bbf977e0dec66954758232062aa39c22f21f551c646888dea8df07842c0942ca8db02fc071546b8d5e09d2a34d41f0769519e34880bf26ad50ce3339432a7c71ff49f15465917a23742d65463814e4c9aa30c16f02e200aaa2fc333165d517609d8160a8b7148c2458798a8b31b4c9bb5457838e0bfc1344839903a20e2a2ac8d111514d26317806d2691096e0ed80bd01c6206c40e932511c616ac3dc87e904b6342c11d823d198e514e0b99364a79f4f3c0b15451817a513e471881d01c551363e487d10f5d4fe605d80d927f24d5aa25c7fb06ca331c0b9878126ca1ebc0498671049151263fd94490cf61ebaa24c58506fa342aa23c7310fc5511620894438d32114aa20c78506ba50fe36c87e290a71a6412d42578cd6) (ReplayFast.packedGroup 6 0x248458f923f0c6e1cfc3a086e7107e1a3407b804d196e0f141e38073082602fca1f84531156230a07bc3111d4a54441c58e0f29e6393c75f82cb0c8a3b543e2834f10da0a1414080f705e12c7e1cb83990c16086a490c6e32a2224843078f372a020b7a490c3fb247e1d1477c471383860a8404688eb298e1b8ca8883971c4e33641a4871291d70e5c1cc82330432086ca6380190bae0e541cc824d049e386213ecea511d63a9413e885503f109f642188091d4a5444789860f124209f431c4921872e1d141a48eee848f5444789860f124219fc42186af101218d211fcea52a22091c11f48eb846623aa58ccea52a223c4c30789211086202431b8b178d5e1a12490c397073207e40188e230d0e01549ec423f9d4a02340e182a1162e08fc47d884903f200e4a798920962f0e5c1188233298e0d2470f423f9d4a544411f8f130c1e18dc752808d03863cac30186af0d061944490c24f1d75240e301870f0bbe19fa42ac03111d508fe752808d0386544411f94f3049e3afa11fcea5011a00e40e182a103f2211c44583b51082201c3078cd90c6e08fc24b84a30fda1abc75281c30cbe0e5c1cc87770442011c1e283c70d221c8435c89071206230499284bd287e06940a0825d162d1dde2e685d70d0508fe75281c30542023466c860f007207e4423888b076a205442088070cbe08fca638e2c8d63040414e423f8fda013465b8073078a0f1c27081d30d2208fc358833716311ac609e94990c9324840ae423fa95a215448e408d83861c4473682a1011a08fa226c64f26390d4630187a70e1d08fe1cb8917069239a2046d5111ce23a3c1cb8399011a531c70982190436197400780190036175c2ec8e65072a0e641268e6303d601341f6860f073e08fc4418807078a0f1c22684b308564dcc73b8e810c8e544a11fc39f125608fc74a82d90ec2391c2518e86847f129c2568e8b25d2391a046c73d2a2239c4747865f0f9e1f7473487670e061ac41f6860f073e00cc0268235258a53840a988f511f2391c403885b102a0b4c1e283c700e6399405f84b303d64ddc74086cd01f620fc14288050d2a08fc20d877706a20234324471183861c441508e6d1c662c7ca888e711d1e0fb471f94c71a1a1d847098e471d0e10240aa8b229c7f070c38882a12a22531c7388e6d1d1e0fb4734840729ad307ea688c1e963f0e5c65f8b1e9c673a3c1cb8e95299a090c3a28b1f868a39a2388c711163d38ae256904e963f0e5c1a08b1e99b300e471981f8996f013403a4b1f8f9e0e5c3ee8767197e3be2389ce450e8a387a388c1c3054254447498b1f006a070c1509511073e390c3888f430e2608cc0fc8847111624aca7984a309523afc79d8f3f1cba32da389d51128d51c4638883ed07de38fa388ce430e221c4c71f471181e601343888cd91e1638ac62184a309523e0c7c48e5d8ec253aa715c39702aa0d143b08f8299b300d40a9822f297d2c7e0e182a12a223adc7218ee700ca38ac1f787111cba3364a778f0b163e53cc7664cd9837e1f7426a84091f06336425a94591ef11c4601c839f0c060e5c119871103f23dac3d3884312562024a70873d068a1c5465f86d31e0e123c77f4e2b80ca390c1509511072a3d0c1fd94f31d7e32dca7784091c5532dea888ef3163f0e541cb834f198232dc18e8b1e9dcf544471f8ee728d538fea638e3e9dcf3adc389ce432a220e541cb839907da1c4c11882190436531c70f80190bae53bc12684091c3238ae1a78cc28e270fb47988039073e180c0f387d703720e5c1cc81f91082211c4218807111620241d994e10e7a1c4c38a87a70bb21b142ef86d3044220fc29e8047003201541e2842d082638aa75bd5111d273c4c79288eb0c1e0e5c119803107ea07e442188090c721cf465f83451ddd1c46307860304660fd40fc8843101218dc31c86af0e7a19fc1a1c5df0e210a8614f827f054239b41548ed085430a7c13f8e931cca0a8473483431d260a7c13f8e65054239a468682ab1c8d343630195111ce2531c709804d00663a3c1f6860f037e1f74a7784d51d0e34343d38e8b09360ed44418807078e12d4a2c8e809d270a7c1548e429a1b0e5c1cc8d0d0e2d390e13f94f3049e3ada1a1c397068538f6a1c86349c67210c40494e091ef51a40fc465d872a0e5c1cc8e330431070e1ca83970732070c32e88f71c67006c14e8d0d8bb2086a47bc3970732086232ec3970732399477382190cba175c1ca8399003209341288eb68cbb0e5c1cc821a84ff0e541cb8399052e0a542ec801b0441091e1238f1304fb0fd44754247aa220fb41fd946a838709fc7928e8f1f1e531c71f95111e860fbc0268039072e0e640e18f5104360e541cc85d70c1609f41238ecc838754443f081c3072e0e6410d85d708c64c7213fc27f1a1a1974475d4c71c45197632e94c71c85197632e8e332a3223ac3218e9291d7197471988eb0d9a23da719d4c71c5523de01c9511072e0e6410c821b298e23dc00c85d71c4e38cc403842d07da220c29383b3087238f2475c65d073e3cc40f588eb112223dea8883970732086410d94c7008e00642eb8e271c5610ac1f6844d11ed1976207865c9e6354441cb83990c16183c11080551c4d19763eb83950fc20e5c1cc8f310bae19741108019048951aea638e269e630e541cc8251048e3a4ea638e189a1b))) (q (q (ReplayFast.packedGroup 6 0x1e543c98f8a9937395402293871ed21f343ed8247257e1d9c64d8f8b1f1a3c243a28d35261e173c46a82531d9534d678481c10fb60c347578d3505d63b9408082cf281a520264dc7cd0fb6011412392bf0ece3da42cd8c9b1ea23bf470295191c1215146fc4e059ed23dc43a284911bf1326e95f8045048e16747028d7f1ea2546464d8f11092237b264dc59d066a326a7a9cf530a363df2a94c04329f5549e02281feaa4b0084008812eaa47155c2b18de8aa43337491f4f0f853e0b5437d87451e1d3ace2cf85a10c22183c759551f853e04caa8ec0fb0509546e01e938102653d161fd890a84171844025822d04153ace7a293b71d6509f61fd827caa333dfc3a28f00aa27194412555118b3616743d38586aa1b01149b7550787f60fb41fb8f351c624bb47af550187d2143a73ac6110c1e39849db8e749ca307743fb839b26224eba725c59f0b4218443078e4b276e3942a77c59b0b3e143a797cf2f0e8a1d0c7824f2f9f0e1d2c7884ea38b3e1684308860f1d464edc79754eb9ea23d62976c59f0b424bb2a6bc0bf03b64ad695a80e4a9a3167c2d086110c1e3a7c9db8f14a99b3d4478f4ead8b3e168475693b71e7932de1198cb6a98f00f4a5fc05501053d1e2cf85a11d6a4edc7a354b582020a6a7a0c59f0b4218443078eaf276e3d02a56c59b0b3a15442ae8dc6a93b19443405497a7b61ae269ec51b1a7951de36a810105a60a6a77bc2a91d463bdc76c82f3254d4d7ea3b859b0b3e4d7c6f254778b36167c20f546b85ae080a61ecc59063a30f29afc4e71be13d0e2cf859d08fe4dec00d85d9268522de3e687db06223d0a45ad39d0ea5107e27f935e800710d432088b5116e227c444841f0006244aa34c5cf0495516602b93429017202c444423f8b9a08faa1ec59b0b3a1e9c2248586a877166c2ce8c151bda152c6f95439803202ba3dcc7b90b55031606180c510094d762cd859d26b94ffe2cf859d1e554fb610087a8a7b304040994827904e1bf29aecb811706152c57b531d8daa1c5a429c0c710a54bb62008f06a09f07447c485aa9bbf167c2ce85490ab6377a6fdc59f0b3a379c2a28dfa9197140c46588849f1f05a49564f839f060e6a7c4d3db0d753e0e9f6887a9ef31cf42cd859f09fe4d727b5c40301053d962768cfc9ea3167c2ce8f3a825b04040964f438ece4dfa79fc6d326f53cee081847e9e6f166c2cf93c71e631cf42884f2b87564cda792c03f26dd3c66302943c9e27193c2134f0780ae0f8277fc7fd0b0652d277cc54918193bce3c5817f06bd001e2fe8911122a216c445800707693bbe03093fe9dcf1ffc3b6476f8ff61dba76dccdd0c6d3b561fb85f31da31d2c11586389d9b20049f34ec7869a092a75fc8b910c53ade3ff87651d4b1f643614e958a1616ea749c77f0a713a2e28d8db89d0f19443434e818ca21a0a73bc5d9043d39c6327842a9ccb2db427f8dba9cc7175c98f4e5d8cb610b2727c58702ea163a723c5870b1e05d42a04e458a2e1cb42874e43856241621e2c60f07ea01341e24e3f85e6087a71cc611282d38ce30783f50c7138b617982989c4f12cc39e85129c471c343d54e1f8e72527270dc3df07ce015c2064e1985a651da709c021016d384614288db06e61bf2707c0ab0d09352640688769a7b03ec3668474835306a44774d0d8c061c5a126c24d1cf52c7e0aa8074849b093c1264b198ec21c5258bc87f124521962229506907b0a14432883c92431fc41cd48eb8082230e081812e9157177c387486d86e634f240cc1531031215695d820a90330fec62147c5802600840594741803202ca39fc013004202c2389d3d508e5197624c86c925d909fe2e885df0d0d0936a7c8ec68387111ca86408d811a09347b281c31d4a08cca63865d1c3502360e18ea5011a00e442a408d9d4a09340e18f650bea02342188edb04fe0a7c48094c7108e3c64716888b07f60eca388c07326d218da126cea5298e1c4478c8ea503863d942fa808d0862544412683b31c5a2234424871103863d94119951a8e233a94a6381c3006238b2091c15702451a363078636838739ec0e18ea48c8b1b4c9b9463583f2507c1d9438b856a07e2150c2bd03f10a0601983b5266a01ca046cea50386023213ec235006622344428817101201d4192923e83870e5c1cc81c2849b0fb41fd8e26848f181c16d92b88387525c0e1423f8bae1a1a0e1c3970732086400781fe811b02340e185f50be639b20e1cf250c023a3a046c08d1ec903de4348818811b3a94046871103860a84a8887cf072e1f741cc80f70e7a08fc3b386030e12093413e8f131632091c1fa85d71c460154110427d849a00e40fc8cd91086202413e83fb162e18f213ed511072e0e647988e270c6a015435782210bae19fa126c2310466531c70f423f9d4a09f439e9511072a0e5c1cc94c70432086c32e80190bae182c1268281047e08cc7228e271c3638643b082d907da38e42048e1109460d3c6a4423f807208fa140c3991d4a0e5c10d85cd298e54447898f2b1c461c2411983f5163109f639e9511072e0e64a63821b0cba182c13e8f131c463b4411983f5287650d213ed511007223ac11fc1f919b2210c713880907f648fa07bcea5011a079c38881c3054208fc13e839f007223ac0fc8841108e210c403885b102a222c404871307f6242c49584ad092a) (ReplayFast.packedGroup 6 0x18a604586b3056a34f2312c08b057a0afc725408b81165342311c21f067e14420a7c23303f1022e30786110c52022c25684970c463d1a045c14f0c1e18440458ead0c4a3d1c3b08e0c9d47006c10f4e0da6fe3ab2312c629006e183c308860b0b3e16843128d3d1c1a0fa41fd83df1c523a8401f94be9c1b18a401b860f0c22022c75685bd0b863cda705c59f0b4238349db8e0a8c4b16f42e186248c53183c308808b1d5a053c2de85c30d66395469e8f511b4e00e42c88f47092a189631293c7076a189ca1046258b7a170c312862929a9392e3598d3c8117392c307861101163d1c3a184d90fb61f343b28151170d392e3ed84d90f9a022c3b2815126bd385e75088f780aa38fa045c60f0c22022c311cf3f0b21022ea6883f702a2053c2de85c30b82166c2ce8e171e82392c3598e55011634f416c8eb3007223dc67b8cf51d4610e431185491d37221c47f866e9c9716f42e1859b01ea00dc62183b526be220c44688b1105211cc23a812509ce33dc38494a49c2f166c2ce8e1701ea00dc62183b526be220c44688b1105211cc09284e7030633dc384858a9c2f3954463c2d91033066409841518c1e18440a88f471e7e385c2c841518c1e184424584a5103216420a7c60f0c22053c75688c70b22054470bc48929a10546308860f1cc205443598d3d0462053c756874b0fb61f343b68c8c9b5306642c448f780720fdc47b48c782a220667a88e548c1b3b5c9db8e9a82a3053c30786111d5a39840ab87db0f9a1db43a5859b172a167c5c784db170d053e308860f1cc216f470b93ff029e38a40a8859129a203d424b88188b23167c2d08eab276e3ce20a8cda91ca9053e70b93ff0c22183c73085bd0b861f342cd859f0fb64bb479c8da91c963b0c767814f1e8e1d9c3a2851507d24f1ca68414f9c2e4ffc30792ed1e7236a47258ecf1d86184473085bd0b36167ca68814f108e222ca8083b4829f4ffc30792ed1e723b3c76180f51c1a136430685bd0b8617142e3859129de0fa41da8c43110622340a8814f116220a423a8473024a12fc0b488c7106a031476c82d11a7a08c40fc4ed98b4233b2767c49729a13b0e01b94d09c2f18443078e611b52392c70b860f1e69385e30885bd0c16167c2ce85a1276e0f7c9a192ed1d36385c1f4801b01e6054ca688c43092e11fc7554e298b3e168471493b71c2d36a6308860f1cc204441238d3d0462166c2cf8e9d0a1e0fa46d48eb31d8600e4a684ec387d216f40fc884711165344751c5bd0b3a16841d98431086a10a47514e9d8f9a166c2cf87db1d331d9c2884e618b3e168477a93b71d39022e730820f1caa1acc7b4859d0c16171c2e286110c1e34f47a381c31d463b0c7508e9b2686011c00c80571cea385c018943510823b3c74c808b100a03ec7a88eaa9d9f1f540dd865106ba092a761cf690b3e16849db8e050c1e093c7614ec585964f62746d2bb101d39d611382331c2d398672a82cb0202382602081329b4300e447b4d3d8b3e168473a420f9caa1acc7b4859d1ea2368474281c3287a39e47378e8d0be610cc24783af11064aec4588d3d1cce51dc9538e0905e63984308820f0faa06eca3f835e9d5f024c124420fa54e0bcc73082e903e609649b0820f1c2a011c07593851e21382672a92a728ee1f540e081bb0fb60c341af8e058ca223526d0ce551ed236a46d0943d1c0a0ad47844e05a87a3c8c01c8f511eee17d46d38f8109120ed444192bb287a3d043ea81bb05523b94a3b92a706be0ba41798651012609247948eae9b4336a47b485f51caa16740e18e051b423a8c78b8039091e0ed444192bb056a3bdc11382a91db2093c9538ec505d219440498ecf049138162ce81c30a863da42fa8f511e3e382401c83b311064aec7028f691ea21f540dd82a91dc251dc953835f05d20bcc32880931d5609243088f29844e3b3e12c82089c0b0ad47804da78ec24dfa6d0c51b1ed239542cd859f0b3a16847678e051e52369c6d08f65276e3d347af84e71e3a3aa47188433044e52f27b2cf5f096a3cd27a6c59f0b423c1a794c0410806103402b92f89e2301043ea81bb020251dc015809306bd38162478e049d9f36a472a8041053e4dfc3b0813302020ad41548ece9e1f205c44b4da99b523c72702c4871e4136a6702873d1caa3da42ce81c31e1e089c1198da91d513a2e24784331d153c3e01c85f503f2211c421888b10120ecc31c84311d4654442198f409d973b2c7b28b2a9d97139427f8b289c0b3c747028f690bea39547a8859d007207e40e1884711160ecc1da84312a223824247848926fe3e02704cf7708663d32702ce551ed208c411382331b52385c74e80eb05b2546a6d4ce3119df03ac9ca441580aa00ec97c44138b3a168420a841319dd2fce2ce85a1012a10ba359ce55048f091c2cd859d03321acc22485888d67091c0cc859b0b3a16247b48e051ea2010c2188f1d2a0e08043598f7d1f26125436483af111223c478792bc8d673da412392bf1e3a541c3ef87cd0d8606643ed876726fe1f343ed8767048e010c2a18f690b3e168479786b308064ea470d46b38b3616746d88bf31b5a36a43598f8e9c0b17bc2f98f2897e3166c2cf859d1b4a2fc46d08da30fde3e3a69ac3f107da3c8264dc1db26d9091e3ea87cd270e39549f68e55270e326c02282471a6a3e4c3cb8f8c9a6b)) (q (ReplayFast.packedGroup 6 0x52b271cc22d1c713c7e0f093f49e2f0744a17492b873e24aa123c111048d3c4606793409e1716749584f0980720eca77bc015002e4e7a77ac5f31e893bb6293842c9dcb015c20092c69a0f1ce46834ee38daa0b3438a4ed98e460bba76bc57719a53b4e0f085b49d9f01bc190949a9d8f1f643e986e1273d3b0e02f83e09d7b15ec2414eb58c2a0f8a759c7e10fb2167c0a484d51d5b016c0e34daf9d5636bc6f984f7172d3aae7558d9f09e62daa755c4ef09fa2e22754c1df0196071a74fc4a7095a429274ecea91d3a3a7c1fa920e9d3b3a747f54ea99d523a747f34ea99d3e47d2750c33f0435390e72182af058e46ca721ce4321253a7e1fd83ef24713a7680683ed1ff139de046822704463c2a730c6dd0535392e2d080cf038d38a60ea815c9c3b07bc1d3861d264125be2a585a892db25b44b785ea8e2713943894dffa5562e5495584e11bfd1a8e35185ea99ff15cc2108cff0b7206ac0d7853f0fa64b2270bc0bd289e4f4a498c7f71261383633487e70d7134f636a870e8a5f0274297842c996f024c1254bf38ff21d925f8c48d094a128c69e8f2c96330c7c18e8b948e271fbca4c463f8d960a0a313c7ef03ae5194a1f45c7858e0acc733441387da4f32107cf3f1eb1079e2e381510742011c2ce85a11a6a189c2f984130d6639541078f511c1a1c4c7448f851eea3b8c0f380390d9a18fc41f8883076610c421a84291e9d18fe31f864117e63d3a389ce0d082639547a885c702a2189c1dc84030d66395458c81511a6a3aa41d094c717e2399c7428e4b096a1b3407d84890e252fc672a86b30be600e47308883111a22144588817101238a45f88cb71c6e387425a94dc97e31cf472a849b1c2e137c0cc8bf09cc3166c2ce83b3076a10c46d48e16963317cc0a88d351d520e842cd859f16323de4a638e2911f2222c7258039076a13cc2708da29c9738547428489125538a6a708e31046639fa70bc48909363dda706c1510772171c2098e551d524a9c1798f5108061f6c3e6876d1a6a3d7c2cf8efd0e96369425a8f589c1703d40798ee08827104c20a8ea88827104c2e381511a6a0ee42cd859f0812382c7068d9509ce3662706c5c71ebd382e2e38151077210242098d3516c5189e3138d3d9e7e3c7a313c62702a2171c79084b5082634d42cf8d95163305441dc84028c4f171c79081510d6639547378f511e3e12d42fa8f2102a234d475483b90b36167c20a8e25081208cc0188da31b2a13cc27892c48c4b22f448c4623857607e22e3c1511d520ee4a778415080d10be30385c6883700041da44138c460b042098f3f0c4617d40a8859b0b3e3c7425184971eea369c78082311e623362209c623006a17d40f381510742011c2cf859d0b42104c74f8f2d058e126478f83ab266e11fc9bd8ed301de008400d85d90d8a177c2178f17083638949be82e9263e0a0c43085cb04be191c75e44138c4600d42fa81f503ce04440a883a1008e167c2ce85a1095a0fb49c78eb507564cdc23f937b1dda03bc010801b0bb21b142ef82af085e3d54209828305d2087a20dc5f503ce0e84026814f1082201c402883f08360f12209c86310c2222c2e583b305ca104a311c6250c4e188c73784ad1d2d188e088859b0b3e167458c8d3d095a128c9c78eb51f0e11fc311937a9a7b166c2cf859d1d3e3cb478f84a508fe4dec79086238026006c2ec85d10c464ae258cc1c10b3e1f6c2ce8b191d3e3c7c1d5933708fe4dec185801b1ced2c6625684a31d3a3e1a313c62502a23cfc78f8e850be600dc25186071eea2b8c08f8f010c4e38da571c60728d518960a88497093212347378f2d1e4218941dc859b0b3e23de203850e8c53181c16b8b188c4f4dfc11a81530e7a4b12312c607023d18369b786c28b8f0b5c95c45918b36167ca8041518b42167c75493b71e69048e5878b0d09b62c2a08fc03f03fd031607a848d0245022e42d81eb107e0a1431f8ec680e30b5ca654049807603ac04040478c161844307808b008e38a4a2c80490d6634f403882a9023d01c630586110c1e011c7149459009201c43148e6080e3516470b40498c22183c0238e2901160a7c3058ea1009234f49f794cb0ba23d1c15f82b31cc2164408f4049855e0aec08f88f71cc1011e045829f0b7a182c032804909b205441fe80c50466189c69e86b3005e0554a6883b5111a205c023934308122d8a023c6b3005e1f343ed800f008e4ae4038860701ba1d9457140c581160a7c30786110c16031408f85c71d424d0c007860d05660abc7a394c91a791836308860f018a047c04586b30c19171e308860f018a047c02483fd0116171c306c2a91a79171e2d0859f276e136403286b302aa102458240c58092136430786110f9a1f6c06281550b8e3d1c3b287431625171e062808b053e0b0412b8d3c8b233a841798299003638fa062ce5502020104a8f808a8093022c3078611018a3d1c02486b3058634f2024c60f0c2203147a3804901160a7c30582c7056634f408f8591001e4af22c8d3431c7e3a8208fc59f0b421832062c60f0c223ab46d380498c1e184473086290c1e184473081530c1e18443128f47046a3ab4a6883fb0066382c2de85c50b8e166c2ce85a11e7e4dfc2c8873d092e03d41da8b8316f62e04441888d110a031441488171012047c03a863d02d2152c02487f325a9) (q (ReplayFast.packedGroup 6 0x7742d655d391e61e62ae8c10d0905567e143959f06b95296a5292d88793013c1e4550ba33228d26d6d40d1b5a140427c8d98978f003ca854bb7978e2edaae7c28b0dc15476365951cab9b0fb43464aed95e20c7c57655cb90d60c7c4ae4a0994a20c7450455c98a2e475244dc89b07fd571e8d982a9220157162608406ab8718541f34d81819e117a065c7ef0fe23602031c0cb00c553f659f831f16b534ce69994fc90e307740e881d715e10d4e4388352ab8313e42768d94a90b2d8c5b284df16d12e3e5c784eb0a0213dc6f24b8fa90a2e1c26e8b8eab7f402490583fb24d156f6010829aab7718541ef55b983c616daadbc0cb028e018a690c13d02763482adac43525614a6eada929b04860cdc4ad55b593c62944198896089cb2d640e58be489c7138cada95b709ca297a271c4e3155d56de27d95b4a4934924905925d1d16499a271caa109c629b2adaca9d09d22992ad9c65308554906315902124820fbc91355b1946a26241bb89e4ab5f024404781c6ab5b016c1f155ab8caa0922ad4c56118e9569e04d81c6ab4b125c49555a3831a02da5bfc4e516fd568614393752b3f06d41854f37801e006405b4dad9e6e37c427b8dacab3b010405b8021025d566e27f84f91ae519261928648ab13562441555998a9605a496a48c5918a21f2acbc411249d19263f28648978f045c08d8bc6aad313e4ab44ceb8cd219ac6754649839613e408c86eb0c91565608c8c2aab27010c04352af8e0a24663e987cb0f5611243d6428f851e4aba435c961064a27da418ced910d6219c4728831123224cc0ae84ab0e9d386e70d8402ab23081ca57558f803a0f8aac6c10129d9562e7798588ab1305a440655878b061eba324c13b0e461922ac2c3290485560e1858309028e4c7a0bdc17b049156061d6906eaaff142ca59557d8c961a02abdc173050e0d72abcc1ef03e60c22abbc6551d5d55d63e987cb0f5555ce32586828d471a9c35155718fca1bac3a7556f802e009405b556d8b024f9aab5c7e10fbe4b44097556982361bc432452bd8c564af2ab3c041025d559626984cf02920f8aab1c3ab074e133aab0c1f307561b7c2f5555f801e0064a4cc191016d4d86145830aa57b0c7c95e475589e6075c08c93d12735189e279813d0c4e526424c93608ea31d543db8750aabb1fa42af85a4aa771354a9d84ceaab7025c1245559a6e61502aa5c1d70ab212b4aa55235a4d2482c1f69234a8ab3ca4a2a8f30aaaf046c5d34ecf82763b3aaaac1d70276552aaa9c6f3048547368eb91cd07da46fa220c3ad088155462349264aa9f15f4a0146498c921d3a06dc0210036036aaa6c5050b75552e9e885a6aa930a1c9755547a3020fec8b7554582960c3aa04d4092872101a65ec14109792ede5db81191979390e721910120660acc8675543809a538c787cf0f00e555063f4855b0b5136c6aa08db109ee37d2aa0c50109f2366a699c337063a34caa9fc411248d54f62828d06aa770514241542582765092a9cc28726e954de1439375036a0c3aa9ac13b1db154ce29f853902f24dcaa98c721097d32ae0eb8caaaa5f1fcc2d6552d8a9a35f298bc7f30b4947e698b86fc9957528c27f8caaa33347e48cc552b9f5e43841fd90fcaa3f139c6f1551b80720edaa8cc04d266e1a32a88d2d1029954061aa81c6a9cb1c8c1928752a9bb0f2c3564cf999f205729d4c7f72751392e0678e4aa5bb1c8c09d92dc9c97024404a8e4b2832117aa6ac7970f2647aa1e4c6130791534621a8912a99705fc0bb8482a993052c18654c78a0e1db2a5fc03903f152b6807927507ea48ea8bfc49522fd52960d684d49c4706b496c419f8216120a0b1c7d30f96388a0afc163033e057a66ed23f19ba0ebaa49c33916b5524602e821e98832c44630831d1881521627484f516fd520697f830ea8d736f43348dc0916b1fbc45a54658cd235a26c8c6690cd63642a27c4690c4d51162bc87a8a84350845cc8df509e6381aa1ecb5d1b0613cc6bb543980c24c7a99ad33500f14df602e937ca5b719a43358c7e9e8b1c8c96d8f44a86b012c958542f8c22082c425c84b0c6d5086a108b9309e22e12a10c4ff09f237ba8ccd01d23323fba800d00120520fb47fb541980be13241f2540d9e6e52429fac1d709fe1c8c09d87ef0b5a2384416886912363b640ae82b30e9d3a7e83b8e9f21554fbe02a8053061d4fb63f781d709fe16b29e3c00f28714efe21a890aa75313f4a12537d85f2087a9b6c869295d226e44d85aca6c34f442d6535f8e4e4d0e1dd84bea66f4da403952c7804202ba45ac4fb116a16b295ec7230ea54ac60198073266a242a957c17306b94aae04980b29ecb1c8c4338f649ff3041414c4f9380660fec025820b1d1b3a340394f8f807602ca7c6cc7b0cda32927c5cc6506e2311a7c2c25904153e0602b83e29efb1b2c07982849db73b6c1d94f7998ca0e1c5d04f7785920d727b2c9190e9d3d5600c82489e9b136c9df4ecf89fa3b3a32ec2c50cb93d1e11a94e499b317cc66c4f4583a652127a0c2b3255d2d061cc8b4092df07444b74dff971637fa70bc1db1c2d053e2fa814e9dab03aca20462789ca189a311c0350c45104e2f984128edf0e543b74dfb8c223b526efcddf1bf53ce62a594a49e6f13fca494f31818e5112794c16d283124ce2c989329e1318047844f238ace) (ReplayFast.packedGroup 6 0x431c85b90ff21e6012cada5149a29258762fa85fb0c0248b28a4d149049e42ba8a4d12503f2211c4459137076a411424b9148ac3728cca1e56198c2e4c7ab0ad0ff086a43cab09d5751467067c206816301da55cc9878a33033e101c30a83a701d202a4055864b12321c1438485eb003a07ccae1956b0982581ea4682dcabfb18444c3c2272a2d058e4c381629f2708b47c951e1abfa12b424b91e0abfb472c24c91c0abcf44cc128911a9f53579c7cd8f9f092a3ea2af3d5e7095a125c80c55e79fee12647f65565892e441a892c2252c0d384e26b851094b7004c709498781da583c0749387033e03748928263130e4e1c1f490c7270e19f4ace870d0bda0a7c52d5419a7c6141479b95c2a24b067c076960f01d24e1c1f480dd28fe261c89252af849e3f467e882271f71499e36486fca24b1c34a3f867d270e17b414f959d224940ee823822d222e4e9481d5125a18e296a6d1c4690232422a52dca5b162f3ebc1278fcc94b7296c87090b7220240cc02595fc94b74bf4127804b224126ce3168b16930f1f4c3e5870d0f5a17542e985d10fc21f7ca2980a7014206640c882e5038e0414959829c833f296c4d994230156261c0cf4d3189ea47524c3c7d30f961eac3848d311d3a145c69887d30f961eac38484f5130e499c8924d318d3e0e9c75a801d2249138e6d184e116cd067e6988a33136602ac52d942301da03a43e987cb0fb21eac3d78163255e1c242bc819f04de1aa428b96152aca138a698ca3314b634c2978c7090a2d34c674e83a71d6a00746d2826e94671aac13749b3946609ac52d8d3113654026386900893671f4c3e587ab02c61c1498789b3218e1f843e987df0fb24ec497849b3936626d4892c7d30f961eac0b190098e0a4e7a698ca3320121a7c34e87d314b603b43e587ab0f5e1c14b0c8d311d39402634f869d01da03a4a6094c3224a3a726abd009046643e2519c7d92c3628cc6ab514ba01243e4112914a9aaf09bc13386ab2c36584c52d87d30f961a2c27a8d572aea4c6405387af02c61c14af381ff0a8646648639418ac37584cb0c560ba8f6582ab0cca5b0a2e1c24aba561394b6584c1375617ac2e08d4114914eac2f475c116912eac2750346abd56f2b0e36925b0cd5706662d82a3dd61328f63ebab09c229045e42dab05d12f21aa08947ee541998ce31bc3359418aa17475c897822d1fb952363ec8ee30692387c0a5821d061d51ee1118fbc94d746fc7ee83fb23ad299e89891e3045a3f7a531ca6309f613f45894a63961e140464f4a5b8fb2584c5338a338e122fca271ca3309c61a945358a6309e2296a519ca3324cf542c1bd898894cf1afca3d867d2c1603b405596132c2a3a7413384490152508c9c380e92ad613d453392af24ce1a941d5948d14b9585635583a71d6a007495786a4a91b4a1c81c8233044e3efa933d26718d631b42ae8ba294cf26cc5358a67291a296ab09d47b2c261c2448c4a338d4a261e519837b130d584ea3d9611a846145aa3dd47b0d7e583caafd387218d51ee35f864b0d061c343e587d30f5a1f6435f864b0d061c3407685cd2c1e557c5f987cb2966174432f868b2c161aac6988e9d28f63ace6388c6b09e231b2698c3df1d6a34c4af3852b1d65583e133826eaabf1afc32586830e1a17349c3865f01da03a413786ab218e1f4c3e587ad09b21a2c2a191251d3a5062a3dd41918ce31ac2ac8c6ca833314c63795eb121a23949d7837b18da4f8c5d151258fc21f7ca0c8eb52abe071a863d60d28f542be863822d046642ba863d0c7044a4492b06d60d045a08cc85b560da1fa08948a7560b8d7e09bab04d6092a8f551c7e65609849e54aa59bc31f166d581e02592fcac0b17d497e5335a06e054c86b52fd80624bf40fc445788ae02e2485c90b00664cd28c6c24f2319579e75a8d310036120aae8c037095a4c8aa13c6df2ba12f96a138be4abc73f141288facab37013402591429b4b1f4c3e587ab02c6578a5e6cbcd17ba0dbc69b4b8f971e3692272d5e709c950f63e987cb0f5d3e263f98f88a84f0dbc6a04d138a9636e25e6c37b06ca2f325e4c3251a252bb65768bc89b9758146e54d438fe6509a438d43d2b36350a272c87109c958165b984f91b75580e5fc84f315e92c5e3f88b17073558061b78d38abff11a493155c1821611fa5ebc37b06ca2f5a576c33715d9561e00a8023016d509e3359426a90b54bc3158f889b4b5214ae08d9d09c23692a06c7d30f96561a698c7d90c2a5594add4b19963234c419b8b3c833f1f843ef819e941321ac5045097a12e125483a44f5a81a36b45b38b8309ea2e52ae5c7f50735350e6a18b5890d7572c19b886aabfb12b414055fb914624129edd31727b61ada0adc1d502b550dea1b930aabf304040974d4389e22d4a5f3cbe706de350aafbc7f3284d57d69ed952e97ab0dec1b28bd4abe71fd435a55f18e121d9a6f2cde509ce2e1aaf7c7090ed15376203840d29ba14425c5c41f17162dfe5bf8b82abdb028c05492b282f74e840bd9374abd71fd435c55e9874e1012af3c87103aa073c57c4bc997920c7457d55e59146237aaf1c7050d4934c658c8d30941328244bb54dd8c2a537258bcb170ea1352609d8d48abc34bfc70f55df809e0832a01c5772805577641488faabb70b0484955d9a3ae1d0c8ed55d7a3aa49b43a29268abab))))) (q (q (q (ReplayFast.packedGroup 6 0x40c681882b3219927ce36e82968ddb1bb454c8ab70de227ca376d553152e1bb44f35089a14e41e42199088aaa71bacaa946d78db61b5c3f147318e621f8c36d84d6a1c712448715651892a441275fc6d10d9e1f8a31fc6cb01f618fc75f8472ac9f1dcc2a78798ac9b04a409580d0a7af0d74087878b0f0a11f2782c0c727ad3c0e7828f03038d247634c8207123950de3fb81dd286d592e39587290bd559261cd81a510f220b49fc53e186664f82b23c651196d59163ff93bb0e521c043b353f183b24fc2b21c72109da1d4a986c3cb261a06f423153f1a7e203929f0c06929364f849855641827a1c843f8839b10f220b4460891b1c5250fc24c874eaa6304f42769530a7f3074c9fc563fa7c2572aa58c7b707354c563bf877b0fa214245f987072a760f4499052a58fe652c235dc3cb290518363e086ba8bcf0cdc985447b804610b203cc47b019e1a7c9648f110b421fec0ef80ab014e01e430685a10d3e09342f340798fba1864b1f92a5262a071c03c8f0aac7f1fec32786c288f71a7c3fd847b0d85179e3fd89270fc61dfc98a447b8d3e19dc3388f11079a51241d380cf2592179c2f580a1014e070c015847b1e1558f6010842c8bcf1a7c788867b019e4b2433883cb004610b478585e7004e4dca46bc7fb0d8501e6265805f07c901de39684d4800301e400080768adf12ac97388d70add58ee2fe88db0d96209ab1cc8010a1616cab10d62118d558de1ef95bb2c6b18643f1562d86da58b2b19c48f094e4a1274fd03d274a3a7ab18c1ef04d158be02d83e0ac5b35741b18d4cac5751bc1385629a7e2038a96fc03503f24b7c08e48ab8c0622ac3405627875217842e9868108954aa6369847c998b4aa41ba836519894aa69548ccea07b40f4917558f8bba563ab12d62519960df466f562586ea0e0c6ae44e98e4213a49a156238b9a175c3405621991a18ac64549b3866a26cab0fc64d0d01586e3e987c70d8552163f69484a903052c68392e328725202456c34b25d521664299443115a2162b09c1e71ed1049e40092d88243049c0028120a09f1fcc8274b9f86d22e7a5bfc3a716fd2cf6199831b1679583e5d08c6506e6311ab03c62f0d6d57ae8df83f723ad19762fb865caaff1804b0f48eb833223aa065c7ed019504b6167812ca6c31ccc9b05535864a54d2a09c6992825053e018814eaa9f2004abf428f8f0a0a3aa64c77f2a9d515e39c94c8a8731874a1c52cd874e4b3241ec1eb10794ee61cc94569f131aac34f826e9a473e24a974d0fa772348c19183351a1d56d68f190d7044e44c2691cd230636356aac3c7a705cd55aeab58231045642eaab5d10b0446455a6ffc333066a2e1a5bfc6150bd526864d08dff16fe359a6ffc33506722d3a6f2d1d7225e089c86a4b7f86662dda20fcdff083e37946f8441f883e2dfa9f5c44527d5559611b885110f1312e5d28c4b06ce3152a8fca9f154e11a454a5239a47247d41f8920ea4730fdc1f59238a9bb075448754978796341aa46c9372756128c244909a9a3334646f753c59ae62f8c2a58d7082b7572c9f0815a97cf00f4ab548d791ae221a2aac5550ac237a231ac601007218d25ebcbd717cd40f69428497215540d681a9565207940d624a84ad20693ace2fe8037095a4f1437f40b981d602e2531ca631d652e5619a8b94a833073c804540d85920c3aa04c11922b71044840c469210135263f99497262d26de6a489b7046608948ad46178c2e086a487c90f2b95346668c8b85171b136c5c64d1989e6547a5adcd1906422d6a9eec7f327ba1ae29dccc5318e20c7c61b538d98a631c419b8b04a0134024ae55327850e4e8298dc4e119214abe6ff8b0b191a13fc64452459c3e14428aecc53126231b28a4c5f507ea013497e4c39960e315418e8c3897cb2f94813822b1f852f9611a822922b925564aa915d222a0894813495592aa3ed41138fc292ab08cc4aa4bd597aa2f92487c90f2be5444662f837b175942fe629837b174542f66518c61066e2c42835c06f02c140ee1fd83ef24894066318862f1be9402648795ea9f834ee47384e8d894e123c80c4d499f823ecc11390209467012c74649c18fa61f2c3d6404f809e4e324dbd111045a42f24d3d047044a40ea3efc3a7080d058e0b18348833f17f488b40b9833e02e451980e901da1f7a4d0cb0718fa0cdc62a4955a17e08b488a47df8fb21f843ef86a10d3e1a742069409080e0e9caba870d0e124024987801d03e6570caa684c1099252340e3830f2c16059448b8955135e26dc4d089a7138207541c6930b0b32031c6a450618096411a6d2d06120d612548324a338d7e02e248cc2e72bf20b7a424c2e702c70bcc17240b9817210340cf40b9833e02e405480ab1466058c987961b0af221241378407074e1c2438286ab1b4a007401381f32b8604bc24196069093246405cd6132c3602e40c88a33281a077c0b187090e0a067c3f08407109245242f194dca29314441d380a1014e077c1e980e9264d21261d387e10fbe1aac06686a5038e007426495c28173058c519961b2c26561cab78da52aee1c143518f37261e583c0cf83e9053e03743e984070c2a570ca0c80b909821624ace8541012202dc016914910923ed41298faa909356d4300931b1e12223442492af03f156d61278fc6a293452487095b52c3f17e42f99114ab6b) (ReplayFast.packedGroup 6 0x5d468257238aca1534555572193225c764f381732e3a2872b8cc69f08b9506ea36941b10a5279e52189e72e454c46a37962693cf279c9f18a929ecb4dd43c082d30f59279eb8c89e712d6075cb9397292e3a2874a9c937513fe290cb9093110fee3d92988c7810ba617843d887ad0ff62a543419311015625227b2c6e30e122a5c7b29724ae5313fc2739729152e1cb4547572b874e0eac09d813d2e355ca626c84e72ac62a3ab93d72314855c9613c82872a6a27fab91c37d15315c8619989baae3f0a1c185571d86ca290ab8dc9ff1c3e2a3ab8cd71907062a62b8cc29f0bca00a4b8c829928fa28741b18a42ae330a7c52183a70756387c5478029002e25ac099819b137604f40ef81e112922a4c27393e0a77b1cbc18493bd2b0505be0b7812903355c5e36d847cae2b1424b3e57138cce4f72b88c339066a2d7ab87d1db056a4402b86c7e30a66417ab85c7a50f3e1f8ab84c70b0ed55c1e143834aae0b484cb81d0932e03125c932489b89f618c444d56ff8a8e15842ac8c0cadfb1fe4287876cadf718643969502a347157c2ac8c8ea06340c48d1412783c6049ab7cc329062e30d2b7bc64b0c9a1f8ab7ac4ff02760c94a4d56f38ab631fab78c33118455bbe6438c8118ea52dc644550185fe5402b74c4f12dd15bb616c834aadd71fe43b656e9961613fc64656e783323b4a1a1c5cf0685134e0a2859f0216134c96c51d1886a4742b72c801274537f62798dfcadc70514855561d8fb21f2c3b6557fac3a55fc87585ef21d15b8638087070bd55b7e8858745221d134e3e484d2adbb1cb439c8346a15b5b7485084a121595b7625184ad251d47be30c872d07cd42ae39684d2a13f47bc84f90ab05ae478c2519066a13f1284256909ea15742ac251928ca3df0b5416d91ee889b111c2264d3d9a7a0b72b6dc037076547be8f184a123dd5b663658284a1b717cc3088eda8e87436c3a190de830b061407881249b4318046d056d78d3e570ab6ac0cf2d295b4e27385acada307442a585aaa92b54bc470889929294f2640085072965083636582a7041904869e48120aa8b1ce4aa2552187f6548477a51a3a34643b2b67c527284d5b361e59690ad970b5c16892ea9da3184476856c9a6d218e2b63c6570a5a10b2b30c09f0cb6092282fc6d709052256b30889485530b04154905e81ef04ec07b9534abc3578497547178b9e177c38b4cc999920d9466a56c581de120aa23c59f288d5b0e36e829cad83099498f44cd899a0f9a725c1e3012a11843e587e10d4e392ca594e6383be066a5cccd331731039e12f8e6311a9038607081a101cd18363f6887910f6246c47e860d0ea55afe0da835ca8e31ccc186830f05160d2a292c5ab28e21492724c229045a1d4a2e3ce490b8e3a5ab5ec5cd0bb21c5a7aac21b0432175c7aa56bb82ea53242be9319033659d62239674ad731b8c3d656b78b0a1ec2ad3c245012e569ab5ac72f0ed95ace27e85aca8a3514495256b18a5211f26d2d1e11b49259e51c8a37005525964b3896500555abeb57958516ed5abe1958337164950fe234943ead5b057c4f7c1d513dd5aae39c8512ad53193c21656a783aa59020adc13b03aa056aa88d511038d58c62f185d50d0d34e66b483711a7135461be83651aa153d6ab184d3038e040c06451a383ea40c48d182af20f54cee2fc933a833f17cc0cf5493866a524a6c3cb990666361a33fc5e10ba619fa793c1f12c613aee1cc88030d421f8a185c72f061539b6a7a8e6d04aa093c79394f31d7553d63f087cf073253d413756778c2218da55ec1d503b22af2141cbf91b82158c6dd420d8c220bac115863911ea4aec42d820d00160a0a027c1e9009d46de00c967688eb1b2423a505ba36e417c24a905aa36f12b424b91b6ab1307842dd5311a54a4c44ae5492d82ea07842bb819a917f153c4964839817a20e23dbc7b70f6a11a425e852311a222fa354d58902b905f61cc86a90fc505e60be8178accf00ecb3343c1900e0f02b52d2eb284e4b8ab51c1e30b69116622e845925915a86301867ead3f05fc3c5835c836306c42dc569d8c061b0ab4dc4070a2d0f5e35383d708c55a261d486032d114c363e587c9261905e60bc802a88b306dc22c85409e8b0c947a2447b88f617aab4cc45d08be1f640de84d6ad2f1dfc2a0541182fe50423c1c7830f0e17aab4ac69f25915a4e3bf87acad23033c231568f87d2145a776c4c10a4e3bb42ef847cad1b097ca1c568b900216cab44c64f0bd55a1e35f87e2aa0b1004a8253d9859e4f62b42c6852d071ff4a5956818d3e59fe3ff86c2acfb1ffcb3dc72d0ec959e600d812e854308c41505677802201f2b3ac095008202cab39c447012a02cab38c5272cdf130423e566d80ae100a2b6c5950b2615b2b35c5950b2e1b24237566980ae0122b33c095005559962ca8597092a1b24b3289128adb1e442b65665a7aa11bab31c08f012a4b2220ec5990b2a190420e55098b32165ca845661919a140ab2fc2310c4559769ea965b8b2a165c07a8470acb3200c2d95657809a0f0ab2ac19927d509f6308804b110609f495d9416a09f1a442ae904ea89754bca2584bea72f1a7c9cb940aaca70e5c39787e29e8b14047a24e5d813e3972853c061214d554e3968766a19b200c34f85b9035e118a818d031058e0ac482b50a78c3a0f8a26ac73509a9)) (q (ReplayFast.packedGroup 6 0x20844e8854708223cc4a2a88a9114e283c46888dd08a62614a29823b10b1114e48487b52da109d60e6819d14aa00a400b83a707520eaca1187fd209e28e45248275146a52cc2828a431b024f8c4b0812f148a28f4a04898484eb067452a904f14920734a118a39074e0ea41f48d81147a290c2089752839b208413a8943033a295400f80170052009422989670f7215fc5268585130a07342a18a431042274405e88af147a26c4071881b103a4c94471891d0b4e24cc4fb94330e5e29423dcc19d14aa007c00b8029004a114c4b385238cf6234a229c4530a451bce1d483ab2d2d114e22986f314991dd626c948c8de7250c0ed882113a20ea41d594312836206c11e88a7141e3cc4b9a4453886206749e9443d8a9a3cc420888a9114e114c46888dd087a16ac2d384890f6a14822a9c1db01c506760ce8553149a0e1c4c285430a925d12291c8af147906762a98a4d0fd206744a181db0b56238c40e882113a202f4b96419d833a0e1c4c280ab0cda28e20ceca430aa629341c3898511425c94524854921021fa42c98775104227441c986f311de23b44728875125216ac2d28799033a122c29146f38aa629341c3898511425c945248549120a293c3f487750e361ee4a198a510b4a237446f88cf11e61e6437186f32512278c51a88bf2e2a2912450d311210224145278553149a1fa42c98387130a1dd441089d107260e9c1d585430af62924521892f2e861e6452886e30de6278ca2d88e111ba20b446788ed117e291470f971513ee22844b048bf8ffe208439388bf13ee283c19f82872779516e2a187750aa629343f4892f0f32290c1d585a50942122c904492f9486150c8408553149a1fa42c98775104227441c9892f1252239447685a50e3650ce26c84db2ac62912988c553149a28e44828a4f070e2614988972514920ea445794b714794c462a9878f262214642c3531194920ea41d5945a920b154c526878f074e0ea41d586af2866150c9888d81147a241451c867f2b2e2924a2dd4112ea124162a98a4d2866150c41089d10d261fa41c389850eea15ec5248a430d724f746a4890d120a067443a88f328b550ce3578553149a0e1c4c2878f2e4a29242a4931124e202ac33f53119042274434997491285154e1c389850f1e154c92bc5812621234e1d4844a8aa7154c1c389850aee29243c78a3911a6293c3339257149e1f9c41089d1074e0ea46c094331285495e33f8a390752565c51e48d3870e26145218a390aee29240f0878f0bca174c1d483ab115e28f420897532a9a3a545228a510e1e11a437592568aa70e1c4c28577149207840ce97371472154c52195ff115e28f420893fd2ea6234caa68e9511822584522943f14a157fe1c389852e6e290c51c857714921e3c1d383a90756293c33f86672b2e28f4b4c95ff14895cde4b081d30156250ab8cc3a70756387c4fb813b12c11dd61d483ab0eea5cda840c82113a20e9c1d4868b0d32117451e48af874e0ea4b8c4821ae9e2084ba08a5490435d3c4c29731147a2084014801707520eac45794230ffa28e48278a490822290cba994b30a0a25840978a4502324202ba9ca39075250a451a504f8aea3a4a457ca43149a5d3c4c29731147a20841d3826b01d6293c4d8904f0c5e22baba7c82104d62084ba78a55149e5cc451e85d30bc21a041d483ab2ea6504452480ab147219a41d49596aea72954ba8c371141d5d3e41083a929922924b988a3d04d6293cba780ab147219acacb574f8ba617840558682ae9b0094059574b85f6087aba4c1db27b951d64b8941112bd28461d483ab142250445304837906e51d2ba3c3a7075604ec09e973d940a387c54e5733a70a57a2afbd5f7155e1fcc55955f78fda1fbc556499392fa387c4c94e9387520eac74954b98d2257da4c4c9890ad2158c54949899322156c4cb49539322254c4c453d3a7a6295278bccd301613b3e28488a58e5a558a450ca351d9e26c23dcc3a707561c8c39089f71c3e2912229c8a1114a229c47187b908a520864108025002e02ca410c8212e7e29341d4973d1286112c0ed83ab0cbe19ec52a87e91e2e237c4798387130a5c9452485490ee61e64906925f092a290a78bcf1729725ccaba2d72514915d0e2bd8a4914861bacb27573dae6228f44a188212e7e29340ed80bf2e7a16142bd8a55149252e4471881d2e5b5cb40725741870e2612b9fd46f2e7b009400b80aea90b134452253d3804a005c9f180b0904320844d845778aee5c929a4c4fb2909326e39685072ac52086b988a3d149e1a444a180bf074e4e144108a550fce5cfc9a488af880e28d2410ca4f12862084524972d193520869c289432e5a293cb988a3d017e4f4c526973d280222bc41080e52e7f074c4b0573d8052007c01280170822259c2bf83ab1fd6401c805848f14854f4e64d8a4903b6039440e88e327a615145214c9b87520eac3bf85390a8615d464d8a4cae7715ecb9257398cce1ae2b98c6ab2e615cde50787732e6b5044524573394925c944c25731874e0ea406c8464ae5f06d40d6819aae5b250c4b0806913614a261d383e925123a72b93c3a707521a7c2325289803e012293dd27b243e12549444f9f875649ec90f84972139254e4a983e9003e005c49e807f00d63e7c80a8ff1092e3e8a80ac493091e3e6a7cfc3ab1f3e40542548fecae4b) (q (ReplayFast.packedGroup 6 0x266c0588aaf03a22a5c2a284dd0b4e05a40588aaf03a22a5c2a288df106629b40c550f5956e25de1be819c880b0eac90484ad24c902c62f285d30162101453d90a30afe1c3c4bb50a3a9865cfa4bbc0b1080a29eca37899b152e00a400b8977212b04bc08c88d1154341bc24a909294db04644bb48d18756422a202c0b1115e2a1c54b83a907561014a6088d1075a29b42828aa1212a15dc554841108d2491a84ac0b1080a530454b88d1075a29b42828aa112ee22bc5438029002e0ea41d5899b025e046484a904f22b62aa284ac0b113361014a61843107520eac55b858d210350441b98a2c91a3234455485771501234605888af150e0ea42089200880b02c44578a870862009400b83a90756420420288d1248d420605888af150e10c4012801707524804468c41111a22aa2202c0b1152e179401485d3002e0eb424a849714da10142828aa108d22aa48278ed70e1e292609790928163009400b8a4921022adc9f180b121022adc8278aa90ffa292453d8a97074e0ea41d58d8129662a1c2089201248e0eb42348a6d0a0a2a82840ca4914f62acc54b85e50ba60eac3c786670e1e19fc93c9211092a498a524d081086215fc5248387156d420684096272107009400b93e3284602ba840c025002e404c3fe93e327ce02c2809c5e50ba61c3c53d8ab3152e0eac55b867f0aca199c76cd2812452125494944e984d62772228c19d141224c20b6c94b09f6165451c8867101a404c76c816d04f251f451341a591ba229c47088c109d20eec0d2845088cb0e9c1d48464a0e71fbc4b75013932e28e44a5816909f620327fdc07f06c53e7e0e581d3127929be1d383ab0e4229ba51ac1db28a10e3e1d483ab11da0e3c3b98a349ed7020c74e4ed58bca174c2f085db074e0eac390872312da387c4ae4e23865a0ce4121481b874e0eac39087232e79037e40d80de9a0b165c2ca8a9a89f702fc05e84fa998f0ea41d59474950310c4ab749fd874e0eac4fe8e1f15012a3e39195352db21d3a3dbc3a7075604f409d87b68e271fbc26e83a707561d3c3898a6f8e461eda4c9c3a707561c84391899283531a640d44a5589ba0d8c0128ed494a3179c0ce4a4faba6237a526c48d242d2916243907094870e9c51ec0eb1d391196067846494730e341c9882113b128d65529411144d2476348869309f72a0cb9889d889bb13ec51e84dd09f5229605f80bd123913764528a3512c613744b54a3589c213ac52e48a5948a290c26c8a4c880b0e9ca60840489f728e426c88a5146a13ec527894314ca13fc5364a4f874e100c4b144fb89b2229427d84fd0a022aba27dc4d9114a25cc27d8976947328e454e8a8f09b217942e985e10bb625b427c84f71542297c526d54f2e6528e654785e50ba617842ed8a389493266c2c08a7a948b13b426f896a94872a5c2708976947b28f4549972912d528f626d84e112e528e6279896c880b4e142024a3589b2558c3e483a70756284671184d088a7239443a8452941f06ec3f145b7875616dc7cf8493095248522dbc3a9075641cc8419095213a146c24785b693ef0d8c00f8017074e3daa4f1c601297d27463978308936320844eb498982e60d6223bc5970b2a11da19dc391071a0cea4c2c449016d16de1d483ab15223a4c68297250a722a640d587c70b6e26224b3c01708625d324b0c1331141250e1d38402925f26f41dd89b886c70e9c8cc836289730a1c18483070fa25afa1b1c92f06c657a425c85e912ce25844da9157045208944a1910a92c326d41198235045a44c44b090ba92cf57a44da8fbf203a089c1158fb112c23f7a25cd5e9136a259c25c901d04624ecc7d844b9874e3fecaf483ab1c3e297c80984b906c63f7c19f819d12c629b40ea87f1198d259eaf483a70756387c52f83632766259c4c2833f033a258c53681d52c8229724c2d5e923aa259e4da822f046a442a4b0c5d3267a0b5c4508a5c9287427c52e492fabd23fbc4da922104664ecc8724363abd224bc4a1896113ca0d8caf48963065a26d21b1c92f0756440c1d490f513ca26d44c2836312ce146c508498590424ec485d822d2215259e4f283791ca256c45378eff14c925867d88943abd227940fb89b4925f174c00b92b8925317e49df491d93aa5cc453849098d261a44543973113b924161d483ab2406125492948d18aee02c245fc7f92bdd22a630995de91430eac9d59225106f428c24b927c8f731f443d547b79416387c551427587220e4c4e5423b804a17841249452839b151ca2a419d84ea29342c981cd104227441c98029003e009400b87b5147a08ec063896711520674055898503a21edc5229719148620dc4b047b7833a1ee446e87b6833b067452a801f002e00a401281cd0f6a08ec4b38859149209d4526854b11411ede13a8a4d12c2139c09e801f002e00a401281cd0f6a08ec4b388a9033a295442c8a490b521edc52147b9803e005c0148025039a1ed411d8967115220844e88a3d018e09d4526859307261ee440648a9833a295442c8a49039a05a4450c0ab130921662bc8e928f6b0e9c1d48d80847709d45268593033a295441089d107260eac51e80c7047629247858e930de626142a1816503a21ed42d388dd101a5c6452287b9827a25823dac19d14aa1bcc0da8a4304ea29341d383ab09b2136ca42423b84ea28f4526819d14aa) (ReplayFast.packedGroup 6 0x5a42ab877301621f940d0811314e625acb9581cb10a629fc0d489d706fe20820d4c3930351214e0e5972b074e0ea4b98845f13ae02ec1c989fe8f6f044cb138a708cff044c27483a9075619fa324c3a707520eac259969913fa2a244c7864912d11a361d383ab1c3e282c26e8581156225e451681d70f6e0c949e8467f8af6504450a42db8fde1692089c11312ee17942e983a9075648049238523092e123c928907f24961c5438782db0f4e43cc12a924e8a470ea41d59201092a491a208c3a924a1044e4bb84e90162179401485d3002e0ea41d581130822504482785770e1e28c4375921324ca125c52444118226148c4578977086202c42f285d30d1a1c3c20886eb004a005c33f83ab0b1a0664b82441195561044544468d82261a342c18a808d1b009421880170a4619fea618f168c4f0dec410411392ee044c2a18a871d26266a089c1130c4e0eac7858a808c4f02c427483ab0752044ca088a270fde13744bb84310bca174c387885314621dc43758a7b2425044e29184e9115e044c4b48411198d044e0588523115e19fc3f784dd0b4a238448d89770226189c208944f13f9189e0588977074e0eac5018e1f1536189c0ce467f954a1044541411381620c9439185230d5e25dc27484dd074e0eac3f785a5291632ac9fa955511c20194089886912360d8c54794e50e9e392428b885d0be2126425683e910121a348fb452392ee13a405883a90756148c5159411154e19fcafb8aad120a547c2a684dd074e0ea41d59699150a104490085a5273a259a482c52307560ea42748a2b28222a9c1d38905153e5a64a9f8a8492cf0e9c1d58e1f140e1c8c26e897502760c94aa5874e920b0eac90480b112ee148c2748a2b07560ea4a088aa70a9a2a0433f8aad12ce1c840b985e50ba6241438a870f26ea54e47718e19140e05040ce8f4d063e41924b3c72107560ea4a088aa709ba1bac3788ab513da1e04abd8a07047622f446e93af033924161d592648cff2a041d583a909d2148c515941112ee02c42f285d30cfe547c9f1870f156a1bac932467f8a46241433f8a84920b2a0429183ab075213a45159411154e25dc26e85e50ba610444b3951f13ce3bfc482870f24b1279e20883a90a0a50a4534496787560ea4923467f874e0ea41d596988a4710c40128017016e1374291867f12ce03ac1b183a70b065a6a33fc977086202c42f285d30e1e19fc4f386eb0cce49e24f3c5e50ba61c3c2918977086213a40128017074e0ea41d58a3128221634555819913ce2a246c080b293cf0ea41d5841124a241fc24c92468a4725dc21885e50ba6148c387867f133619ac4f3499b8862266c2b28a6d133d148e21885d30bc21a0c29187811d2625dc05885e50ba61ec4a2687af0e2a06743fe8aaf143e13745528e5106220c7cad08a02943f25dc2a6866b24e1148e749897709d2288c2a68523143e0ea41d59255242e10d49404a1f92ee13a47498a230a9a11a450f866b07522acc92d45238862148a559c3a707520eac208969914312abe1d583a9282215342b38a87132a1ff40f081731eca066a554c3a70756287c70f89f4952f1f443d64a878ab2153455249e787563b624bbc0b1033a25dc54c84e9143a13741bd899102e6279c2a18583152626ec19a8e5094f7157c21a8a4f2ab9252626e97310f6a22bc4eb8949152a4a9434993988c4f07743f783370c4d29b62a197252e4528b649981d712f127fe26e83a707520eac96a8a9319fe5a6422e8d050d164d9a4eeca7f0f6a25224cdc99b0ad6159c54c499b94fa15a4539494f8162252454a89ff0fda18ac7a24909874e0eac31592411fe6123c80b48d383aa572a0d0c0b1074e0eac0d045238ba6178434144e986ca067211dc4691979068639087232e3502c605888d3145902c6274852301620ea41d594110342161c80941a187560ea4a088aa909ba02c4557852314f613a45598a970ab24c5c46e88a71212253c11d8a87082250040d08d4284775cc411d48d389ba02c4557852314f613a45598a970ab24c5c46e88cf129e234c1d4899b156e53245548f2921e9266e26e80b1155e148c53d84e915662a5c2ac931711c623f448495f72e7113a64a783a9075613a455494111e1628b455b8369033913a60588aaf0a4629ec1d388d31e222a1c54b855909ba06749d788dd114e3cc4274494f91a6148c53d80b1155e0e9c1d4894f0b122aa44cd8f11296e2a1a4cdc99b129e2aa40b480b1155e2a5c2918a7b0ab257dc53692ac929f0ea41d594112716266a469c94f01622abc2918a7b152e156426e81db0b4e238c40e943113ba5cc4a368a8690a70ea41d585411c9e14e2291c0b1155e2a5c2918ab321022aa42a288d313ba214c70b894e90a7234c4ee910311c623f446e93250a462acc48480b12bee1ed454386b904a6214a469c0b12206148cafb8ab31212238c47e86b90a462acc4108669156e234c1bd899a91a71614469510381622abc54b90811552151429195f709ba169287ac7b5150d234e0588aaf0a462acc26e88d3254a02ac4a748d391a6238c47e865f0a462acc48480b12bee1ae2840d0812e76266a840c859156e0eac1d490808a470ea41d58523282221645168ab7220615ec87a51038a46216455b83ab07525044516972521eb0dcc4cd4523833a148c1be8ab68a47148c55490f50b0a)))) (q (q (ReplayFast.packedGroup 6 0x55a44f5813f132e55ec502816d28cd04fe2ca813e81f301fc0898a790156265c1bd819c804b03e4012816b874e04660758406804b13a44af807f12e6013c0b580250bc2514c12488210f02137408c84511ca255ec94d4119809e04640b585852e3a13a42a28cc682d7013c08c885900fe05ac0d08a911322152c54941a1834215142ae89948343265c2a88aa482d7013c08c885900fe02c40b581a112e613743f789332736076c49e41a180fe02c426e8a91132241cc549416b92d606840b584e908d2331a0d0c8e1123602c403f89730fde13742f280290ba617842ed8017074e0eac0d0416b91c2246c03f80b109ba179401485d30bc2176c00b83a7075605ac4b987ef034325b476a812f1c3e0684504874e834325ac3718349075628246d2416b896601fc28884dd0756497207cc0f900fe145c52a40f981f202ac08cc1130052007c012801712c903e603f84dd003e005c28b8ffa80ff013c0898029003e009400b807f2106259203fc3a7075603e402787fd023201fc2828a1082330e9c1d580f91c3e013c08984e9016213742e99423142a29cc20889fb0f0205ac2ca83910e4604ec192898d039604640b4815d19f220ac43382ef04f20d740da84d70fb2119453880c70c4e275203fc3a7075603e470f804f022602c426e807f0afe160c539841113f6251c7cf898d0b2a0e4409d8325114a04fe08c86a880ff013c089807f2106295a03fc01f002e01fc09f804f022613a401485d30352428c50a8a73128e05ac035812f0342405408c8fa2835303e400f801700fe04fc1d383ab1c3e013c82780b10052174c4a781a902d604bc0d0811904422a9c4a6855100d63e8a110c3a70c5649042479076835313a40588a2b0352250209fc04f210604fa0d4c06b121106860148017025e254a0b5c7810ffa160ca3e81e102e61eb470c819a827f013c9f1813e81f3013c84193e301f204fe089898d14e600a400f8025002e2594097811911a103e60898a7314ea1042027c13f009e267c07c85e50ba61c3c0148017212a25e2027c04f027e2ac4089925714f904fe09f80f901621bac2f285d30e1e21ac1a491da827f04fc1d383ab1c3e068209fc3a70756387c07c80b10dd6013c2f285d30e1e13a41d48a27153a5044aa88aa4809f013c410837d0809013e02784dd016203e4202855b05b6237c47988e1123604fc3f785a30bca174c38781a902d655c20d4c04f0632137405880f9080a156c16d88df11e6238448d813f0fde168c2f285d30e1e13a4188816b0e9a4ec40d2822b22a506964d684b9134905ae1d383ab1c3e1ef43cc85110351013e26e80b101f210142ad82db11c2246c274804f13ea1c8cab883231359013e26e80b101f210142ad82db11c2246c47287ef034a16641d483ab2822013c1c887232ae20c7c191882102d623bc3b989be82d71a644d1404f87560ea4a0884051406013c1be8820809f17942e9870f027e02c43f7840501f213742ad82db11be23ccb27877311ba229c47088bb11ca23a40d28599003e0e742ed83a7075609d411089cb0d32031ca21941311de106420b871b0e421c7438f8a0109ae257409c81d7106a147c0b584af096245542fc8037009d0c6626e80b101f210142ad82db11ba4c94470891b034a13a42f28029053e0de4410844f05320c644e589f5070a25f44f8898886331c8c18c9570889f0a7c2d183a70756387c07c85e50ba61c3c26e8029002e14444b04405827e02c426e80f907560ea42748a3128222aac2a282db11c2246c38985e50ba61c3c1d384051416387caa88aa2880b0c8c4e4413f81621fbc2d181a50b3203e427484dd074e0ea41d586eb0de21bbc37386ed146229bca088aab0a8a0b6c47088e51182148c20b813f14160e4411d8aa3080a125428e91f5089e23ba202c3ab075213a45189411022629f407c85e50ba61c3c058925f080a1a342c5413f87560ea45189411155613741ce83a71c3e0a1c5518469246612f48d483bd027e20f2208c11309d20ea41d58a15282229da0d4c4dd2766095488741a5834a03e42f285d30e1e13a426e83a9075606a4909926524da123c24b92731542104450c94110332162a208c3a707520eacb4c85108353069407c80b109ba1bac5448ab12e621ed445789e112a228d455a41a581f2044c05883a707520eac0d096990c9229c4a3785810f6d068607c811309d202c4014801707520eac0d086eb146229f455189792822495c555812f1b46267a0d0c0f90bca174c38781130052005c1d5921324ca125c2478aa124e604bc33f8581253d03e608984e901620ea41d58a730342287454c94110fca2a442ca8773071a03e453f8949034a2a4a07cca9907560ea42748a1d28222a442ca811314e603e40d2c1a910a503e61d4885d2402217426e80b115320eac1d484e9143a50445488a930a920b6c46e88cf27fa1dcc29080f90b2a1f940d0838d11da1a5c34a893902260e7420886e90dca20fc41d888311720ebc0d28472882317942e9870f0821217654984dd01622a641d583a909d22874a088a910a920b6c2ca87e511ba1dcc0d0838d11da1a644eb86970d2a17942e9870f074e113c42e923d1042077405887e5022624e41ce86e90dca20fc44183af076e00cc44d89ba90bb0e9c8fa438d871a0e4c4d84853a4ae26420d4c3ab075213a450e94111522) (ReplayFast.packedGroup 6 0x6a44da89e514ca166c4008a5d0052005c116823301061d8419f821f216642e424a90c081074ecc05890d4802f0c644f289b5002e007c04185d300ce1abc9d980b1004a056cb0585e92762099c12f872f2ca60884089961e82b70c644f28165002e007c04181cb00ce02c401284dd07561d8419f8fa9033a27e4088815a8053072c0128a5d002e007c04180b1075600a47f190171fe61d8424a90288053009452e8801063227944da816501620bbc9f391d72766072c0128029003e176c00b83ab0ec20cfc10f92e9134d05960e58025003e005c1d3816512e6142c041827482cb0c8c0ce415d8bfa0ed208dd0d723ca03e6128916681cb087c8634081934e3ea2033c0e500ce046c07c8081033a04fc01283a703423c44135954f02ca28144ec820702b9059605884dd03ba4c2c43c882d10d20594500940712b9059605885e50ba617842ed814112da56444ac414181621374a2e408181f20204072811b033a06a40a0415d8162009426e83a707562a0c7828857105a21a4a578a9d0e5a135c4b9813903aa05820a0c0b1004a0e9c4fc89451e2209ac52c89d3018e1a64103825d10ae4c944348877295e239c52f8c9b14c903e607c8a690102253408d8a0700ce02c401284dd12ea04ec0ce82db03aa2ab40b08c9b0f6a20ac54f8a85117a4d7a07cc081129a046c50380e500ce02c401284dd027e553c54f8975155a1c9c0a0949b105620b4433887901f20bc2040c0dd270a020207cc20713b6239c41040818fbe037400f811b002e020407c815d13f103e600b801f01ba020407280670236176c10f8165034a137400b801f01ba02041b180250ec2067426e8017003e037404080b1004a00a41d580f903b2299464d896314be297469081610e4e3ea4415812f117a15dc11d8a6082cb005c00f80dd01020572072c067023627144d48165127e0e344da89570162137409d93f903a620bc40e80e5260e02ecb9389b8871b046c03389c5135206840b2c3910162009426e83a71e2209ac4dc89a30b32031c1c6813f2a9e26f44ab89c3027a1c9ca4d81d7137620ac41688bd101a238411d81652a8226fc37989c8871b0e9c00f80171ed626d2191c0b109ba50da033c0650fbe019a036c0650fbd019e036801f0236176c10f83a7064629a44da896313f209ac03389d3040e0e348a28233276642d21c6c11b13f229a413589d3040e0e9c7888a59226e453c2f982070162009439e860f0c6623d4782880710ae4db41e3432380ca0572036c2ef12ae01b44b1416b8ffe1d9208dc02502d60cfc08d8017003e020c1d383191d3a279218cc37503390bbe177894500d226d2177c06f00d624fa13ace9d12c5046e012816b033a0cfc1d383ab1c3e02c426e89430a16046c4b5897312b60de472889790a8615147498970823700944a1850b074e101c0ea80b109ba019413a8879105a057c0b0813d2e56046c4f4427581624c2c1ba89ea82d70e9c1d58e1f0162009426e81cb033a05ac4ba8a9f027a09d42858a95155a1fdc72887550a8615144cc9725154d09d64e289750162007c00b8a69010601bc7ee416b82d6009413a807f27625cc49c283a70756387c0d082ef06460c64037806d80da24ea191c32312c509d69c283a70756387c05885e50ba617842ed81bd2e4e0684177832312da24ec4b4896300da09d2191c31900de01a44a2431981623f72177d38501620e9c4ab893f136a24bc177416b82d6005c00f8083276609ac9d8960b148626d2177c06b1fb50b6e05893a884eb0eec7ed4249aace3692110d5e31fc9072e26e89f68353007c00b83a71ed506969d9960a81f325140ec84dd0fee16b407c88e314b22074b98888113a506861d39385080d05b63d38686816302c40b6895712ba0c6c0ce416d833a009439780b10622255c193895b02260df44bc415d874e3a72058c0b1033a0ccc1b289ac827f3b3c01241138ff257c207cc0bf256902c60ce831d066626a4012872f033a0ca41998311134a56841be89c880ff1cbc186404f8fd216a2012c0b1004a013c19b813e809f0eac1d4815d282205b401280f903ae02c43f7807f09ba00a400b83a7009e04bc4c88993034224cc470882d10d2246c3a9874f2756144470f897d29465bd4116897a809f05b40278113034a29cc2c29720834b0574027947d04f21e041d583a92822009407c81d7016213740d281cb2af606a4501887d0a8a239449941cb80fe13742f280290ba6005c1d383ab0e2a04cc14c9245114106a607c802514a202c20d2c1d70fde1c8c09d883082bb05b401280f903ae02c43f7807f009e044c27484dd074e0eac50e8a151302069442c85851446151449988e1105a246c492815d022216dc28884b32e5e2aa426b87230f921f44b5c874e82db02c407c87ef004a013c08984e909ba05b450e8a15273621644708a23118206943aa8325287e2aa20d2c02509d204ec09e8aa882db0eac1d49411016200940d2833702da02c4012833701f21374548854b1ca106961d583a9282202c407c87ef004a1374410813f02da0e34548972b13ae566405e80c713b905b605880f90fde009403f84dd074e12ec032969b06c504fe410802509d202c4188832506720cc44d493b1034903e60ce807f01f2252c27d802503a6013c0898a7910b22a942748a270f025d1c058881b14722a4c26e87f1066e)) (q (ReplayFast.packedGroup 6 0x233c440427b84f6150c3ea87cd08521ea445d44298b3a167c954829f04ae09ec2cd859d1136171c6e385a108523d4c12a88ec84f70a7c44d85c711ce180c4778881280a23cc2cd88b904f63492479c7d5037651f47438360917307043ed830f040a584a13dc59b1a9e09ec45c8e6691df16742d08f13053e166c44d85c71b8e167c79588ef1e3222e447648ef8a8606cc0dd819b0b36226c2e3838117fd23b673c851b1d09239e45d87d50f9a150c3d645c78b8e220246ed6af1ace2d3c1988ccc919f150c0d981bb119d171e2a181b30376171c45d88cf919e066a2e3c59d113623b42d088dd03fa171c21488e68b8f167c2ce8f5127fe4aa42e348dd91ba15140fb8c7691db338c2a28ce09177226c2cd859d115e22ec6e348e78b3a3a147378e8b1cf123760fb8c7491a34ccc5b784f31b6d233e44d85430faa1f342cd859f0b3a16843d787ad1ea23c4c3848dc326fe3c847ba8e8b1e9d22ee6e6854f1b7522be457855b0a8a372245cc1f718f122be6e085491b71220644d859d1102229e453855d1a25229e5fe854517f122962ef85d10d05226e44d8f4b08663c72450c04b009a05423a0c00f0e81226e2ce85a1085122062cd859d1102303c5ff854d182d22062cd859d1e460e3c6dd487789061b4c3bd87ac90d70e542cd87fd0f021bea177c1d305dd219e2af893090bb151c9a348598aea4f9a28ece770a391c9e3938cbc90af3ca446788dd2ab9214e3609686906f19cc33c85b6906b167405c87090ff21dfc3d487e3106319d433e86a8905f00ec56a48218e161c0c2db481b90365ba464684f31625206e5878c9f09f23222239c0f5092e11ca406c5fd094e10e43c8880b12251fbe779829c8fcf0f9474e47e5858e41523efc77f28891ef684e929720e91ede02f8eac839b55ec14385db03991ed60b98e628f334f8c28845e791d221fc2f3478381ae00aa3bad439259e429a292c16903a214923b9c77f0f551d5604895a28e9f1f643e5876685df02fc09e806b01bf0bbc06f44418cd61104afd86b88e9b157cb89463d8066538c0268897100e205c47a807509f2538231dc63d0b7a18ea389c02f163d1bee30a9634802f005cb7046f3802e599a23dc01708f51bc600b878282f3005c0bc46ef802e518a376c01728c11ba600b93148dcf005cb2246a9802e592a352c0172c991a8e00b94148d33005caf64697802e1a8a34ac0171d8d032600b80c88d1b005ca534689802e4c2233fc0170d49192600b8b2e8c4f005c4e34625802e4eea2f5c017273d17a600b93448bcb005c98145e1802e4c822edc0172565174e00b86888057005c01545b7802e17aa013cecb0485005601380150265108621084ae8b0707cc0f7833f13a1160611392748aef03cc365883c8aab42bc7e88faa8a4759f41a44521abce42c228fd545069114760468e8f045639a227dc72d0a123b9a274c1b9141d1276288840a85e30cd417840b1893a02c2229c54b08a513760eb96b284fb08a413e42a18bea0a82266c33f2e3d12ee3fb95d4896f186426644b18db65ac20cfc601033d11962fa965e88a3077455e443d8b363aea068c01704b20c6406843a787ea550a1c7c5670aa908f61199148839b1f4418740c78bf219ba011c0230d5e114203cd0ff049e460a011c465074e07cc0f8838f2742008c2f180ab27c608f403c80c7085653240e68a0d03ba289211ec31903da17542f181f114521a0c11e8ca8818f0e9c1c793e308ca02ac0f981f127420c6401185e300f210aca6481cd144a285c5098a21018e10f450d41cd86320d9451b8a4b1476073452344af819e4b22232c4650631121e335935688cf16e40d6830e874f07cc0f8838f27420e9a1c7c46703e607c41be8387071e26244c1446783e607c4529836506f628bc4c4899c88cb0964136445589e63942228c31904b209ba227d56b2b69106611490ba86c75514288431986320d8c4d7431986ca0c621c6c0dd04ed0c6618c8363071a26aa20bc7fb08cd0d8e0f681ef06c6104607590c6880b02fc9f843c7a19e4354152903287571a4480443a983ba4f7200fc1d50666007a1d3c3a713060dbc50643a786ca0dec4bf439daa8a144a1c7ca5306e228321c6c1f303e20d641ad81b70fa63c9a1b1c01d03da07bc00a807d218d0c8e40085b88633273c1b2837d139a277c0f981f127410bc6316820682d705ac3b5872f06810bbe1dd88a7117a11543e0934285b7005c053946084eb1aacad9425d89823bba003c6cb000e1bea11dc35d06b21964757420783ba1a4400f41cbac861894a9841a98a024af20d2c25f04dd06863ab875d0fc506762e08e9a82cb1f643e5876482bf1cac30f415ba75624dc3ba88368283336c4988cca827f158c49840b18942122c90b4083893a126c243921c80db15442b4855d1c05019e033837906ee3052033ccfb06fe2ef2012cba718b20dfc647401f8fea3e0a00bc19d064605940e5831900ce02c401280170a1627ac00f806d067e067450281d52c7e0502036c01f0396009400b850b027e2a742cb8a9300ce247418c89eb1472059435780b109ba174c2f083a7075601b4384868115621f9c33491df239e472425b8497071e20ac0af406d803e072c01280170a162a4c0b28067016213741d591e1033a1fd4b56402983aa58fc714401f80da005e9d981cb0632009400f85db0756) (q (ReplayFast.packedGroup 6 0x1d472a4035a6fe1cf401a8f69008e4bb479a8f1d103205447b88da72c263bf41158cd9247e39fc47c86b31116125c2094151a6fe1cf478e8819092a1b24ae893230d6600e473f40c588d61c9425e40c182a2030425a8f5902a2030478e83eb10323cfc7a893ff1ee23b7c72a86cb018a13b4ae841519e6a3da40a88f1d07ee00d4a2c85cd038a079c9878e7e83cf3c7440c82271b4103062cd859f0182107a0e2cf1d05d6122410740c189b21f343ed80c1038a1d942cf87091bce0df46b741c58182136478e87cd0fb60bac2448bf11e7e396416c876c818320642cd859f018209f42798cfc836700ec0758167a66202ca01ac0351c6101d625d95d0806b071403a8035116d01d63ed81c506221f3401a87690b36167c4774035806a079c21881c5119e3c7201ac16703663d7c03a881926fe3da4b098e550e7a011c01a41b38b36167c1f4850f1ebd059e0d98075038a05640b3407580ea39fa0e2c0751cfe38c401881c510323da4023823326fe53bc1f4873d2a2d079e13d8f630b3616746d441c59ebe38c477e889b05da07143e687db03ce395416c876483cf0c7c0aa80750f9a1f6c7b4876503ce23b4585431f838a01d418f8e971e7e0b64742848d1ca90c7e0e2831f05b23dc218fc1b30f9a1f6c72a815502ce1d92176c7cd0fb61b8c3b242eb97e20bac7968e5f09123d447bf42eb97e2128424594cd1c9909f640c859b0b3e33dc67984e70181071639e81b300ea20643e687db1ed21d9402381e71e7e23b41238e8511ce055424681c4848f00c4a8b41c590322c9a0e0c4e309b613cc5b241bb9b3236542738b6283670ff47b4416790323da4b098909029d03162fe863280eb01d4217859b0b3e03140b382470a22107c72d85a11f0e38ec0178f690be23cbc11a92c5170e3cf424c8f431ee9059e03a842f0f9a1f6c3b340c580ea10bc3e6859b0b3e1f6c74c8075085e07140e087cd0b36167c0d981bb0fb61da420f8f0280eb01d47b440c19032166c2cf8b271656136c5944075885e3bf421782470d6609f40b38e311e7e3d640f3822d0d66054c450802f00ea203c95d8e3905d6204c4128205103209ec7b1859b0b3a03d4062811d0182060c2f7858b0f4e3bac16888ba82cf166c2cf83e90a1e153a060c0f5074a054c0f3822d114200bc0f48047103209ec2cd8075101e204c40b92bb100a209443788fb1c72082c060811d067618e4176831f02ce1d2496a8b5884fb079c0238f3f0b36167c01b85f304fa388471b851b0456125c287851107d2249213ec5f3006e011c2cd859f11420fec116871304fa144439e923f11f2205444580751256054c24b8f0084fb07140e081b303763c0c7ba827d2b49146e01b88191c4238dc71d8dfb2bba0312217cf1d270e1acc7b487d50f9a010c21787ab008610bc123881904f63d8c2cd859f0b3a162c2c38183086207f498795070592174428d847d076212b49c74909a5f6247240cc29f04f63d8c48482c11031249639e8ce9076924264848e7e8e273da41fe88a1008e166c2cf8e550e262e2cb64491d8062012c112807492130a7c0fe48f38042092a473c27b1ec6206640c8e549177181c3ed81c1061a1b54a6982989137166c2cf841e8c670acc71544298c020a8c21445c78b8e0cb41938b4c8b8f2c141948c528b4307140e081b3037624222a7cd350b3e16847908f1507fa3c1c7124121806e04821d8c037024a4d541d84429aa36507c4f143af856658ea13dc91d1136369c44d96131ed2239c44d9613040a1f6c0e0830d123a13647b480471176153c214827b0862166c2cf8ef10be61444479850f0e7a1c241f485c702620ebc72a8885176e045c4048c0f0c7218cc3f9822d284924762cd859f123a107c44d89252c2607047b481c5036606ec78188e78456239a492c925123a226cb0988e71ed2166c2cf822d083e38ea492c91d1136584c7b4859b0b3e01c44738227083e3a2248ec8e711361f343ed876d123a01c4b098f69044e39fa48ec7cd0a9e226c38496131ed2150c3ea88e711da50143d749099e0638ec0a98e5a920b278c300941f2a3523ce45d842926b9239e45d84290b36167447348ef883e3d7a476c2051cea08b470a48e7974e32242a58c86919f3da4b09827d1de922ee44d8f3f1eb2123c78e489b8f9a1f542a187ad0a9f10a42a7889b2875153e2cd859d00da22ec2a2854f183922ee2ce859b00da30642ad8c16917315142a78551183a19ec60d489b8852166c2ce889b1df2303a44dc59b0b3a548a2e3c4290b36167467b8cf50a962ef201ac035130d146e2cf859d01de11fc70544bb8d8a1b24365937b1dc111a60088021026510a613d842908d2377c055859d0b4212ec2ad854509b6376c28d81db017e171c44085ac8b8f1fdc6bf44bb84f610a42348ddf0156171c2a48ae50b42375c05f932b1af212ec440c8e3103a154a2e3c59d1bda0df46b8446988522204234837d1136153c2e3489b8b3616746be48818a8606cc0dd94eb0335171e2cd837d1ae511a62cd859f0b3a380470184691be5146e570855b15cd10a62a181b30376066c7a8827b01561f543e687af0cbe111c33d84290b3a16847a58f1d1eb2146c2478dd11bd6517c570442984f606ec2a181b30faa1f343d7844703363d442cd859d1e963c747ac851b091e37a213dc5c70b36226c13d8ce51176) (ReplayFast.packedGroup 6 0x12de0768947006a12da53cc3390666356a53bc0eb1fa529d686a825122c929ce48b94570a2529465b08c66949329245288bcb06e22faa538c7390a2129be32c81e694db2c0c1bd8ae894d32e545ac4a6598a650dc6364a6198a6297e1b28c4894bb0d5c4d44953806a254c0e3454f92d2554c2a74a598e72052c18682c92a89295e57f8b0306562c4a52ad10b046a3ec228ed60b0a3a0bb410d4a5382961ce4143830e94a30d941be8bda9497354469c4a3b948628ec1ae4a4986f60e1c1b78d469487290c6ae83711a6d291e3fd87aa94870df41b28d4c947758944ab828d03be029c06484a091f70e1c47d4a398b1612ec1724a3786ea0e041c18bea946b19c433b85e114112586396814c927b258449e82bd212528c627f8cf6945f27141874a2d8136092a219d005204610cc7fa4a2b8fda1d4a514c4f719ed1d56020875493c3054c848427d84fa2782513d1bf0e8a484a512c6a90ec9288e05580a12c621bba510d06323a6476c8df92e727aa0cea50fc7310d01287605086ee8687180c1a186809437166c05b4a198cfa19d44e24a178b16507250ac5e30baa1a024d7c019135d284e2c893729423131c2884a0fa61e1734ac14a0d806a0f92505c89b043128264e281e6940f0cfc4108766940b437c86582b3205d280e053896a9403101c20685092b8527fe397833f022527f63fc851a93f327e455c49fb8d42096418c83990ffe1aa40f349f9863a2b1a4fbc31d188927d6176821e93e7079c17689c5043d27c617d81e693db35c46af85471ae527ae254880493d32014256914093cf40c481c8805055e416a4f2c64d13c31e142db49dfa88e1cd42db420da44a470c8ce9221041a44ea273c5172aa6143a0e2c1c516a635bc2738d7293bb0f4430f41c5838a13cc2708d7a93b7010c95549a39a2e268c6c149d98d42096418c83990cee256a4ebc1d71575215e2af885693ab005c3a749d3a4f21d1493a497992f23e9c0ab901e939f143c3fc9552939b16444e5c10b26e527263368b9a938f271c25484ab2395271e8e284ad23d5271639b87330b6d14fe0bc853e9387131c9db49bf8cae079a4dec5cf196d26ee3ac875f03cd26e6410864d034126d639d81e6936319442db49af804205324d6d0e5206e12a488449aba1a64364254902e93531d6c3b181e6934f3abc4d2c5cf261d268e1928b58933f0e1c5af499d817255f2413c8270249266e01985f32a312666343877b0b6d264622384af1321265e3ff8821132b1aa43b34993a59226468538e9c841b1d142f8820c931f1cc436e8686931b101c264840c930f25c43e881129307024c11d824493030244057497da23a3ee481f91272232448c019897c92ff1814a4e497d831220ba4bdc61b2e9525e60ac8153214125de7e58fcf08663f1a4bac205011a12ec18087310b6d25ce048949892e31c244b6c7f90f5525ae10f86ed0bb6071a0dbc1b7035e066a4b4c7d10f8e1d9a4abc96912ae2f724b4c37d06f62fd24b3c1970322071a4b2c4bd260a161a4b1c96306fa0dec60a48558066012c42a49639af20e1c5f14961927a40ca0b1c1630695257e7bc837b06fa2eca42ac0732562203c2de885482db180c0b6495d8c1e25424adc6a905d525663d0858a92af0e1c6ae495389920f824a8c5f31db5253e9be931f09423cda388c04b0c221c424a6c59b0165252e773876b0c061aa24a4c1010055251e07680e9038d043e0db81bd021d25162e984d69287006c24249418de214e249fc105029924f615d82bf220124ee69994fd173124e66b6831d1a4d24de87c926d056246aa499c4bb05311e5e87f879721f524be378853e924f249c15d82a320b1249e83182af232d249666583651985247604e842c921348e491a44e389c63cda47dc37b19a923be2738d4291db13f4a1b45e78bce4fb2473cef3284d233e0eb806f292922ee300951a916f034413448a184be598244dc05d00b2071a239c3fb0466368219dc6c908e501ee029807b00a20cea429c5fd279920be25688db26aa057240cc18d038d201640288192136129c8384819891e124483d4805a12e42a23f1c69f25924b3caad47db81b24d023eac09b038d1d4631683390ea11f366c88d8f0cda36ca38bc6031a1a1c5c36786d10ed21a023b6c72d0a121db23dbc7b70f9a05640aa902e8f9b3eb40ab8f948f6f4cd47d84035806a1eda3c4c03515a91dbe01a882e8df700d437d4769806a214a0d0c03503411d2601a89f28e6300d4b7b4725806a5c32389c03520bd1b7601a970a8daf00d4a8046b3806a5442344c0351861192601a95a68c6700d4a7a45e9806a5b0a0bec03502f9168601a95c08b3f00d4398459d806a39822cdc0352b5d164601a86d68b1700d475f454f806a58da28dc0352ca5138e01a8ea8897b00d43b744bb806a1b7225ac0352599128601a9488891b00d4344410b806a042a245c0350c9111ae01a93b8885f00d45df43a5806a4e4219dc03525c10c7e01a892685db00d49bc42eb806a17a213ec0350f1109ee01a92d0841f00d496941e7806a1f8a0e3c035038d07165ac84db16a9048e09181c51912139c64241c589e64c6a0a8d2cf103d030601a87b707c501d601a81ef0f361e8433a93790b6d011e40085072cf500d602385910069011e0608f5e806b03047af8f1d10324dfc39e80351eb23cfc7a893ff1ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27765878c5f063a30fa4a9c02512a641847d4412f84f604ba4bec175269d254e0128fa92072581474f494f8aba156c5d948a7914e22e40368c16914f37cc2ab8de88aa3212c6e38dbb0aa22ffa425d6ff114d207e7288c550f9f315ca5b8c5c8e6b1cd45d28559174d1cd62ae95a88aaf15242ab88b9181d1bbe6538b1518ca323c64a83372d4d1b5e9cb940b00320f9a324c58b0e1d18264c685108bdb0f4428845218eaa00d435940c19c460304193832f16b90306060824286c31cd430f431f8e6a277208dd4c30a21030619c83351641007635780dd04d61b5ca1c8a8f01d603b408d801d0ffe4c4c36187d30d3a55dc30481fd261e010ca7d80c1017217b43b392bf05920d6c18f8a4901564ca40c88a4b15024544844802f06c21c4493a4361a4ea0fec908431f808653ec18f8a49015606441b082530a411826135801d0ffe1b0cabb87b304d600743ff86c32aee01e22eec0231529030601a8a01018114867e6897d045a46021b0ca4b0cda31941b28c50863f094caa3411b8f9e1f84361401d951e09ac36b9439003a0d241a5811b03da4c3c021860914b2173402f8a7d07ce0886b6b966281f318444258e38803b00741f4831f01d62a3c13586d728721abc06e80f903da4c3c02185cd0bda088448b8361226647b47f28aa323910886a2b830d0d46017c04a96d507cd03e600e83e9063e03ac547826b0dae50e435780dd2c1603e4110891728ae0c3402f96d70d86200c9578521150a144488685dd22b11486288901e8443088486e852123da177601885f50e2103e6075826b0dae50e4b058a8f01f2008c48b9457061a253c02f866d2dae1b0c3fd8c65194e0cdc58a40f9863e29d200eca8f04d61b5ca1c80f9001e006400e805f023607f430486a30bba245c8ec4609a81a0d222eec11b261e17b407c800f003a006418f80eb151e09ac36b94390d5e0374351891714d60d861b085dd04a6446c55191628bbb094c8b4436184a63f1208dc31f00f20c7c3d940f981da03a413586d7287203e40f681fd261e010c2e6860707c60f9498996d514b21f3c04a83490ba600ac4a3827b02120b8207cca8f04d61b5ca1c80f906920d2c1cb811b128e283c187947100460b3416d86090bd62a6a08dc0f906920c7c36b81b505ea052c0a196d707c20f9436196630bba1f1c3fd802b06c2029c52440f981d62a3c13586d72872582c32493131006298c07c830d122e29ac53240f981d609ac36b94392c161924989880314c65b5404a87fb063e2a3c08d83e50a2a177493580f9122e1a8c053895e82370c7c13586d72872515c2648917023503e607c90d68c9303ac13586d72872582c07680e92b1e3ad41f086c328ae1f3c3fd8803122e298c8ea895305b6257a18fc0ed01d203ac547826b0dae50e4a7c8eaf29ce269c18f86ef00be19242508aa48ddf2a9c1358eaf0bae03a4049881f29f203b40758a8f0dae50e41f3898d0dde19241a446ef84d653e407581f101263abc2eb80e9103e1b5c1f380ed0dde2a3c18f89a728722a82553c26b1d5e2a3ca7394f9063e175c0748093103e269c07680eb0dae50e41f180c100be05cc3248aa586922a86b05895e95371b0c3fd8a48952307b4303882104052a3e3e48ea495130c3418782c9069529de7328dbe8c931924507c30d2e0e0c3a36bc26b0dae1b0c3e980eb2aee2a3ca568a0f14ee43c40fe840701722a4253bd5771511283e0758a8f295a1b5c361826b2aee1f4c35780dd14ee07f498784070172181c8078a9b0fb21d3c5074a7781d62a3ca5686d70d8609acabb86af01ba29dc5558aa7154129de06e90c914ee2a948c94aa1849e4452547c6d70d8609ac07680eb0d5e037455081fd1d3a101c05c8aa9151e094c98785ed2aee1f847e4916b00661c44558911e951f094c13586d70d8603ac55080ed03fa02e42038e9d0fc22a3c558d619153a226a547c0dd04d61b5c361957701d63a743578aa9156245bc5479120956355dc557c2531f992aa6abb825323012a8636b86c304d655dc3d9499b807218444cd4a9f81720d2a54ac0170f55266e11389508daf09ac35787c90f8e1f3c3fd87ff01d61b5ca56899b152a2a7c87881fd134e101c54d4a9f9ffe490ca5680ed01d2037401885f504661c448a38aa11512539c250895e952b266c7ff9243295a473c11a8a949513093c8be499b9552403ca5680dd080e283c54f80dd150a2a94875899b12aa2a8454e8946950b44541279192941f101ca568a8503fa4c3c2e69275141e343c10d91c9151e44ca542d57f150a445486e8a8921d52a160268a8523da08bc97e8c71155b0cac6294aab849e3ed2554d4ad01ba269c8079275154f43fc552c5f515092a8e01987108daf09ac3e387fb01d61f243e786d68f6709543d94aa185f20d2254fc1fd15370b241ad8a428daf3a7436b8a9a951f08b44cd4a0f951e283a54ec95702e6290a54dc4071521253e34c89a08daf3a7407680e90dae269c12a8faf01da03a42038eaf0bae269ca738a932c1a253c54cc0ab12ad2a160188a848daf3abc2eb89a729ce1b5cb058a95880e2a4e629837d18e51b5e10d86d72b051c4611687109523290ca438956951f0a1c5214a89846a266a543c5cd0bb21c3a542c2332a312a0e48b91cc844b180411294349503400c7fa4a7f86720ccc5f44a7d8bb60d2253dc2d929d9) (ReplayFast.packedGroup 6 0xdfc5d64a3b9b9a0dfc5ff4a379a9613dc6a9424d849a28e2511c35705c928362ad8d6893d345044f493a71009282e2d1948f14151c4e085871294170a0c2ad855d18091fa63f48a4f0b55279e2af85591af1277e805920d07f649ba4a9c72d2dd5189633b87fb0c4a1784a234925a016054c84648fb93be079a45ccf5b10ad229e3fd87ae90d301149ec48578d5228943cd81e69043003c44d89730f61207e36982e48f9f0284053802a8e93052450e46e7a872101a36cc781148d044e08989868daf04a4095802a80ab01540af46b38fee13722abc7690e62180c3cd86868a6b435c8f182331fbd148611782231f7d147674e937082271b9c395811288231a6c34e88210e9d0bb604682ec80c71bec506401d80c64e1c00e426b94f22d3419a8b6880db44b41168fd880c7007413580630cf601b4055947f01d658244ab406d803a018c33d826b0d5e02ac224947f01d6530c203943912be29244db8ef300d90f560bc853a80db01b49e28a81182a155c606406d917201b453a88a686bf52ac5d342fd86fa308a16dca3711f628dc5dd837d1781085e37686b28337008c16d819a81030dbc5dd406380c60e5c075801d0d821afc1358023010219c433b8a35138a12f4a15960905fa29845e680a1014e176c4a382db042e431a17ec08100c60e5c00e8671004619dc4e287690efe070cb6a80e901da1afc36e94c304d612f43608a3501d6103420384d928720f5408d8bd5218e312c17e831109f62f643e7836506f60cdc57742fd903e151ca1b8c5c84f30d941bd8bce823702840538aaa8103020403180eb003a09aca3f9609153a589452182870475020600e80230d82018c11f827f01d61034040811b080e09aca1c960b28ae1b5c07480ed09b20e5c4af80a1014e176c4a384a105b606440ba8a4b079e530c49f827905fa317c6328c57188e215c62e42fd866e0df458a4279a2ca06fe12790d482370e5c3978a9b1a1a1d9a040c11b069606fc07480ed04d603ac00e8407287208fc03183970d821afc01187690e621a1c3a4808100820b2c55595450433598c1f3408180c60e5c07480ed01d6007420387690d821cc434387490c060a7c040826b28720fa413f802301ba0b9417a82871546251c3c680a70a6214d44a941bf82360d2c00e827f00c60e5c17e82f7128e1d5455982e48237020407480ed04d603ac00e8407287210341f4823f00c60e5c36086bf004603743ad89a9153614243b087310d0e1d241f396d52cc6070cb63853315564c1400980a70082167401289e712a50206075840704d650e42084063810200740318671023603ac360826b004651fc076960926e21b6427d81bf2c16147410c8a0b0f361e0400d8755276a0b748688924837f4dc461b8c53160a31c40ea87f1073621e4434953504f205ec52f40818692007403183410e121b041358081040a3a8410c808d05da006c02e84e3276a06e63aa82e481030074075826b00c61afc33880230cee0d2435484bd2856582408d841114c1018e00e80eb04d608fc10d80632c16046ca3f96091525018e08d80eb003a008c03181b90fae06fca798e7b1476093caa34063803a008c360823f06920d044be826b0436046c35f835f13521d6c07480ed01d6008c00e80812b3a066403194c30a1d020607480ed01d6007436086bf0046148404080638c9a1a1c05080a71446174c3a480628a4303b400e823f01d6143ca61841112be06445068e9d15250d7e00e80230d8208fc1a4834112fa59f43b287d101d203b400e826b28fe08fc10d811b01d62a9455a87550a420d7c74e8a42956b0b94553c48102b52a968638a01991e0df462c408192be0b945248963051a4c14389808092fb1d6450046d99d72093c734411b849a046a29ec36506f62ee227dc6770ce21b0435489950f361da208dc4fb0a7a03ac00e86bf04d6008c20684072872582c4be86d90c320f4436e811a8db319dc33886c10d7e008c55385e10c4a079c36c858b02f62a924bec6770ce21b0437389950f361bea49fcca706fa318a27dc01d01d614f4135823f0436582c206840709f603b4074893f07a6288c4af493f81d203b400e827f047e1b0435f873b0e621da4343874907ce5b54b3196c702351d2602f84e31e6e12844be44fb81d60074203840d0a7a09ac11f821b2c1609fc36086bf09f61b5c07680e90a4224fc68689690e920d7c0bb893306b51d263a48aa5a1a230841b28c22927f008c49f453d81d6007435f802306920d0429e86710cee1c2435497150ed21b7420380ed01d2148417293b502de296a29ec341069203ac00e826b004608fc29e865110425c5436b84068a7b0d041a4801d047e03ac36086bf081a101c2848761135203b4074852105ca14f4b6a83e7003600d479b81730bd114f613f823f089a0254b639449154a004c29e4ab38c061c3a558c78b2ab12aae1cb85db0056071c084830e955310040af4aa78cee19c436086bf0046256c2f086250692079c36c86cf05bd2a9601196892d521fbc1724aa38d820bd417b8287038e1cc43b481790f1926e63018648927f26e4173453d84fe08fc011864f2d125c54172893f09022a8c0e383950fae0a7429e963c954705e448e4aa1804239c254dc72f0e62281a54acc6506423472542cfe123ce08cc86c4a819e720dfc6f64a758ab63062500c7311041)) (q (ReplayFast.packedGroup 6 0x2c8418d8b1c955b0ccc1908cb88a43094c86244198a42106252ac697095d29361279050945319fc136461b8e32524403b44d1881a134218accbb186e0c541968b3289a328a406084d0865f2ab47118b69065e2c8a268ca291a61133e9718719099e134430d9490945329545148a4d04ae2cac29a8a64965729545828a55165607dc66d4b2b949a095c51490d495571cb47734a55945247546388a29949a33f412b8a391452171a51cca55045e08c480e4a29955628e45148b2a947313bc51c4aab862a0cb4193961d26b62cc44fe8383155533f667e961d26b60bf461989fd183d33f6b0e935b19fa0e0c58a89fd062533f69ad961d065233f41c18c6499fb27f461e4c7198e20ff41fc91c698e33f8c1fb8fd8955b2ab46384cdb99b62c8c2798cd6960b2c1463684f318d530de5828317186d106620c8fb099f70334aad4ce9a03e09547d84cdf820a0a6a544d2db1f1929363b584f5148b03048ea43858d2e117201fcb9f01d60e1401f80548f7b0694a9b438581d60e1402a8f2504ee2a3c544438580aa3c943b180eb0ca5032eae5839b0196381a033c067070a333a02ac05504df0e64136c26f04d90de61bc8df2893f4a5c3de849f14891ef694b8a4d0f79015602a8b9f81d60212436cef314910da62ef8b9e839b07341b4886d1af128e627e8b268c9336644988d5886db0db4b168cde80ab317402a8c9519d20d241a582cd0c92007454793ef1471192602a8c5d192a00741368ce92dda0d2c1a486a10c061b042c5864919f31a840118673106e2714109861e99d31d84201405581d601541a58ce9192a1ffc32945818b024542674cc5d00aa03ac64a834b06821afc3ff872f007610540b3807d02be20dc25d93ee99b30b0caed4ae78076105445b41cd9aaa0da202ac0eb04da01541a480eb192a33642a591b700461a8401d841502ce51040688269039a2b9c9b1844a99b3325402a834901d6152c8db80230d7e09b401d84152882034413481cd2c8d0156075805502cd201633d827680ab20140758c5d192a1ffc13686530d4219e433984bb00760152402c0eb05ca20149c14ccd827634a2665c03d032a063c3c447799aa61de46f44cc78e5a02e43fc86e903cd0e3e1c78c0e961b13e45864cc3a06a438265ed0f7092a4402655c9cb1873124c4b1465384da4fcc13b447b8ca611ec1e68c3884df00741374ca9838a0df46f9932b1bcd326e3d0879b1411317662e8c9581d609da63bce5d259d317602b801d147300ec03e46498d82180c51c85570c921cdc5ae4c4ba59e4eda0b3c03b02cd31261cb81051a152a6e01b93ca820b041454d4c45972a1a124f4c01d17821a12402c03b031a064c3c4449393d220142558492984b2004b5a4b0186960d0440087658e5e1d92189cb0106262c0a556caad184930f619696f89877180c398879b0d012e365c68d18964b323c2798b14937f26fc5924c398ca6109a618cc23286e30ba592cb2506663332610c653085930761968327062a2cc260cc68b20112ef63fc8766937f0cb41938b4e8ca7194c4df447988f242aa552ccf71ca2333a32bc6530cae26a2534cbbd06f6333a23fc52708fd15ce2b9847e94af0ab416190ce8b8f2a942e38a69199503060608a57181b303419b9584981b5bc46314bfd93fa0d025fac51b13e92fc63ec84af23dd2fae38382ea97d30b1ca744bdd872e1cbc3984bdb8d0a1fe45ca876497272e4cb304bd98ff226525e9c7f90f5928261cb8a0896870ccc18d8b42979f5a7c72e4bc181721b725dfd6c703cd27de4fb8a7497771cbc3464b3b96762a0259ed0bd2926361a59dc1c502462cf4199831b09b62cea5c9d48325ad00fe01f966d00f9288e32c8a2304952e365dd8b8d17252eee2708dfc97731f443e38764976f123c93e4b098ae64d4254acb0918760c7462b4a81952a29e468a832116a525f65408c3880ab008c03e80550b6d215e3fc885686d32f4c60a836917c51d7e3af897c973f17443404b9b8d2e118a135c26b27192e66600862d18050d76143835d0fa2283a5cac6030f421cc43414b6f9b7e31d43168dbc8a97004c9c0407b803201ea03ac67d00e9091e11982468a4b152c2924b4d83aa2d3229ec3750a79276633889d8919f13f4467499d803a2672417c037105d2d9636a87ee965f1fd459743af895a0eba42cc7fd10b12d8601c94a8906f008c41b4b5d8cee19c401185b685db08141764b55803a09b207bc39101ed2d3626f9640967305dc9eb43a98d220ea259ac7ed293d06a63fa81a8965f18bc9ef4b298e72520258fc22d285d1a36abc868c96334b3ca1c4ae7832e06443b74ae58bd6187a544c349236e008c01f8d1b14fa2a2252fca5f0aca3072570ca0b14be303a56cc33915b12b568e891d8958f12242519064927b24f4a624a819a222a02555c327065a2d7a534c333164527ae6c28d630aca35ca2d5ca69155510ee21d95e50b55124e24989eb24392af619b8ba0956f323462c8337161529a653483330672360a555cc5f193e0cdc5874aa58b8e30921c2cd79070a2f8a351d5790d452a8e1988d76953b0cac1948b8693472c644d14a9b8212071a54acc3d16152a065a7831b166929e6199831b167129863ff876686cf0d9c5304a75952a2d7a4fbc9f716290d9eb07837f06ce3142530cbb3173e2e8252fc5670ad637ca527cca118be) (q (ReplayFast.packedGroup 6 0x136c268c4d100d9102655d84ee80db155c204940500da1ffc2ab86c30d361a74548874e8aaf01b401187710aae1fa613784fa8aaf01b42ab87718812582c17e4557882225a452344118ffe008c38087070bd61b0a204c55700da27443ff872f00fe0a1c0118411037a29bc204455784de155a381c4110d85155e2ab870317210e16964838501ae0f92381c01d00da1ffc01184112aa625a43b387290e5620dc381470ba9aa47c43ca91e88e0702d43e28703290e1ac42f4804305c202cc0c98b4a8e07276c56392aa8aaf2e4403687ff0aae01b43ff801d00461044089870317221c2c5bb883702be1bec3b889f70cbe1b8c54089dd13f2156c0ed87e88aaf155c3ab87368e172e44a85806d0e16008c20887ff0e7a29dc8ea81a10eae19342ab89970862182c8eb8fdd2a4246fa5a4c6af14d62d2257ec37d15f92ae61ab8ab892ef5a7c2c3443382a625dc1298432972301b4564c023082259fa4fcc9f915912d2e4d7859a96772cec4894a6fa9f229bc65b4b45813210b2036cb450a2e01b25a2cb4b081a2e4428844db9696101c35f826d122e2d1426d964704d12e46a2b891696ef4e1cb054b658132071a5afc9590f361bec5ae4b4b87d21abc5a4c26d04b2475c8df912f1fba17cc58f42fd85fa31941ba8c32968b245c25c80c092a3369450042fd87060bf20cec3b3033a2542329c01d0ca52d0e62c8e5119112cee97780c694ef136439b44cf899e2d7c1b88b4489e329dc6e584f309e22dda592d1c71fb208cc8694ad9a6d618da56acc85161613b46464ab7956e37fc5a983391aed2afe2c8847c95772aec1998ad895772aec19a8abe8d630b7c35882e6958f010417341c180c21a8a0ddc1c103752ab65568313183d29d656a91be84331c64109814b0432176a39bc06d0e6e29d409396e50a6a5a2a53ac06d0e6e200453a94b304ed29d639b806d1002587436149f794ea2d0c4fb4ab98cb21e3251ccc6f0cd231ca51bc4ed181521568538a388e6f2154036826d019a078c00e826f004616d4b4187370156029c05081910d0a071c2ed85d3122e10345c78a6b0f9a479239bc06d10aa078c96c87c70f925a0c39b80c1122e567c524485580da2154ac4827692f31cc439c83e690ab01b442a87fd0ca601b413b826d0d4221543fe826f004619c433b85b30f3e282447d8917081a22fe5c791d490ab103439b80c1122e09ac74e8a492a923bbc25c4737881a29ac4ab461b84de26e229ac44901691346136841990064fca1c6c3fd1fcd08a6108826c80db186c39b806d09a20a7c114876b0e121a142189387089214d420695bf18da31cc635855b221218d490f422980da134411480770c365c249878520845301b439b861b0e7a13443b5870904525c2498795bf10aa0e34674422984523f7c8f191e52262470c3088a89086254821c6c8bf08320a7c1c68431151209dc8ac910d01ba28da42ac97921c90e36136825908320a7c31a90bb071a2152533c9c5061928e6a2b83df1d86186418646ff84b209b2114ca6704521bfc7df4a378c0244924bcc25524451ede35580d88e6f01b430d8ee70e5e10348ea95bf26e108a6115822920391bfe11a822922ad14d651c85348a43148412a918c8a43148488640d981b209a230dc40d00da4754adf826a89df2ae456883371591136ea2b81bd265e1cdc186440984d209b2036c06d12f101de12f826c80db01b403b8ee70e5a1cbc59d406d80ee1ffc01184d104de10243b587030e1653ec10085eb001e004c773935b18e21cb45fa81230c8a10340dd8ac700da471a204c0771dce1cb461b812280ef134451b8cb900ee107c20496cb122d102603b841f081228dc59284d10f6e245caa48871066a2d2203bccb9146e2c94268935b0e1201dc26d872f2d96567c0e28333099d136e37f8a37150213bc206937080ef32e4268870926b6102459280232c1601dc397827704da084416e959f14920a243e744cf86fa0d945a54077964a28dc204960b197213443818d050e322cec39684cf00ee54ec0838b6505b9102665c8a370dfe2c9426882d308124bac20f8709038a32a4199837d09b62e42204ca37122e134465c8b250402582c38c8d0505a6008c37f935b0e1209b41ad84091d560df40e2861b099e08540818a490f9e09da682c25f1ea933fe0f386fb0e7533f6007967899b727141844cbb84da09dc066826899731dac4bc4b7596ea19a45bc461788ba4b3c30b4c3d84de03feab3952501fe03f44a38cf0917f25c43e888be946f134451b89792e124c3a5cbd4651ac92cc6082829c83030d540c04a4d812602da3dbc15902ae30f43db46ff8dfe25e251bcc37164925e620684f48dff13443b587090dfe2e5c1be8b588dff2cc44bc8669081a1bfa4bccb3126b61dac59284d1081a28dc4bc82012c160b4c1be8371034a0d6c6a04a37a70e5c243b58709293a1a0451b87b719721edc3b587092e1252745264a3785a64b2c1b88a36997305640ab8c3d84623e924bcc97920d12cc6268876b0e1210346d746ff9b5613dc6f746f98dfe16fc37c4b1996324eda592c81b09a21dac3848c3d164a0df45988b02987b32841be8c5e986f475c7ee823321a9083e074820e983b52d48684b69848630bc57f85e718452cce1dc944a966313cc62c4b2b86d23432189cc3d06252c860498b1d84c656aa556cc1d155a) (ReplayFast.packedGroup 6 0x119e1a4846706c518ee42188090c7615a62b48bb6983b34f41734c0d845643f25eecc3717ba40341188fae97bb08d411790fc979351cc81082311f65043e134810f116d2f1e04c8b9a920324042fa8dc49207240cb50875d0eae1cc25ddc5470abe37b2503cc1d127925d61cb8a068b07160c4ba44e389c61d0249ccbc912711bce5e386f2893f136424f4b4d803a1a0a558ce23181928d619f8bba85df13ac177499f866e2d3223cc801133d05160a28478929307cc4a449b183e226c2501c1df140522e63fc88b892d707bc4b5411b83be046a4c9c3e9132526461f489908a9f53dc2a74a078ff628d20cdc1df033525d63978a0691df075c477483583e625d23eec579106918f61f8863c8aef0acc2bb40078bfa001a25bc7dd096d17763fc85dc82ff05fc55841138046044a4f6cbdd13d9332e58e85e8884b1af43bf84252a250b1616285d126ed2f2e6b58d75297235ca09ac93d026a43425e4c33717910f3e1e785408a7b1874203436b870214f41b58bca99730dd41b583831a8d31de0af929898eb4a848e54c71a5d614424c6cccb131a32e25b2c83918e231d42b440d99cba03620bdc65102f650aa55dc7c5016a514c14e45e98bd2079a456cc770f6d13be3d2879f09de1b721a2c8ad0689247648e89af2d510a5e4798cc304663ea2085d42708fa120caa282650215042614c829702124d92040c53d010233022bac7fd0aea5a4a48ec91d16ca5aa22a8c551157633da440c881164d036678996a90d56036400c821e95b31f2456c4b2d965a0ae4b8746e78dce582a649c403081a015c9c940f7abae03dcaec4b2dae1e0b0c86a40f78e8e1d2c93b40bd817a03da513ca27241d2bf657e9352961b334419b8b2c89c32c3464984e116252c3626f8b0c9a1f0e5c17b87309a17521cac5445fa592117c35383e49a0b1c6486346178e32185a06bd2cf2872035a162cf3b02ea0b122ffce2d0bb238fa0cfc5ff033e43b42f890e8872b0e544f289a899bb17cc66e454181a6118a14ac395052905e60bc85409a03366c3168d9c99ff06bc96c46f380461cfc3794cf58ffa4f9a51bd06f211e0fec7ce4a31946e2bda4a7c94f06bd220651882428b4b22042d242178256085a580c34b0a162c0264dce4319ad2efe2d78bbe9897312c2034bc399360d22497cbc10f4a2b622a4c5491b3d212e2408c3f05c911a665c8cfc88bb29f45178348871f212c5e1838e81af117c22e80d72c310b169bb8f3b0bb224ba156c4c1276d0aae1559059058a46ca155c2ab055a424a080c4690266176c080830e8f0756fc3c183f707fa3faa3c1d20f07f24032069c0d30f0533c693b921307f64042149c293274133a654894b514ad33963e5861e952f1f2454b4ce39f823c4a550c47d26e62a84a9946f582ba17f437a4ce1872e099417c8cb899b3141c1a54cb9832a063c0e34ca9a6fa1282298c531038d32169079261092a49da1cec39d0691147e165851e98ff1c6410e8a0897bb2f742ac85451ac131e62ed830e98b71dfcb8b4c1f8c1a234a2ffc19f0bfe17d49174839983e20e462d4c7584662bf257dc9b715fa15a41198afa98e34d4c60f8233176d31be285850707c130fe2c89376918b2314a984bb3a94232922b4d633187d02c605885690ace31fa058cbb30aca2e92041c0830161316e87190ec987f4864248922e983f444cb2890e6976f4a44913849524fd2bf67468fed09223fda55dccf50a8e3382041c08315fa129c55d4afd81062edc912455195fa338c2a28ce486bf0d7c644438f90960e3c2a845498a92365a56dcb6318d601a456d437986f235ca60bc34925c6107a1adcef3284e0d6a058d27b016248ac244928286b70d6c1ac86db29952f76a968d62978715442a68567182d2e4692f9273092a4832506c55914192e1e0eb94b8805330fc5878c9d18be04ec0144ae182ea14ea1b1c36306910a0e5708282969731d464491a316852d26644943718b12c26248920895fb15642a68d0095f720e48718fb7222e08b48604839894e123c8834393872620e251bca371825295e52b95c695b31f443ec87dd11f52476327891c958f520c38c87b69577124490a48e791ce53fa40fd427103e120a548ccd922020b148194a738e32100a19ac33515f523ce81e93a52132125483b4659a00240ec8ff83f5245d17a632c835711e617a2523c013004251a40ff45418de215024fcc0d104d927466ac87d586fa367a358cc792de631d213cc2792c022f7a34dc04b0c222b622abc56917591476322854089f753fc3c5942689b7503c62d44d1a2de45fc8c241b1984630cc1bf8b9c812f025c3ea415f80264b1a036c59b19e1018e03684db02be13440318803004619c433b899509f605b40d8406380da200c26d899f02be155c2688b4904fe1a6c0f0851d0c061814a7b876712d21cbc55693710d623a740b980628a3b01b440184db133e2d24268855702be008c13f86bf047e1a1c3278bdd070a0f7c28e469b93a2180c3b3872f0d3527463438bdd0d35267e39694c682bf136c2688679004601b44018673132a19ec4cf839713a201fc36a81ad106e17ac68685b902be1bec25c8b08933f01b4268867b28de1a6c5a449978ee22bf4578477186f6267a34dc9f706fa0e1c4af8af106422f0a2abc50b08190cae5c38b5306562c9a277c4c719fd136e39b8b4914e6)))) (q (q (ReplayFast.packedGroup 6 0x287e317806f201928363f993e516691f2e1e587cb0fb21414a524a09a9b24b8c1a396e3026526fe0cc80fe928b26fc62a8b070652309a42fc72d12891bde36e8cf48c4317dc42f886110b623fc2e589110cde155e31086f680532774014435f8aae0d7a4f8c0850e6d1f8e32887e285670acc7be49eb94120d221b0c4c106c1275e1fc89d693cf0d2452e829c93af0fac7fe421b85f6086a26dc4db186925365cb866d1299191e6308e51193913462689231240e41e48d091790746191c1a78576939701cc9b48e32915f2f5c5ea94b9115d272605580fe93733f548d783fb233522d63e088b4936f008c5f98bb9106225b24c6d151201e449487f49799ab225de1bd8bee8c2b0f8c28283e688af185422b414d80be05324a6c66b1b11250e010828d2a2524ce00e89c9003a2dd2493c72d17e522be4578bd106ca2f82457c36f06f634ea405c5112b8a145a402c4c513951f5e25d8ab903cd1e1e4a183e68c734cdc31c46f5a8fa25da1f2c6fb07c914deb0a90e089d30a3459c409d813a14dc27446e1ac4240646804695a4de402c91b823d21f50bc66ac8d991b3a366c1788d9281030b6c72180808c7707bc030802a81034e840404627a476403c87f823d24e917b68ec8591a01e08d493a453985be434429c45558c0a3a0229dcbc9150914e665f8c308a6f14dc21645319b1a19ac6cd451f84ce27c2268c4d1245e17dc91644d18bde17c491844b1979a4dd44ab417b82f652721e3c927078d11ee77782690f6e56ea233c5fd101511663e887c718750dae1b580808303026c0c04451a9764d8c12587870a710656228819486f311441bc81d315ad0e4e98282f72d3d0de6228819516b10d9e1b2837d18a10d8e0e9839286bb2554129855486af40ac21c902485f310e421a908485eb02d40cb894c852b2a84671419f93d6279c0cf8d5e83b737e45c495311bcd067e50689ea832b076c4eb418f852a24ca033c26f143d004e00980670ec21034792805480cf00fc00980670ff2063ca6794050e7a0fa420684070a121d6c17c82f504ee201435786770ed21afc4c7877f2e2e06540cf42f9a80a09dc40286770ed21afc4c787810efe3874b8b8afb19890bd6615837518b10656a0287690ef61e046744067807e063c17e818f00ce004c20687630eb6142c28484d9080e533c13b86bf187e09b41a09405004606545b282f505f2010408042f9a65a295a0cac13119c2431a033c18f002610343b1875b0a16142426c840705fa533ca02827704da1da435f81950682533c17c89b700ce2bec2c8848126e6050c187406785ea019c6628e4306f20a449828357177622bc05688b685f3533c58c932d1c860bd45b285910a6611f217accf3164e2b4c67b8c37199d06562a184b1052e0c445488aa4831f09dc009803f080e1034284850b0ec60fa40c78195270e0cfc38c875b053e1cf401186af0cf619dc17a8bd313821f5c3bd877f0bc230fc23d83cd218e067cb7742f58cf6004c19f840d0eb609bc35f8769097a1dec17287c50539065613b8013007e103420385090a161d8c1f4818f270e0a7c39e86af04de1afc0ca82f5187e28040cfc19f10722bf4018863b03f10bd635f826f1096124c5004195802600fc203833f0e32557a0c7c18f0f3e09dc338867713f609b20c7c33f0eb609dc2a1871909b200fc18880230d5e4e1c0cf819504de09b43b48b4304b212c417a818f0a86293c7288f7885eb23cc8238b1f1f51065601f8d04831f1a940c78195006a085a145c6c90de9004e13b86bf0d8209bc009828b16be00fc203428b802609bc36089b8839b09bc47d4013802604ae01f840c802700fc20386bf002619ec011834912ea02d49f185ec802700fc1a5840d080e008c1a4839700260734669828b059604ac1b182f92872018435286ed0326071a145c013039a334c1a4840d080e008c288873907a20f2c260828b0cf20d7441b932d0dc21a543e3938704990a2e1a4873904fe0e5c9c3844d05ca2b8414386c10ed2343c3c641cd966e004c1a48397081a101c01181cd0ce619e44e282f506ba200c28285b908ce06ac0d7828b050e120441b8b7f0df62d543c6826926c614ea1aec3490a220d8c1e8828b106d0bd61a49387109107360098349081a101c17a8367100614142dc81ab035a06bc1ae845905ca120424981cc88b318144bc86870c9e5a521b3c2830a22294c52c89b706cd0bd61cb82fb10921814343864d0ed1004e2248349072e10342038311047e004c9c382f505ca212417b828709a23b5c22c44d1881a136420385110982591c8638b4b1986093c26844598d821afc3b4934f131d0bd61a48397025204ac17a851f0c4e263217ac349072e06540c780350a220f9c76b826d19c222b2009c23f06920e5c20684070026116417b82f50b1e163428285b104da1da4997853088b308fc1cb82e50b1e14142c6952519fa5b5c1f3969f2a2609b496787b705f62efa009c27f072e1034203936f0c0a004c77b86870c9e19342c7858d100614144bc8a1308b12cde0af956695ab37cc697948b1bf125e61cb823f26de181400789790d0d0f3e007801b079d0e861cf83a123e5253e59b8b5089c3138456a4557929e155c6504a5f802e1aa40be4a3b8f923392505c3d50f190a0e1418a0b13d6297c51d40f781ee2cb41214c37827a4f825dbc6a914c1) (ReplayFast.packedGroup 6 0xa41af825f07320ea4a2b81c8848300a428b83a904da1394014835f04be098c26c865f0a225b34a2b8aa9122e50dc1d54097805209b412f809728ae1444136825f012e10f4a2b802d0eee00a407f826302fe0f9c08c8512812f00b4014835f01fe09b413183990752025c0e4c7fd114a1ddc37b93e70fa213bc4da8a83217d05fe23088591cb9025e016855500520d7c0bd90d105be2da2016c0ff284600b40148516805b03fc33e942300520d7c136825f04c605ec32881f1005a025c0bf8ad90a2105fea11839909b21b740bf8309154614e20bfc67d28461364ab0851128ae245c2488b48812f508c304402d8cfa508c32881f106921a64a3886090b6d00a607f817b0ca207c43da80290cfa2f62014c7b501fe1fe439e835f04da097c1318399075213640bd865f0aaa1ddc452955312d22b5c04b8029115a4b3cb488859081e0ee427289cf07d200b45e985430c8e44443f985a91ca2238446084da805b13944be8c41155a0c4c4ee8a8112321fcc6a18735109600b421d868f27b6545c65e402995ae1fe496b80eb2aa613640e4850b080e00a41f3801b02fd00a61c78abf005107262a78240812f05ec07f87b50ca22b5c4b487f92aa62294136825f07320ea426c865f145a4d8ca898021012e55640e481e3115a22ba3dac0ff04da098c1cc89a90f02591a3aad363095e22ba1afd64701d603fc136825f04c60e640bd87810eaa0d7ca1185552c160d241a5878792c20a1c0dc47558ca207c44d4960b0c0a2f62304c31f0a210d7e13680ff0f0203ac12f8263073205ec0f8938706be18244a3835516ee0d241a5830f143206e2304c0eb04da097c304851516ee052c1a4435f93522dda07fc0eb01fe25fc136825f07521d54863835e8eab1864136825f04b203748a6926f241a3e4c805461988921a12120ce9d217d03fe34284490d0a078c218836904da097c0668399075205ec9f38ecd2c8e1f2412080a901fe18642828caa8c3303fc0f885130966174c4a38a0f29960d2448b8a2089430b9c16d449d89821e1a1d4d47f1c1e53cc9f183a9093a1e7c13186dd13fa29c21d4c3a9093b033470794f327c6077c0bd81f10156591c04980a70f021ed425085d317a61d5428a43a99c1e16147408605114a0334a79817b2c8e029c4b3897326ea3fe44a18b390172279a014d60b15520ea40148c8913ba47821d4ce5118820ea454a417b81d6180c32881f1293a30dc24e817b04c62f0a0bdc49d0c06527461b8ee302f512765908603293a30dc3d0879b1d02508ca79865103e225640f388fb1362186439b849d0a2530de0f886030ff219443cd8a5f04d926d63fe8505136925164a289a113fe25f261ac7f914be2f62356c2b50c69192e32586ac986319a46eb4c27984e43f42f990e0984f17d4300920e983f1ff436e85b8983700ec0759672981308d43a5815925892fae8cf922f056641da480c61112012cde975883528ad11ee77787b72c5e11ea572c67915ca20da245d5491dde0c22182cb3703fa0b54137818d03260c143b78736860b0c14136443d828e0c1a182c1fd0252064c0c6802304de0c14245843c8923124463a91ea892312448ee8495238912469508491238110f601181fd05aa09bc0c68193008204a4182802b1136018c13b4305804607f40c9826f031a1a940e38199059e0804049809513120c1498793870b9e17443d8878d100a2b82182c093004607f40c9826f031a1a940e382cf05aa08045f58269261e1734a4892eb060a09dc530843d0a212fae049802303fa1a941338bd6957b2af45d84be1a89a50f4175407b807a03ac042807d04de01ea5ebc27704da1a841344bd5831212a401b812526aa0eda294c1e30a5256e21b8ccb919920dc41be8cc097a3486c918849920f12f263178c58954718145518202955300745548b028eab03a4076848d01d6101c3aa8034977717f437e43ab86f630241d58c1a953f0bec1a44217953e32ea097c217025d2e76967826c972f561c49e8da514d12e5620f91d4970f15646a44117822e555c5ce4117822e5652554cc6118be2e1c62b42ed8fa62aa49ad4097935e025a10dc7d10f920bb410d4b7f8f920bdc0c74b7580de07543fa862f2aca2a825a5d35b2c3a2fd25a1c44915731e9c0b6827f047e192c55c835096730b9c16f8041033257e255cc60313320682484cab9121126663268998802300840088241116d2c1e16481fc90a712b44294afb846611940a992fb00010d0e301961f2afa26ec1a1420f853e390c1078c7695af1cbc5de4aa3aa1a0b8254ec15509460fe409045e587f20fec946425b83ce068412d85e494b3515ca1c95e08cab1364b52841e86570cac32a8a9d154519561218337199d154e1a5865481c7038c2a983788f731f243dc4961869654e41a447e189ea572232ac0c1083e14448ea44378f021eba17cd08905f241d421b906c848b092c12285d70caa0e6417547a992d21ea23a4c0230e911d1e3ec87e113822e54a1e47438e861d2c3a391168ecb0d2c3b283408a9319242a48d988f971f2c52c408d840a02340f78bea8e27146c4b045298a521c4a55ccf810f05209e36580f3104d2a86199839a950b08fc98946c38ece1b0c394872b106d297609e84eb20d5296628283cb261a33fc2314a57866e307a527c1d300d614043f883372c924fc206fc0bf01bd)) (q (ReplayFast.packedGroup 6 0x4b9c446882911b64e1c8d88285043205dc21892e7111a20a446d888711fe222447884ad270e0b5c99d803f05920a7c3c986fd0df2172406386af0c5a18ac7ea86472d6e28e210cc2d7270e49e4218938705ae4cec01f8cf1050a5b6c44182192576094c808918500ee269c7c2915284330b5c93b4177886200fc9c3828505920b5c14f81832672086423386f7236633c494a80f32db6220c42d8253232a4c3c2e785d1196e12c41a6969f02ee120c27746f788ce0a7c1648285043210c48d792e70ddf2224478888d1052220c42d85c488cf0a7c16b82c9050a4e1c01f821908621bbc8088fd5201e1e4c25692e70d96119a377c21908621bbc37b40bd9dea223440b888325760fec308822d0096082c71c8cdd297a02f4039461387f6184a377c1830c8f0a142568ef5111223c444688291106216c9c382c9053e191c8d8825322be564c03b89a701ba1bbc89446f784320b5c9c3818324f2094c8c2959300ee269c06e91530ddf09647c94613845a436a2e2c4ad0c8d1706079893484330b5c90982c923360a140c4938705ae0b2416a8577043248a4916913f088a1dd48fe860f00ee134210cc577043244f4129807722ed08663c9828503d61b2c218829f043217042e2862106de0aca10cc6cb0aee0a140c4938705ae4ce410c84452419086614280f3053e184c37783a304321dd489a46138c8245b403b91348aef4e1c908828503124e1c16b933905920b5414f87930dee489c222920507461904129917701264c3c13685cd0b9e1744967824b069a5a7c5f585771e82216c3099221122247ec32e849d24311bde36580f303121844906844524020e8c32086ef86de20f22e5c2b3069a156a004c1eb075e209c3658009005e1bf47fa8fe91fe623c412986411f8e172c30880771f751a5e5d98c728d1f1c641368bd7158e56b2331c13d1999081e5c28b7b16a6081c5c146478bfa03cc3658e108c13191c25286092445191e8bd82532461182612991728bf7004c289415d88ce05721fac3f5009a272a2cec5f10b3916a64b9894705e90a1616a9387050a42422cec795094e163a2adc9bd261d155e4d288648aab010c9f5454f8cb62f3c65b42858aaa0b5c16a909305920a7c03b854f2086415c4d3930f0d96096483b85cf0ba232dc1a6969f007e3e6c105884d10c20a14a8e80ef090641c22a7c55500ee0b5c16a90930bee0b242a786cb2082269c12c905d007e3e5c10583fb109e2c7c445866b1de9153e2aa807705ae0b5484987930bee0b2414f85572082269c0f4825920ba00fc7cb83fb0a9e2c7a2abc55505ae0b5484987930bee0b2414f81eb0ab600cc406855707f6153c2c7807704de424c0f689a700864c3c049825904c2173c2e88b1f196e412cb4f90472092532c23e83990ba6251c043458f8dfa4f0c495455785ae0b54849829f0ab600cc406855500ee1e4c2fb82c906224c3c82690a50b9e174465b834d2d3e155c309907d0b1e1bf4488891510b6222ca8e94d121322194843458f91e659bc84f4557996e0d3404990930bee163c47988650aae1904843458f83d60e7c2fb86fd1222245441f808b1116198c00289128ab70b5401f8f9c8aaf0e7cb62883c8aab094c16a90528a9f0e7c2fb866b0cc23bd44418889107e23c42ab4539809608b401983fb0e2219ac95844f384a63f1a277d6d9050a1b3494244e1808602da03cc7b300f1136e1609090891b075c506443b814206342ed8946885735145f944278b6e178439887ae81a717ec4588911084d026604c80d30855017602e802a884f19b49334425a49a10d490743ab8afa509a1d4c3a90b1e162428b87f90ee50ea62c787a30f3a39140f343a1925a51e21ccc197100a259a1cbc43112650e1613789be86f317ccae6435f83aa2a821aac7332b9d0c4e075840c85ef09bc246404f8ab6013a131c7d916fd016602c96c0832b0de42d18194848319449e0421987460e82014c01d005107be02080af0393064c1378818837307bc10c419d89c21bba0bfc1ef140505ee2f7819c82171a5c1c240cba616032a080c397021503fe0f78c7e802b0054080409f8cf233e204dc1df143901b6137806c812f1fec5af404f83ae13cc027402d885a2f1c2134029805200b404b84492d45025e01680292d0900b6075802d0052026c33e8096813703fc328802d005205ec0f8949d133a05fc4db809b0f3e1e944f5409b805a02ac016949d02f62a5c0dc809f084a00a44db817f0136258407f899d095e00849c3865f09ca549440f8c17115d06e6014817b293a00b44db817f01fe544c3de834882ff00a439b40ff81fe00a41a0873681ff00b40f880ff0cfa286434c826d29e619440f8826304be299c187834b0ff227f43c095130042167207fc02d0052025e2068783153100b60758e810c0a1a14014817b2c8e1cdc04b834b005a258204bce810c0a00a439b83110d0a591c3c08783081a53cc0bd87f917b61d943968bd30a8600b49ba82cb154e1922016c355037100a60bd865f09b20ea4136826301fe00a40168555012e05fc1a583490f0e13943aa417f84da00a404b803f005a1ddc07f825f04c60e641d4817f03020d2437b82f7073906062038f370c29025e01680ff04da098c06683990752025c12081e302fe04140e480eb0dee21642038181096d0726014851304da098c07f802d0482) (q (ReplayFast.packedGroup 6 0x6142fb8793024a05dc12980b7104e060c083916e830f007458840b783d60a140908499030e0a7c00480bd0d9606143c9812502ee39b401781890086022c129917122ea07ec4b980b5016e023c98785d1128e03b440241fb83d60a140908499053e002405e86cb030a1e4c092817722e239b4021808b03f606f42d441fb830e0a7c1428009024202f436581850f2604940bb8e6d00860e642e881fe83d70a140908499030e0a7c00480bd0d9606143c9812502ee39b404582c905aa041c4ed855b261e00740ef817328fa0a3c11d85cd1512340c066822d12ce0e649be9138830f0a7c1428009024202f436581850f2604940bb8e6d0b8200bc0c4808b270e0b2416b82d5243e061c0ad81eb032218244ed855b0dea4a7411d8f77019a1f4c29441eb820e18220c3c7930bee094c413818722e50496092829f050a02f4004802f024206140c487930bee07ac0fd8f41244106263c985f7095606244134125824206143c980bd0d96022c01f8285053e04941d782530306041caa341fb8242061402180bd01160a14736922703d60acc42d89110cba486498785a90ba206b40de880483d702f41a6834f0ab645da0c2c121001202f49c38285096212b40c282b310c6222c4959274830b02f409086cb00124e1c142829f069a0d3c2ad919307f605dc1b9882e82ef0fec09240c78982031a090c2d7270e49e40c28121050a02f4079808b007e4e1c16b829f0086276c987933919e2174413780b3016a023c0c1825322f605dc54d9191092e0e648c4418585ae484c0218185270e0b5c99c8285017a03cc01f829f03da05dc0f581830142077c0fd819101d209bc67884b52e022a6a0fdc2d724e507ae14f8285017a03cc9c382d7267205dc045810703d6094c8c841eb830a0484021808b261e03b42e6826f1e6e286c9f584c907ce3e242574185a61e07ec2e682d7007e19649c3801d01160b2413784070f9a55d43d885a912e64df49ba855b197505de21c8bd48243048416b921282430a1400480bd01e64e1c16b82d5053e048494790ad02aa0fe499c8c428243002416b85e505ae0a1404580bd00120a7c09084a324d904862fc80f31536310c0c18155020e094c8c7400982ee00fc557817701160a1405e80f3007e4e1c16b829f024206143c98187075e00220c3c183020d06167fb902506ae17e45ea4121807e0b5c8088177011602f401f828505ae0b5414f86cb0bee1e4c0c289110dfa12942568fa91fde39b4090855b261e276c14785cf19f60e620c2c0bd050a216c2e54177a70e057601f900e824b00dc256815c8243041c27940098f2617dc05e808b007e4e1c14282c9053e3fc425582531f8e153c00441078086293207ac5271cb902f616482d7236600fc9c38285053e02f48d8919b01ea17dc8d68439024102f6164919b050a0b2416b803f01ea4e1c14f80bd020e46c207ac0f5235d041e8d986c9095a00dc3c9815c817b02f416482d723660a14256808b007e4e1c8d891af01ea363421a91a90aae469a07ac3fb1fa902f616482d723660a142569387267600dc045829f07d2214c441888d111222c441488f1017a03d4933847525ee4b9205ec2c9270e02f48d840c788fe008477640bd850a0b2416b91b307d200fc206840701160b54429888911e212b401b829f0f263acc5dd873d0d8a02f421a91a92ce2469a05ec29f0f262eec36285c91676094c35791a909822dbc9b99161020e13a4523408b807e4e1c14282c905ae0a7c21880c707d20864045933b2db6222447880bd024a197409091ad02ee46a2090c7931d6600dc25696db111223c45dd86c704a62234414818511b221cc0c481210ae2179c9f68353071105de2068177080d049621886ef2db502f621880c707d24e1c16b808b26760a14b6d888911e2223441488831162216c10c84ad006e00fc164829f0b8a06148de8fd71dd204940c48187237602f4222912b081a101c58c84b309820cec8da412588620fa4b6d888911e22234414888310b6171440384ad006e0ec454e92e501de46e48da8125237607ac1d195d10e7a13442b9851089a312cc26094e323490e8e36286e51d7a4dcc2848c1283d7163c3628ebd090615e460a4125895a0fa41d880ef0f2a1674092856e8117086401f9387050a0b2416b829f011612ac0f593391fea46843ca8189005e209a0f5c21901161e442fb8285095600fc14f818903d6209c0178fea83d70b248cd41258a321b14241408ba41a086427785f1018e00fc9c3828505920b5c16a829f088a103420381eb240e3fd48d083a3005e03cc365817717a2486c2bd913f0aee184409284d10116208a2bdcb190e3212cc174863e83d708643c9844509de10c414282c9053e4b0498785cf196e0d348cd92010c820e8c0f586cb0c420aca277c219018e00fc9c3828505920b5c16a829f2672489c916919f088a1e4c206840704a645dc03b8177227a23cc2bb800888cf0ba438c421985ae0864909417789824c3c13785d108fa4dcc2bd852b020e251c0af40c785ae05dc063921282ef0a14323802f09de119c2f880c702ee10c4164829f0f26466c0f586cb104e12ac906844524020e8c32082530c42172c8b74647818e00fc7f5408b8126022a277c0c709634e1c9084467a41e031e0bb8431050a0b2410c92e7111a20a446d91af05920a1410c81770862) (ReplayFast.packedGroup 6 0x21449e486e10d5611840e28d9d00de2dd411c820503ea07dc3db824326c6294c1a480eb2c15071652b81a989b21404b4187d4833f1c04383867f0e121cdc2948781198904160ef86d7014e0864082802a831727542794169970636640d48d2a8243030c1bd80ab1769045633586b6818b13bc29640c3818632b40628d77065600746ba8b5302d204544388d7303ae0b546ac80ab1abe19ac09086bb179504560b48115199d05a60b48cce818b333c062816987022f8a062cccf018a35cc08ad3e3070635e2062cccf018a02ac6af8115024300746ba866b16a6075c2d18d6f038a04f44778bcb0f82123208ac01d1aea03340558d5f0cd603ac5a981d70b46077c28486bb0e6e35ac1a0869102964f740e3817513d9031600e8d750fe62d4c6ac84dd11c2214462c862f00de0cb40fb8238818704846bb8cad0632072c061954f1ab200746ba81151af219a4062954f1ab200746ba93c9290611ec0148c590c5e49d208ad54f003a35d405c94231abe19ac08a93c908c2520c42c8e5d08f50456aa78d59018b00746ba8d6b279235bc5e483bb003a35d45a986b7120e22641ff806f18b1030e18c81211aee2d4c65681cb003a35d46b981d7033e35ac34894b92a5e348c33488e111be35e4460883313fe34540618bc91ab1030e5a9813b072200746ba8d7303ae52e43348d790d22350c6af84b51ae2198433287f3148228fc2c380ab1ade2f8c9e2940f0e4e03140b49599077e0ef4236883b0316030c08a800c833f2d4c6b981d7039600746ba819f078a357c6a1866b2a5e1f0447188fd13fe345409d843f0d7635bc246cb33290510fe6ac960718b10f16355801d1aea2d4cb4883b9078a35644678c58878b1aacb4883b9096a35c400e8d750fe6072c35d80ab1ade2f8c4b788e113fe2304a078d14833f1aac4b180ab1ae600746ba8d790cd22d4c0eb8d5f033e4d1c46f88a3095e103c21f41cb803a35d45a981cb1ae607140eb84fd1ab21aec2c38d6b1af21a441e280ab17c6158c33493dc878b00746ba86911af22d4c6b981d70e9a357a0e5c4d9024d048639e801d063232b46ba81211ab218ac5a98d5918b201bc55b91d7007e4032090c01d1aea1fb439e8b53024235bc55b8c590c5a590c0e5891f077223f4a418b351ad5048606686bb02421cf462c834902960f140f182b10a0a54f42da81c70ffa1264971838907a60644295802b015216321e2c01d1aea35ac39e83c516a5048639e801d1aea1aec6b58b5318b204841e2c871091a35ca090c0eb0a0a1cda00fd54f07d2007406e8c1115ee2f8c60983370fe2075400f8c070f9628c46058721027a234c0908879105a230448d9407097e590c026802f078a18b4787401f98262f8c57b801d18221a445d3862d003d0ac628294b28553281415482b10fc919266319437193d191e26385128c8b3c9411144b3886206ca111c03f1bca12cc1118231229d12ce60690b6887706d4259426f84de10ea1d4c26f075116a613785a8884f09bc21340b784de02da31fc26f166104be137812e8c7309bc60f463384de2f8212dc26f04b518a61378b428c4b09bc55c462184de2d2a107c26f041d182613789c88be309bc3a443e584de0f922f4c26f0fad147e137851e85eb09bc17a45e584de332a2e5c26f1239172613785e88b8b09bc61f446984de11a22e0c26f125d16861378bbe8b3f09bc55f409784de025a2cec26f12cd166e1378a128b1f09bc66f458b84de3082082c26f0209161e1378cc6813709bc04d458384de195a22cc26f08b115ee13789e88aef09bc5e0457384de2fd22b8c26f188915be13786248abf09bc42b455b84de20822abc26f0ebd153e1378a1682ff09bc0bf452d84de27d2294c26f1375146613789a889e709bc4ad44ef84de226a274c26f131d138e13784e289a709bc4b544d184de251a25dc26f0e2d01d61378074896b09bc3ee403584de00d2259c26f0f1112c6137876e895709bc37d44a584de1da20d0c26f0341126613784d288ff09bc398447584de1c92221c26f0db90ec61378688874b09bc31943a384de16821ccc26f0b3d0e26137859a86e709bc2c5435784de12ea1a9c26f07490bae13782ea84f709bc13d41e784de079a0e3c26f038d0d3613789cc813b0214136825f06a602746ac8c6b16c60ccc7ee8fcd03f6093c7d7409d813a0d321a9c09d069a2b6a1a7c26f13e50d363608085069a3a7433b8671069d027613682650a861b0435f8085004614d404e8b631ab231ac1998d5906fa367c9f18648813b09bc74e878313263bbc30e84c70992110c327809d0c4a079c0e3852d03c2161a1a7ce1d01fd0d3613786c1010a1e0c74e8eef0c3a131c398896319a6145cb4687190b065014b0443438ad2124c9e78cf115fa0fec5848b90867709bc0c686d7032600d2177ccd715a633cc1778cec85cb084c13642d7a2ba31cc633855f18d909f63e8827c85ab4d2431588b485931c1438685b6856709bc1a1428f8da618a2142c029016908ee1f487e684330b9400482e083ff0a7ca02893c83f70024a0241eb8e865b7c86b418987f649d20c2c00903f905de13787a7120504963a29092824327bc714411d9272253c5be4107809600cc2f9861107f618e2079c0f3023902f636994de816f180c4a585eb0341022e2608644801302f409086cb050a0024017808b053e))))) (q (q (q (ReplayFast.packedGroup 6 0x69c3dd85930052073c0ec86af1e3638142fe8f671d4e4e1c3088e7d0072089c0938acf022a317a0eccf6f0cbe00a40e781d90126194478d93c102a2306cb3a96731c5e394c02184ad1cfa3d9c163847283b31f0c2cc81a3034e1eec2c98adf26ae37720e7d47f0052197c3e185990b2a068c0d387bb03b6076422392cf039e2b749ab8dd883b751fc35782591e3638142fe8f671d4e4e1c3088e7d0072089c0938efb007e38bc1fd8b1e83b30a149f18684839f591c3c580290d7a500c29a41c58b32165c02683ef078506a621a841c833f0864173833f0c7d026e067809a82d31a8412c83190e5a1ffcb8a81e727e65a744cc4161955a0c2c060410581d6041209fc493003d0416011801d062202ac05380a1020a04fc2ed86a300fe1f6465d8b3d134200a43358be4827f04140558161270e2f9409f866b12f90586082947a828b33ac673866d1a11041605581df004605140b0810500c200741888e9d17ba4e1c2ad87cd0b21041605080a701d205fc37687cf0c3a13440828e9d02860c520b0c3112a522f720a2c0e9028a028429e817e828b0184203413f803a2d6c00e833306362cfa09cc42524e904de4fc81c6824f1d1471e82a082431f4cb6392c8822b0764b1440e586b20dc2065d19901960fdc4eb40cb81960fcc1f88ff281970e348fd40c384b2007a037c6770ce2157a00fc0c3003e2c2c0378c8906fa323c1ba837b06ca30ac5d38c4d0f02514c01489710bce3232037c0c3003e0df41bd8c8f27c62e9a00fc0c3063201bc08a801f019603941be8df281cb030c08a80cb01ca21f4472831900de007c09387f501d604e42d640e58fea0d7c16a40cb819601bc07580e50a121032072c0e5027e045433581450cbe030c18c80cb026e03ac0909437126213642a1819f085504fe18c80c300de045400f813f06f6303a072c0c3022a0c64037801f024e032c09b95cb10fa21d409f87f90e7a1e3c07583e9201205a434580cf095e0f3c23183cd01ca167c0b081450846005c279867d201e498c93c921100660a2a0b0c4af081e1fe4218826d115a0e3c2b989310f021de2072c0cf08c60f341e787f901d61dfc28d857301ca542c0048340827f032c3fc80c3063201bc08a801f024e03ac0ef80ab028a19ac0b08137201205a434580cf079e118cb31834d079a3c2c09f826c826f0c441938a79066604dc5934169824e1fd4ae5900910fa1a444728dcf1ba65b4c5bd41618ff2142439686e90e6e079c1888c18828b032c18c80c300de045400f80eb1b7632c45b68333286e1364468819f124d04fe0bf88ac8197030c55b801d063201bc08a801f024e032c43d88fd10f2246c3c780eb027e18b40a2816109b21cdc1a49497040e13fc59a8dd282c3030c00e806f022a0c6400f8ab7024e032c09f862d0c1905163168ab7024e1fd45c58511136628ac39b87c10e421c7438f834b0d6a2a2c546829f0cca19848fc413f81862adc18c806f022a007c6f880eb286e04e626c840c803f007caa78ab701d6078c00e82370d0a03a4136813912c60284053813f0c5a47b41a4834b001229f40e386ed0422255209fc37d1bf104e6335946a822b007406181390229007e9f1837b003d045600e8cb501862e1419980eb063237bca1b84d928422e34396813f022a37da09fc01d10ce04fc6de80ab182104560cf8bf280df0074061811500de2e146f78d9b066623b2037c0c3022a049c0378311064e29e46ff8333164e0b5409bc72f2b420d945a3412783ba07545c1406f822a030cae5887d10f623f40378b8316362d8c1bb86ab2c0e19ac5b68421095e02ac5c0840f08a62bda037c01d0186572c43d88fd022a0c640378caf1b32049c1788d93286e1a4426c81bb1c1a1cb46cf895317e600fc0cf41279b32572c43e88e50d560df46cf81271b1a4d1c42e94370a8615846cb84d91b5a06ec5f78175028a4fa409b872d0ff211d2093c0ab12ed01be06195cb10f623f443e88e510f2246c428882d022a01bc3178b750d662cbc52e8239040a32cc6e98de103ea07dc3db80cd19ee00a40b08df3024e00fc6f241618f6e0f5c96793630cb6294c3c081690bba37c2093c62f0cd2409a08ac0c3063209b408a8333070104560938161039e1fd400e95cb10f623f41bb81c5022a364c34881db28464f246cf86e10cd257ca08ad5cb10f623f4597862f035204546da41a98c5e572c43d88fd165e0ddc43c891b0fea508c61893c9121e37543e081a90ea50dde5b18b2f16f50716ae5887b11fa21e441687f5003a07146c981db284608de055896283b71a4429886b8838b2cbc52e8dce82c3007409cc37d06f637dc9f18c10824f0074355846129060ee40938b851b36075403781391bc64f243708df51b621fc496e839b1a5a21e439c814b10a208dc10287b7141e4d8a09cc1d5027a2974275882b105a22f443c94b1097d049ea4183b90d5611840e2847b0052024c9b1865b070207544698879105a230409c8801024e0584ab68f1f085905865f78a5d181504e600e86e1171e144cb41928b0cd2076a093c1d503c6200409385b909b20ddc09c8d9519ae04f4a0784bf1a3e1c6c26686990b4104e60378a5d02c233cc09c84cd0cc50e061c081ca838b07140e7c1d5039e2bdc1c0d3e305ab0df45c441c5a9060f6406681c50136072e1bd8af6838b1fd400e839b10f2) (ReplayFast.packedGroup 6 0x86402dcc3d014a1b5a026d3870d7e1ffc00e80b50e821f140268311002606cc02d857312f62ee426c807b0b9a08fc30e84e927c64eb474e8a6510ee2d9404e407b809a00743a0805b04da38140d98013016a00149c3821f13b20cfc4c4960906d9016e00e87c5000a1afc02d826d0432010495588b680b7016c02681b3003a001435f87ff04da01c44ec80130e820d04aa2823b2c4901c63e8801d0f8a02d42e6823f09d212f4b2388b704d201040db405b809a06cc00e8013062202d49c386bf094a1464394872b2dca1e0c5ae90c705ad013600e87410d7e1ffc02d40058d7e1ffc00e80050e82013402dc9690ae606cc031404d803a00143e287410d7e1ffc1ab9387002606cc02685ff031e0a6c1318393097a09b4456823f07c63a74b12404d8d7e1ffc1ab801d067e09b414e804d097a1cac4ec404d867e0b2c009823f1c7e0134396875b04762ad44e8404d8b921a3c005ce9d218e2a4a002c6bf0ffe0d5c9c3801d00461124223867b0ce61b0c33c88370d521294002833f04da17249a5800b015a0294015828d021a282a005c2cb067e0d5c0af87ef103e30e2002c67b05b6007401186730cf21aa425287ff144a1afc361801306ae20dc33d8447089202b4a3780a506820bcc30f850f09820f741ea802b05224d42001c0051e66016c064807b1cfa3d9c77d8f1b07f601c40018f57091e002a001c04d1eba3c6c00180bd0116394c07784a91e8d01c67b3805b009a3d7478d83fb019239f42fa807b1df601945ee800300e23d5c26080bd0116120472980ef078e054c57d863525be037421881830e7d01c60388e53046e0a8c4f1951501f501ee78d805b019201340018f5d1cfa3d9c3b0823307f6032c72980711eae1b4c26084811dba0abc31a8da1086212a47b080c706a23d2403d8f6c8197016c7b383fb019239f40268f5d000602f400588c71eae123c7b0405b80b638ba064d529000502463279673088e2d32038c4972cba24aa026c0710122013478d84a3006e165c2c980c907f2055428188cd11120ed42fc8f91270e3a42064c09100b63902038c05b1c5e013478d84a307f20554038409180b6013404881551c5d02460268f1b094600dc2cb859307ee232c0ec405b98ba016a026c04d1e35016e0028f32809b0134729804100b602440c988c280b7008c0818041000a023c015805b1e65024600186d326ee032406581b5012207ba065c0030da64ddc0648305000a071c0a484cb05ee39cc1278ec08193040c02088c3004606340c987cf019205240e3407b925222740d4404d809a394a038c5970b26232c5b0404d9ece01ec71783f70be6000c2cb8593006601341da8883111222c4466850302b2002c10080030b2a165c7418e6b08e20b640778e08801717cc01983b5110a202444188b10f8616540d181a70f76165c1198f5708e211bc00585c3050218dc12a9356809b12247ab40058006165c1dc8005009a3c6c03880cb022a201c44181271ee638d47bd80d3125618f472b823304023a0a093c071009a0ee40658115100e220c78d80031eba3d9c71780d30be600cc4958c091ca6126c77d810314f63d82069c0711e36128c0e481cf1c8101c67b38f1b01a60fac0388005000617cc093880711ea3d5c72981571df63b446778ea682af0b64a6d40d3809a3d72038c04d1eba3c6c00185990b2e164c1f584a3039e071474880711e1a055c28181db01a5071678d84a3039e0fac5b08883100e07dc20a8eb0809b00140018f1b1eae01342e786030c0e3db47b38e7d07da049c4498807113e220c0d48f091e9210e44328f60809b3c6c0f1804d1c5e081c40388831e3612cc113404d9ece3c6c0e2880711ea220c44b8817009a0fbc01980051eae1f0c0d181a70f763bd411c8073090e0de211cc003046608d473e828f1df5081e1038f1a844f3c249878e7c800b3c6c002848f092e08e411380fa8473394c11bc0031dba3d84169958c800b00144418807040d00162ca8597044e596c238846f000a16fc1da83ed07de390403d8e52844f22cc4488207824e3d9a08ad509022a39020edc5bd0782232207dc6cd01f611da0ecc3f70be60ed20e7c3ed03b2104a0e4c5970b2605541f98895022b16642cb965681eb014c02881c881a716642cb859307d6140c46488cd100e22240ed40039ede089c00180d31eae3c6c25681ce81a7125478d40039e36089c7b781151eda17dc2ca80031cfa00e40698f5701ea0edc441888f03523d24222820681eb034c7ab8431086a3d2407a82511d91034e01c966b2cca0b0c0694003844e04547b68f6f0b2a010c11b82851eae59ac11c80031ca659547a442859c5e00cc2fb828505160edc441888f035215547a4428b808610d41454285830606647298793075e3b7436f810d07563af4b678dc1086a3d2211bc04303da089c7b781151eda08dc72982391eae0a140c1819703220d4c3c983af1dba0434015809304a63b22142c043050a4b9c441888f03520a2e9f58f48850b10c421a8f4901d61bca11cd66b1162244432e42279ede04547b685f71ec2089c78d84390ada236444483b711764b9c0198e7d1ca638bc11bc0eb0609089e7b784a71e35081e2938db883ef16642cb83c883c70fb47b341db88360f0a0ecd2f52a11073e4758e52824f0fb4a844115822a4e1c73e4115822a093c76441159ede)) (q (ReplayFast.packedGroup 6 0x1bc5f6806b09b2141c5fd813d01be2fdc34f812310024c4c00d87572d3a049e23f8686803701bc4008af5003a2b0c0e98bed00d613642838bfb027a037c5fb869f17f2048c4c581270036021411d401b801e006c67e85410b36540c7d44127803a2b0c0e98bed00d6136409e80df150a2fda091caf5003a2b0c0378bed00d6074c400898b024613642838bf917f604f406f8bf70d3e4c4c338867709e61aa422184a5219a316c3cd83db0685048e0378bed15ea2fe427b898b02461a7c34e89088247235c3388677117101be136850b13161a8420c806f0832262c091850b047e05a470d41239d2a06bc285801d2d025a543278013129504566018bff18022e9413b8bdf0fea2bd41af8879105a0ccc0ea954f17da29749e48bfa821f0c746128bc4821b075460183372b9621e448d8bf90dd613e43a88ba482170d7c5ef410995ea0ce45d240fb98463944617405180a2014c23440ef8032070206bc2111469034e63c834081971f4439683e4819310e487d40c58982250205bc093288102763fc804d27590086166834b059a1b5438387590ff207cc01082f304da016c066851b04d21e04ade824480430a6408480210bc9025e36a80970e1a027497f829b016e16143e240b78b9e3c2c01080b708961f1205bc42d0b0a50f420b8276813b05cca2980970e1a013436a896127c6154c13b826d04be018ca2b854b0531025e13b87fb009a4f8c04b944d114e10dca3b972f036e0274a7894ff276a0b3401085e50a962f5c39b87191c25027604b82770ff610dca3b972f0daa07cca268427009a1c5416682e50619025e36a81f304ee17ac3fd804d0f3a065c771871503ce025c1818289060216741c4806300a200ec0154097832e06442c287fb018a018c01d92ab157501ee3cd87a1005a079c252860300f655ca016c02d0d9e008c026809703260634020809d01d21344055826f0be21ddc39d40978fb2180c01680971d021e6c3d0804d016e031e65d805504d902de04e87a70336006c301802d012e3a04a2986cf0fb20134987826d1976084414e82dd0e2902760168276812f00b403dc0ab04ed00b636787d90046180c338809715b2008c338867b003a180c3cd87a10f4e01343cc840300f62e3c016407b80465324b5d8295035e2e6a016c02d25524922026c707009a1e6c011807b0ce21aa4252407b809a008c3cd87a70e021c1c38487f927c601ec29481e704b6254c395883113625a24a2994c92552027412b80b6813b031c065809d1e320322065c09d1e3233142449187049e4412064d0e7049e45d205bc0b7018f34fc2a840b7a212093c8c5409d893e331203dc04d0e021c1c02d8271015655ca02dc259063219fa026c7010e0e1c243fc8023009a1e04a29805b04b619fcabb405b8ff2013421b858528a61e0404992f3163a14a439b404d80b6064c0208709009a09dc07483b080b702dc20a809d00f6016c01187010e0e1fe413687370cfe1d5c0f382eb0f3a4d2c0cd40b780f6008c3808707013a0074136867f19750276026827680f7016c01187010e0e1c243fc94e7196e024c33f85d70efa096c31987370b0a4bca036c5510281016e3b087590ff2008c38087070e12016c101806d0cfe29bc290406d8e121c1c101805b0ec2539c290405b80461c1c38493e300b601b43e985e104da00fc1a0821302461d6438387090ff2080c537835c80db008c3808707145214a202dc7610eb21fe498c80230e021c1c38483412a76052c59492e30cfe509c0f38e1d061d000e001836280ab147c1a4404d882200160118005009a015438086710f3602da02ac04d000a180c00e802300aa3b9c9ad894b2c3a1ca4395872d0c9e19cc05a87c500b61214036807b2cc6042c979840c80f75b9470d890903764922036c04d00aa3b9c3968729003a008c4a586730f8a00149ad864f016a016c24296e51c8d016e0ba851c80ab013400e80230ffe00143ab847f00aa02dc3018687106e2d5403680630426016a036c085082a0bb202dc0050c061ffc3ab847f0d0e0154026883700c618742038e9d152600143ff875708fe180c3438055106e0134031861d1d3a101c0118b55042a34343148063270e00740119371013a016c29d8b25095226ac83382331f31015600287570da21292026c005009a1ffc3ac847f0ec2180c01187010bd6157a026d3870ffe00143b0875908fe180c34384490b66111c00e8013004612ec2ab805505b21e0c0268e050eea02740369287135a01ec1198a9280f73fbc80d84a91f4101b63c181bb093e13541ad972f1799013602690c7160901368a58a92800b1ffc00e80230d7e4e1c0268449088e19ec33986c30cf2004c35484a500f6001441b89e50de21b6cb23801d0ffe1b0c042831104da2f5c96781af2b5a50b474e8a9316ca1522002c07b003a008c02686730cf21aa425286bf0ffe1b0c0098a25088e001430f826d259e031c9e383e118de1324aa281e500da08641a040c78c3e4e1c05680a518f20d0419d8a23021e0d8423d407b803a1afc3ff804d0d86004c0428447000a1dd406b8e9d003a004c33980230ffe19e404286a9094a19ec22493870d7e09b413280c7106e4df436d839901924f1c03d8131041e2c8c24982ee819300740528a9303de2d941268c9a818f09b470280230ce619e435484a5269a08541a0807b8046) (q (ReplayFast.packedGroup 6 0x51f400e80970db1066e1bd801a81eb0df45bc40b7953e15c201dc03b016e03d40b54195812233d20c7c70714bd060e3fc883103cd060609881df076105e63ab875d00cd030e061826c82df14bc2c58b45135e071a0b6c3e30a120f9a06dc72f0d45032e350869f01b502363fc8eef01960234aa9416b80464e24049818d03262524015898304c209ea0b4d2ab0a41057e233833c82b3178c2ea8682824b4f8c636407586e601d2071c79b01c50426009801d0c121a12048c7a50f4e029c03580910afe139a048c10901221e9c0568577017200740388029122e1cac13680cd04d23cdc10f41098212110c053806b003a055cb554109814e007404880710f4e150c345874f2ae602e4302832f0262237449e8243161a1fb4220832a814f01ac053809100461e9c08486750cfa2f6428885c1015904260758407003a00a43cf80a71a1602440388109098e15dc1b54109803a02440388a5b1e6e1e7c05387a50f4e14443a78bbd17e21c4c327852f09a1029e07583e9003a024403880dd0f4a1e9c2bf954f0aea0ac405385d10c0a11f4ace8b3903fe0cac1218fa911e6330c57d8124814f15fc075801d012201c40118b4d0bae177c3278a55030102460af8277014e1e9c3d280910cea008c33e89950b0a15fc0af879f01d60c4c203851107a20f2c2e081cd0c9604c412c816b003d029e3d387a5012219d4011867d132a15fc3f040918122057c035827681231e943d3809127c6139c048802302d205643cc80a7014204220acc09102d2077c2be87a50f4e1d3c5de8ad72aa6172c25780eb032212dc203409182b2057c45287a50f4e02d452d80eb01224dccaa98505101502463d380b502b2296cab381ff01d63cdc26c815f0eee36940488575038629a420380b908c21852048ca5b2ace07fc79b80230a8616245528b390c0a010c048817882b31e943d384e702be22940ac87a70aea25e452d8483049105ae4058da482d309dc0afc01d0a6a057c338867700461e7c2528ad90fd21e620afc15f021a4754338867700461e7c2528ad90fd2107a0afc6710cee008c3cf84a515b21fa445f86710cee008c3cf84a515b21fa400e853527c614320acc3e902b24f8c3d3857f0f4a1e7c8e68a6b02be12aca8295031f0216c4263863908fe1a7c22d868317ce18145cb415982b2057eaf591d482b35a3c1f487a7177a4734b7d8a6a82af1a14397857115ad02460218090829310b4b63853308a22d020a3c0eb096102b605680c0824f1b04093414197ba2da209ec6b10247468c6508565191104565fe834a821b0c4c011840d1e4a04542dd88030d7e078401f8403021a015c9ca8a730c3a18844ba861b0941043613681150b7606ac35f8803062610348db81af04d2544c217803f004619444a581e12cb23c942018c93024604f441b816d021904f62e68c1d05b5048e4358b5c822b0c4c13b411391ce0862087c3671f150436173827702d6030483191d523ae43545f491da8213174c2d440e38f42079a070c04104f618ea068c0e10622034498080630602030412b8a6081a3038414482d1059e0c440168043261e09b49b785cf0d42034465b826915ce0c0417f82110d1a29842ce80a5012a268417c8433099d038618880df803a0c140fe952905c10366b888b15066e319205dc5b90a1d00b6188802d009a01c408980ad95ae2ab2038c02d062201345de872b0ed613643a7896915ae01c43fc93e304da251413b8aad150204144b88c4113ba4eb432f802901b22e1c65d86170d222a52038c0710cfa19d4016804d0622008c5ec40718b0a00b402687f906221ea2016c311122e01c40608585015a00b403780a50d1901c603893e3062215f448b86550a86037c0ca84090b56169c471881d01c6038405d80650e6e14440a5859c80e3030406f8023122e0c44016826d04ee1fec35081e70ef601c43d880970e1a0c24109842680e300b43fd86a103ce25d41098070805b51340168a9681bf030448b8311021201ec08680df0aee0c04170950d05bd037e01181df02de2a5c06f410d803a042405c802919750426011891706220424085c191014e02842ed84d08213008c0ef816f289a037e06f830d04521f3a06fc023028e1f3a037c00f003208a435140698ff61dfc9d69319005a079a00dc01b01be042400e8ac315ea074c0378bfb09da2e940349407105a21e44908bde821301bc5fd801b0212300406f801b00de2fec390873d174a2e64515892310fe2f7c06f88d315e9042626f8bf881bf042400d406f80362f7c0378bed15ea037c00e8a4f1585037e00d806f17da30045ef8af5066e037c5e2873902961cf45d28b75040a283c13c40df80de2bd400d872317da140419280df180218ac515892310fe234c5ef40df8036037c3f88bde81bf006c00e8ac31e8a18c45d2406f803601bc5ff8bdf0bce2bd2037c7cb00de2b0c5fb80bf17be006c57a83370fe24fc40378af5158601a45d2406f8036007460087ed15ea01bc5ff93ed11d221fc0858ba480df2bd400e8c0100361cf42829683180a04345ef406b81d61cda00dcbdf00d62bd400d943706662e92035d6030037300c5ff8115003a2b0c0378bed01be2fdc57a806b017e006c0918c0517be2bd43f593f10622043a06fc01b00de2fb4400898b0b7606bcb4a93130c9e252c01f8782803700745618af503a6) (ReplayFast.packedGroup 6 0x1dfc0ba8f0b00d2077c13680cd038e01440268bd280a32c3c62f804f1036267c64884c50296014204cc08f024602642a180d4813310c409e808f0a86026405280af0aca030a057c01d0d2e3b4c282819c8133150c04781df01320c8c02740a5811e077c2a183228133007439e80990aca007c6458b0b18b22adc349866729b9026600e8c8f194a2c5463284f914ad023e218808301622e9c2b58c8e8107020c2b3837b18b1020e0418543175a2e9c2a68bab011e58e404c813115d2045c5d39581174502663848574811f2e9c0418bad0ffa150c027808f174616cc57485051752267c5d0408f81062eb45d3854d17562ba442c8ac1009e293c5d0408388621cd202cc2ab160e2a42028c9170692475200ac015014a023c0208ec50176008c0c6819300b217342eb872b267a289402880990712020c19d861d01a5020e2ec9377032606340a396e7004606642058a3b0f0613bc04181bb0dae24dc66b4099837a03f41d8833f025e05342778a3a80a31cac0c681930082014202cc0bb014a023c0c6819300820164396805184ee008c02883a480b3063402080a5017600540cc81650326008c04c80ab014209b412c80cd003e09ec0e3826f015e053445b8b93058a020a00ac193014a010416c804d2d7a1d641d8834100b20052052c34b004606340208129013202ac05087cf14fa138a04cc277011f02ec020808f141202ec047809905b2148a04cc0230326341c0a583890675023e0c98041011e0ec409980cb013259fc047834a813300141a5408f803a06340c980bb00460b6409480a501a2004c047833b006a08841f0408fadce001420f802303320104047864f089a02649a0408f858a023c92440d1adce034475b841e81a30074182804102d1029609482d9031a064c0208ec50176008c05286d709de008c06880050ce619e422e40d180463adc53e81368177066406880bb01be334c28887630ca5037e06f8277004606340c980a101d60d2c36b833b069213bcadb40df84ee03a413b8023014203ac0cc876301a2064c0208181067616e447b40bb81a206640c980df02061d8c3b081ab002602ea0d5c0230332063402080ab00521a143bb826f09a22704a488cba8207037c289851100264f8c70740df803a00142fd40d181a2037c028826d0206145c3b18277000a4fca081c0230082037c2e98051012606aa06fc18d032601040e380df020627e20d5d2bf002601e206fc041031a13440c98389038e034401180df10be135c28b801303561a9454782708357037cb6e84d681bf01040c68ec503260e24011833b038e037caa2834081bf0994a1c40d18082141c76283450332034405080d599a609da068c023031a064c02085d30dae071c26884e301aa58aa059c74b009d023e1628ae0810f00740fe80df010e4e1c02180b3011e4aac3a083052a524c3c5eb87b10432173410f82ff05e9021e9c3801d0086037c059808f012a4aac3a081fd0012021cb0d9487261e2f5c2e6821f01a229d452540df83fa00240da81ab01bd06d601187ff000a1c0a0d5c0870cf61614a9487b081bf09b498785d10b9a007418281fd2a5208649c38087014a51bc0048043151e586c06f806300ee521c0d38ea30539069e037868c81bf002402181a700ca4e1ca948043060a4be406a806f0b3a245c83189c70e162b545c440af84ca13bc269408780860074057808f278e260404381fd0012037c987826d270e2f5c2e686a1043e11ac20c81e4831f1fe40c740758f4201d20d3c1ad087505fe3e3827c820f08b408341678066184a028c1ad00a101c600e807081df003c07740cb803a032a097c12f076103de3b580f680bf017c0dc407d814205fa029c287091501460de85f0807b069c6778645173e32540d381b519de059c79286bf04da00f4075854b116e19448db824b00fa014420087db0d82008c01f80530eda1b0c3f485c5035304f45c88a0080a703ac01e807d00a633bc01f804f035606a20dac0eb007a01f40288cd3270506ae0608917050e0c1a0d4c03d00fa01442a5803f00ca136413981a90a22552424882df098617220d3cb9f01d6059c7928c9500ca00fc35f86c1080209b43ed81a70a96008c17381ab0eda25a428d87e90b362ab44a841ab85ce013c060893d18522b1461187f1080906a65668c59191232043f894d6834f105432241a3854e0afc816419ba12646cc15282a882cf32540cd801d02cd066e00e8023082a180c33d8673010a1b0435f840106e62b9441b86a9150d025e1188dc508c901ae1b99688809f013c64f806b17624f8c49f404f809e2ec4035c37b18c5013e04b8ca3009e318c035819a812f1abc631809703370df465340978b46068a035cc6303ba1fdc2d181a700d62b4413b81a90b5a0d944718c4f103a025ca29819b1cba1f8ca368c828353168c0358ad1034e326463187f709b21cdc03292b70a8a3232035c01d00e2192426c806a834f168c034801d034701c440d864880d309b413b86a100d1013e1888c63261621f4472801d15a2168c40d8c8d1626075c02792a5194e328c3fd85a70ab2151463e8c990cf64c620cdc67b0ff6586c3d7858506f62ec207acca718c60dfc5d8401b969e03d45a7819b27c62dcc016801b09e250dc5a7401b80364f8c026802d16e61fe45b68b4f275a2dc42a289308037006c1bd8b4e812f)))) (q (q (ReplayFast.packedGroup 6 0x1ec01f93e304fe200c78f800b0692144c1ce873914a6343c3c684a48017020403d8023007e01649f18cd30c4a004c4018f1f047e07ec0f0803d0eb60cfc023847f02de2e741ef800a810301ec01f805927c6004c4018f1f047e078466c834b013a2e741ef80512c4901ee01f800f016900fe2248059285a06bc0d686790ce619ec401800f00461afc03d8bd72c8e00fc4e29305010100fe03d86bf00b209b4009942d035e003c5eb96470022200c01f965903f651bc33c86730cf6008c1a483410e7a27ec05b8761072a0a7c3c5859f1446182c67e896315fa20e41a182470ad102064e285e9145d01ee22380592cb2200c35f805504da51bc0098775000a0d2433d809f0f0a292202ec00f04ed0166007827703f6017402c803f218d016600981fb00ba0164040806500f6001427a408180ee07ec0078013010a2c5a02ac1e70a32015410d407b9aae49a202ec059000a0c4401f812b14c61e0c5324059800a004c28b4019802a04c2007c05d003a02e400784430c31003e00e8029017232ec02e805912f6003c00c898480bb007401480b9197601741a481fb00b20bec03d8c3d02c501ee00e80e31155017602c801d0052005c05c8cbb007e020402e8bd30d0a26444ab405d803a02e40408029197601ec19f805903f600741368259003e02bcb118777005230f402e40af843e33f410c84fb0925020622c852880f7007401480b919760d0417d807b01c62caa03dc07b03f6007401480b919760d041798059010101ee02c813080db0dac3c082da80b302ac0ef801704da033400e8029017232ec3bb937d038e05c40ba96a90d0a514c9f1807b114a07ec1888775002a01440578059033e01b205cc023003a030c05586850e8e02e40858340818707ec1368267007e431c34581fb007e00a41889609003a026400b865f18a650645d140bb8f36063a05bc5072d1502c630382d12639029e578833515d10296a2b80a5061a143c28981ad0645029639785128143005c722409da8de025421685830b75026613b8c611916026464e809d0141026604c80a186f62eba04cc0a100e20262050c0a1009a157463d80ab175d028622a8186813b4f8c04cc37d1949019e0ea88c5124101461f48a3d010a3a72012d48304d9004e00b8012804308c402740178042112400e805101321f443e3806701d6005c39b809d115600849f3880b00490266075801d00a228541b48021080e028404c8447015254cc1e9853e8133028407580210132101c30280170e6e014400e809d11560da4b378024813303ac00b8737003a014450a83692c461a0432780a5270e0262052c0eb080e0284062953281431124010409981d60084203801d00a255f4340864f095e005c39b809d11560da4b11849d0892009607580ab0132007c12c86e700490276028801701d6007439b809d0c0605e204ed3870042005c05580eb080e1cdc2848051088e02a458c8919026a582c0d8405180a2008c3fc80210cea19f400b801d10622f640c5845902fa09b2028c05101560082028c01701d61cdc00b80a719ea144426c84e5004219d433e865f004601444e096cd013a028408c83d10b6e178405283550262124c19540a5803a04744d194b91275027604e80510046005c0538cf50a22008433a867d0052515c050811907a2387424885b7003e0a4c1aa825914b10286075880a813b005c0538cf501d6202c00b80a700a2270401481190922007c12c950f003a32ea028c017014e33d401086750cfa008c014801d08b21e84052871526b20daa010c021003a03ac2068177080e180c22c86850ae255cc0d08cf51421008600b801d0d0a029c0ac80210ff22a5c3b3402180424e1c00e8685002e02e417380512b390086a02801d0d0a005c0538cf5114a03ac0148141140e24f4a298130802f02742248021013a19d433e9423004603ac00b8029003a270418984070142060c08a8349101614441aa83d10b6d028670e8cba813b00840508029002e027405880b713fe07ec057809d2b3902de580834b17a6342c1b540b1813a00843c0836b004202844ff809d002e07ec014959d015d02860108029068202e4075801d080e1c6465d409d802e008413680cd003a02ac452802928a6077c9f181fb0622028400a80af0ff2067c04e87650b1e1364721855101f502be00e80ae81430054010801703f600a400e80a1015f058c10b40a181d6005c010826d04b2007c066801d01562294014945303be07ec0cf809d0682040414b4021803a1a1405580a100421bfc00e810906d2005c075840d080e59bc09f40a1803a1862010c02910d9005e050879b0f4e1e840758029003a008420584ab002e1d1c29480c6802f008c33a801705920d2a010c0a100461e9c67a879b0f42180c3b08021015e19d4052834a815f007405b40218ec202843d38cf50f361e84014801d00421d1c06340218ec2008c010879b0f42180c33a80a5068e1a6451740a58172073428840a18c06007401180a12c460da42ab870e814300741594099987a124a047ca9701221ee2034c069080501d6154819b057a068a034c03d080d019e302806680bb09b412c801d017232ec03a8849022604fa028c26d032601040c68277019a00a405084d104f6017465d404d811e02649f1804d1912151c64380c300d10136047809927c6150c2ac854d192e) (ReplayFast.packedGroup 6 0x2640758077218d012601e801d002a026201ed387030a007404c80eb261e173c00885ed11aa094c040403780da0b6a017c0dd131900560758bdc8027032cb814003810e000c009927504aa43f2001c00304aa00ba001c087000640cc00690d50082004c547801d002a01e4590816b00de59fc65f4015810e000c819800d21aa004c56480790082004c547801d02d601bc48b400d802a30f2001c08700ae00140018431001a016c7d7400d803a4cfc0cb8191028d000e00e8087002606cc3a0800301ce01e2001c0871f5e001401b839f0092004c01e86af216e431c0f4804b0e2203e458f96770d36059c09d8259000623e429b966101e2003404490c280b7004c04386af02ce027c85b40578092021c87d8005095200dc009803d076a221c47f802f01921e5c0098049005e021c01e86af0cde05ec320864321e6430c450805a8093021ca95805107d259a2017c087002643fc0028013151e00bc188823100923b9c059926a809307d4017806906220194031805708020122032c1f5005e0194034402f83ea004c8ec806b015e00ba035c3fb02b900be009858122a200e4357899b120210c414f81b30032403c017909080d3004c91d860f21fe014401c803d003a1abc118809712ba42442188041255601e2032c0132d1a01e2017c01300ca00ec01786af0582240201ec5f5016d009e0538a7f157900965e6802d1485004e01380130049009e01380130806007406a8027807a009c0098050804f002c013808717b9009e005873709b2004c203801d00f6009c33d8a92804f31a405f80230016319c0268a9318a61fa402787f10b4a049485f4013801601a40358075002610040318027047e018430a80d313861afc36084e90c0a2f744b2810e81a701a403a802704fe002c009806b047e1004031806102da2acc30a82ad1386049c3028bdd035101d6005806b214e01d403140b5806a04c2035c013007a034c34f80df1dde187400586c10e322cdc302867900461dd403580b481bf002c03140d38d820f3434f8023173a01ac01380690c9e1a1c302800b00c602d65ee80690c9e1a1c3028719002602d442482fc816b00d44af40698046002c33b87fb0ce201a434f807500c6018470e834e80eb00f400940698026002c034803d00c501a600986771386387425240138046002c06f810d002601a403a87e9001600b45ca407581be007401386bf00ea02d4b318f8e816b103406f407581be009c11f800b00260f9c02b873680d3037c013801d0169004e06f802307a2004c35f856e802701a4792801280d3037c013827f00162aac559806905ce007464940698016037c013827f15562acc07b40278d8219cc33d8679004601a407180270c3a03fc0bf8370804f19cc33c802301c6034c36086bf00d2002c0318401021a009c1ab8837063e107c522402780d2002c0318401021a19cc33c801d0046038c06986c10d7e19ec2a7820319b6009c1e881cd0b6e1b6c6498cbf00ea056c44091d4804f01a400580630802043433986790046038c06986c10d7e19ec2a7820307d210c407e8075004e03ea07ec01d001601a403184011925038e03486c10d7e19e400e800b01c6018c200811f01fa0d5c1b98c9305c503f600e86790ce6038c0058063004601a4200894b023e19ec5598c9305cd03ee106844f009e18d40f540e380d21b0435f86730cf2008c005861d01fe1c642db88350da20b7ca93821881bf007406ac00b13e1034e00587e909762eda068d23b258a403a065c4ad092a422a063c5f90be649d2062c189201d01b6036896c81870b6c0b98370817318ac317804e806b3b9405c826d019a00d205cc015017209dc772826d04ca018a05cc26d1dca00d612c831903260634020827b006a071c01587cf05ee132404a8bd7189611ea05bc5ef21fd02be005809f80ee01e204ecf9d211e08d483140818042459202dc22317ba09b4863800f84be003a01dd3fb24e900868c082351f990046b0b950b1f7a08ac806400f801601e2002c08121c2001412a9210800b483c00591bf000a1d2c905803d001646fc04e916f002200ec42092bb04da096412f800e800b0014907808121c2002c01091be8077483c04090e1001646fc118809d22de00a46138623029e41bc01d8fea8023020415a90e0800b002c04e916f164200444b4800508b1004604e916f28fe02748b78651001607c400892130c06063c0d0805a802302748b79647013a45bc12f8011013e002c8df808121c20af404e916f04be44dc12c873d241e08c412080052c461a142238151015e0a84afe884107d2014495d8f81001d02be04e916f04be44dc12c8081184e483c870803125863fac1f48f8100a1027e00591bf0dc602748b780290ff21eb40168534813b020412790e0810306148df920f010241bc18280eb1fd608d41008a27010e54340fe804f2422261c54480858156257a040c087010232547f54081a70e48440c291bf02a6483c11a804329f607f49098a270f26013c4c38b1480f701442038aca80bb0074707405b8ca2252ca4e405984ea115a02ac70100b60baa023c9e1201d00fe11786ac8027002c39b400fa41e44dc1058fea80170174007800b007e016440186bf04da0154132864d00f607849f18f1f047e09fc654878c8017002c007c0591006003c2d993a30a69002e040801300b2)) (q (ReplayFast.packedGroup 6 0x1400a86010072004c00880eb0e6e037400f83f5020e450c01a8c3d0021007e00283fb002a1804009801101d61cdc00d802901ba0cc497e86352b3610c401a959c802b005400bc0eb0e6e004401a8c3c802b001c87e8c27000a03ac7d7803300261cdc06e840721de0fd471383a6802703ac0038bdc8023001c00d8029007a03ac00880710026005c00a866b00562f74048808312490056528801512f9005e014801b002e00ac00980210021004e00880eb0e6e006c01494230152004c5588917014629c40d34013808600a400d80070022009c13680cd04b203ac39b80050ff2142400f80450fbe004ca1383a305c606b40b0404584b20c6438387090eae015455685d704261a6453340438022508c1368259063203ac39b80292c22010c38392f10eae5bf402a8aad0426515a021c01101d61cdcb089423139d009ea1180eb0e6e005c33a867d004e2ac497882e6804f09b412c83190ff202ec4ca401181d6001c00e801117ba02143424011803600a400e802b004e09b40558029003600ac01e8669014602a406c89f70022319407a832901b6035c6194011800e006c01480eb065a0cccb058cd501ae362a003c01b00520074003801100861a14013802a8087004400d802900864e1c01540438052001c010c05712890046003801b0052007400880590042009e54483331299008600880590e7a03ac39b80052a1a031c06e900f24ea17b401983f512be00d491d4011840203aca868007005200f44d0866b0bda274c0274007804e006c01480eb0022054c003809d0109001e0148011004e0084100804510d202ac461800724ee08d44af4007a546006c014895f000a0ce411a8321235e3214003401181d60084011801100ee3f349c380eb04a6403a013d423005201c401081ed00360014075873700b209ac5588917002e1a649b08c71025a0b4414487b1156e004c2bc84828043010ca11802900e2006c01080eb0f060fa402c8ab1004e145448b837b06de5524623404380360214010c03d01d6287a00dc0210036010c05589968087001400e89330d0a03ac062401b804200a401e80eb00e2010c023873704da2c0c26c862f0036508c2728b591a461fcc3df869116a24b3c9fb840f0a4a2d5a00dc0210086001400d83ad16a5011e021802900e22bc2021c02900e200841f480eb0086197c1bd836506ea2bbc575878112e228f43c18aed0c8e014a021c02900e20014010804309ca0dec010803d01d62be439b8ae909b257d4b034043a846006c1d681ca80430014014803d01d600842f980c70bf21adc00b890d11ca010c038809115e633d45b387f303a229dc2d64043802e00743428b6b01560e1c5794021804200a40238105132d00860238043005203ac008807700420164135801704a6164202cc0590e12095a02cc08f1779015e335803c808f011c014807114d9011e011800501ba000440b888d102621bc4128047086200cc021802901d600741cb868500ae4244100927513a649e408380d10572057c8a840578086001401482b710a649e405891b10ee203ca023c0dd1216008a021c0eb17ba29b40758bdd007a00a40168b150cd2001406e80ab00ba006c93a900f21fe01341fd8afb24e20664848402b81d6011a014c02b005245940df9387005703ac7ee803d01ba4764332804300560014897853923ad010e8ec825521a900ae03b9165270e094c8ec401587d203ac00e8783147a215400a872f2af203bc0ab802b1dde187423c809b043a02341d4828313bd00ae00a801d07d203ac51e81570e5e03bcabc873d10aa033c53582e928ae01fc11d845f028617342eb860b0d4e025408d802b09c20104a95960b2afe28dc31182bb1082211495d886f067a054c1368cbb04b205249b18209186a12e40a28fc2802b0fa407587830a2e0fa407587832d560fa451e885501d6392c5358043020a138400a4043947a0fa442a80cf01d6392c5358783003a026405c89a1009a277c2d78121004a079c02c8138804b00740ca86848047008c075803d004a005c80780431fba2ab448b8669130e27da021c02301d6009400b900f000a00f41a0829f0012010c7d74025804603ac002803d004a002c0c28341201e3ebc14f80438cd618d2012c02301d64dc47ee402381d6001402b80231fba002c00480648047008c14f8311004a18d47d79387201e094c7e680ed01d2010c0498077189200ac35184b9087a1f243e882d10f56043a012c03d003a10c4335900f002e00a434293270049015e075805b006e095c02b405b806e001402d806304ae002c032d00f04aa3eba031d00d1f7a3f7412b8faf018200e415a873d2bf9016e01b800505d20374019805b229e012c039880f2576505c2de943500c6475c032825721f9018e01e800b0cd649d202dc03305d203742f9805b00c60004039959b00ce01a412b90b680d3002c12a915080cf44bc0a98737016a4112031c8171022223442183b300c644bc12b838b216d019615a92fc80c700f4005866b22a1016e5198e388093069403c403783fa0074024805b05e600dc0d280c301c9016e0fe804917ba015e00e81a504da01e4b0480cd0422084c00b807d217d012606e90c705fa00dc5969457015a2b5c57f8243185a308c86a8fdd23ae08f403340378046002c1a5803702161ec201ec03d0092002c03c803d003a) (q (ReplayFast.packedGroup 4 0x9b412c8001001e42dc00880eb2a55003e006800f000d004600080eb1f5e03740258073101e4aec10590fc801b001c075800980122b8c01b83408017002c00e804880030954003800b00020a7c26d8019000d0006003800b0002424400680068003001c00580eb201e00c401d92750bea07e4423881501ba0044935815507fa0002008c111000e002c075900f006200ec93a85f503f2211c44580dd03ea189c00283fb08e60ecc429802f092e10c493c92630ec21b4c045825d10160e8452d4007803600440758007080e50e4066821d01da0104070805f0711001e00b8013002203ac39b8007006a42fa003c017003e001400a8029007e00f400b80130cd6013421880eb0e6e001c01480dd0b8e0a7c34a8627004a02842bd401f8036004c00880eb0e6e00f401183e9147a403438c821d006a018430e8eef0172023409895491491006e07580110036007c1c2900a803f006c009802307d2005400880eb0e6e00140148543009a029400f92a7147a26e405e8429091e401a00fc013009a007c00a801301d600140148905057a33c200dc01b002f005c028401f800a03ac2538cf08037007c8a78005002a180401c8013002203ac39b801b005200f400e80dd044a012c892843100e60a7c18b866b101e04c495d802d006a22a4342923a803f) (ReplayFast.packedGroup 1 0xc13b80eb000e0024000800701d6002c8634001800203ac0068faf001e00cc002400f801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34254 : (runProg 6 (evenMask 217) (s34254,get4 s34254 0) p34254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h70 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3296 127),Z6855,(R u1 Z3 1)⟩,⟨(R Z914 u84 84),Z4448,(R (R (R Z7741 u40 40) u98 98) u104 104),(R Z914 u84 84)⟩,⟨Z1853,Z5162,Z1853,Z1853⟩,⟨(R u49 Z2551 49),Z5859,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3620,Z7146,(R Z190 u84 84)⟩,⟨Z1257,Z4628,Z7838,Z1257⟩,⟨(R Z2133 u106 106),(R (R Z5285 u84 84) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2801 u86 86),Z6210,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R (R Z7277 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1382,(R (R Z4924 u76 76) u84 84),Z1382,Z1382⟩,⟨Z2262,Z5577,Z2262,Z2262⟩,⟨Z2992,Z6472,Z2992,Z2992⟩⟩,⟨⟨Z669,Z4144,(R (R (R Z7471 u40 40) u104 104) u116 116),Z669⟩,⟨(R u30 (R u22 Z1517 22) 30),(R (R Z5037 u76 76) u106 106),(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨Z2389,(R Z5747 u96 96),Z2389,Z2389⟩,⟨(R u127 Z3154 127),Z6676,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3399,(R Z6878 u116 116),(R u65 Z28 65)⟩,⟨Z969,Z4494,(R (R Z7760 u98 98) u116 116),Z969⟩,⟨Z1899,(R Z5223 u84 84),Z1899,Z1899⟩,⟨Z2652,Z5984,Z2652,Z2652⟩⟩,⟨⟨(R u70 Z275 70),Z3671,Z7165,(R u70 Z275 70)⟩,⟨(R u30 Z1289 30),Z4688,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2150,(R Z5309 u84 84),Z2150,Z2150⟩,⟨(R u127 Z2841 127),Z6260,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z482,Z3863,(R (R Z7300 u40 40) u104 104),Z482⟩,⟨Z1402,(R (R Z4968 u76 76) u96 96),Z1402,Z1402⟩,⟨Z2316,Z5611,Z2316,Z2316⟩,⟨(R u63 Z3024 63),(R Z6552 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4194 u84 84),(R Z7595 u98 98),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5062 u84 84) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5774,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,Z6743,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3488,Z7055,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1063,(R (R Z4527 u96 96) u106 106),(R Z7791 u116 116),Z1063⟩,⟨(R (R Z1950 u6 6) u40 40),(R Z5244 u84 84),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R u49 Z2706 49),(R Z6019 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3719,Z7187,(R u15 Z314 15)⟩,⟨(R u30 Z1305 30),(R Z4751 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2217,(R Z5521 u96 96),Z2217,Z2217⟩,⟨(R u88 Z2900 88),Z6315,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z531 15),Z4004,(R Z7361 u98 98),(R u15 Z531 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z4989 u76 76),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2347,(R Z5659 u96 96),Z2347,Z2347⟩,⟨Z3082,Z6588,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z753 79),(R Z4238 u84 84),(R Z7646 u98 98),(R u79 Z753 79)⟩,⟨Z1786,Z5114,Z1786,Z1786⟩,⟨(R u49 Z2514 49),(R Z5801 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),Z6775,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R Z7108 u98 98),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),Z4572,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u88 Z1158 88)⟩,⟨(R Z2027 u104 104),(R (R Z5265 u84 84) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u22 Z2757 22),Z6172,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3760,(R (R (R Z7250 u40 40) u98 98) u104 104),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R Z1337 u94 94),(R Z4884 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2246,(R Z5552 u106 106),Z2246,Z2246⟩,⟨Z2961,Z6428,Z2961,Z2961⟩⟩,⟨⟨Z590,(R (R Z4080 u76 76) u96 96),(R Z7420 u116 116),Z590⟩,⟨Z1499,(R Z5012 u76 76),Z1499,Z1499⟩,⟨Z2363,(R Z5720 u96 96),Z2363,Z2363⟩,⟨Z3113,(R (R Z6639 u40 40) u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z788 79),Z4368,Z7677,(R u79 Z788 79)⟩,⟨Z1813,(R Z5140 u96 96),Z1813,Z1813⟩,⟨(R u113 Z2535 113),(R Z5839 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),Z6825,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3320,(R (R Z6864 u40 40) u104 104),(R u1 Z7 1)⟩,⟨Z939,Z4464,(R (R (R Z7748 u40 40) u98 98) u104 104),Z939⟩,⟨(R (R Z1868 u98 98) u116 116),Z5168,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R (R Z2593 u98 98) u116 116),Z5871,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u1 Z211 1),Z3637,Z7150,(R u1 Z211 1)⟩,⟨Z1264,Z4648,Z7845,Z1264⟩,⟨Z2138,(R (R Z5294 u84 84) u106 106),Z2138,Z2138⟩,⟨(R Z2805 u86 86),Z6216,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z449 65),Z3829,Z7283,(R u65 Z449 65)⟩,⟨Z1389,(R (R Z4929 u76 76) u84 84),Z1389,Z1389⟩,⟨Z2276,Z5585,Z2276,Z2276⟩,⟨Z3004,Z6480,Z3004,Z3004⟩⟩,⟨⟨(R u30 Z690 30),Z4152,Z7478,(R u30 Z690 30)⟩,⟨(R u30 Z1523 30),(R (R Z5041 u76 76) u106 106),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R Z2396 u106 106),(R Z5751 u96 96),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3165 127),(R Z6690 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,(R Z6882 u116 116),(R u65 Z32 65)⟩,⟨Z978,Z4502,(R Z7764 u98 98),Z978⟩,⟨Z1919,(R Z5227 u84 84),Z1919,Z1919⟩,⟨Z2657,Z5996,Z2657,Z2657⟩⟩,⟨⟨(R u70 Z286 70),Z3682,Z7169,(R u70 Z286 70)⟩,⟨(R u30 Z1293 30),Z4704,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2154,Z5429,Z2154,Z2154⟩,⟨(R u127 Z2850 127),(R (R Z6268 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z491,Z3873,(R (R Z7325 u40 40) u104 104),Z491⟩,⟨Z1406,(R Z4973 u76 76),Z1406,Z1406⟩,⟨Z2327,(R Z5632 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3045 127),(R Z6564 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4204 u84 84),(R (R Z7612 u40 40) u104 104),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5067 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2477,Z5781,Z2477,Z2477⟩,⟨Z3224,Z6747,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z7063,(R u1 Z90 1)⟩,⟨(R Z1072 u86 86),(R Z4536 u96 96),(R (R Z7798 u40 40) u104 104),(R Z1072 u86 86)⟩,⟨(R u70 Z1970 70),(R Z5248 u84 84),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2724,Z6104,Z2724,Z2724⟩⟩,⟨⟨(R u79 Z328 79),Z3725,Z7200,(R u79 Z328 79)⟩,⟨Z1316,(R (R Z4773 u84 84) u96 96),Z1316,Z1316⟩,⟨Z2224,Z5531,Z2224,Z2224⟩,⟨(R u49 Z2920 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4024 u106 106),(R (R Z7377 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5000 u76 76),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2351,(R Z5665 u106 106),Z2351,Z2351⟩,⟨Z3089,(R (R Z6603 u40 40) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z758,(R Z4252 u84 84),(R Z7650 u98 98),Z758⟩,⟨Z1791,Z5125,Z1791,Z1791⟩,⟨(R u49 Z2518 49),Z5810,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z6784,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z158,Z3575,Z7116,Z158⟩,⟨Z1181,Z4580,(R (R (R Z7824 u40 40) u104 104) u116 116),Z1181⟩,⟨Z2084,(R Z5269 u84 84),Z2084,Z2084⟩,⟨(R u22 Z2768 22),Z6186,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3764,(R (R Z7254 u98 98) u116 116),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1341,(R (R Z4904 u76 76) u84 84),Z1341,Z1341⟩,⟨Z2250,Z5557,Z2250,Z2250⟩,⟨Z2976,Z6443,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z622 15),(R Z4092 u76 76),(R Z7431 u116 116),(R u15 Z622 15)⟩,⟨(R u30 Z1504 30),(R Z5019 u76 76),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2367,(R Z5724 u96 96),Z2367,Z2367⟩,⟨Z3120,(R (R (R Z6644 u40 40) u104 104) u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4400,Z7683,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1818,(R Z5146 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2539 113),(R Z5843 u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3267 63),(R Z6840 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R (R Z6868 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z960,Z4476,(R (R (R Z7752 u40 40) u98 98) u104 104),Z960⟩,⟨Z1873,(R Z5175 u106 106),Z1873,Z1873⟩,⟨(R u49 Z2598 49),Z5958,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3644,(R (R Z7156 u40 40) u104 104),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1273,(R Z4656 u106 106),(R Z7850 u116 116),Z1273⟩,⟨Z2142,(R Z5299 u84 84),Z2142,Z2142⟩,⟨(R u63 Z2814 63),(R Z6223 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z459,Z3842,(R Z7287 u116 116),Z459⟩,⟨Z1394,(R (R Z4934 u76 76) u84 84),Z1394,Z1394⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5599 u96 96),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3013,Z6492,Z3013,Z3013⟩⟩,⟨⟨(R u70 Z706 70),(R Z4164 u106 106),Z7485,(R u70 Z706 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5046 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2401,Z5760,Z2401,Z2401⟩,⟨Z3194,(R Z6703 u116 116),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,(R Z7043 u98 98),(R u1 Z38 1)⟩,⟨Z985,Z4512,(R Z7768 u98 98),Z985⟩,⟨Z1924,(R Z5233 u84 84),Z1924,Z1924⟩,⟨Z2667,(R (R Z6004 u40 40) u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u70 Z295 70),Z3697,Z7176,(R u70 Z295 70)⟩,⟨Z1297,Z4720,Z1297,Z1297⟩,⟨Z2159,(R Z5474 u106 106),Z2159,Z2159⟩,⟨Z2860,(R Z6283 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3880,Z7338,(R (R Z508 u76 76) u106 106)⟩,⟨Z1410,(R (R Z4980 u76 76) u96 96),Z1410,Z1410⟩,⟨Z2331,Z5648,Z2331,Z2331⟩,⟨(R u127 Z3056 127),(R (R Z6574 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4212 u84 84) u96 96),(R (R Z7616 u40 40) u104 104),(R u79 Z745 79)⟩,⟨Z1734,(R Z5071 u84 84),Z1734,Z1734⟩,⟨Z2493,Z5786,Z2493,Z2493⟩,⟨(R Z3228 u94 94),Z6759,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,Z7070,(R u65 Z115 65)⟩,⟨(R u22 Z1083 22),(R Z4548 u96 96),(R (R Z7802 u40 40) u104 104),(R u22 Z1083 22)⟩,⟨(R Z1999 u40 40),(R Z5257 u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2733 113),Z6136,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3735,Z7226,(R u79 Z340 79)⟩,⟨Z1323,(R Z4782 u84 84),Z1323,Z1323⟩,⟨Z2237,(R Z5539 u96 96),Z2237,Z2237⟩,⟨(R u113 Z2943 113),(R Z6410 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z577,Z4048,(R (R Z7381 u40 40) u104 104),Z577⟩,⟨(R u30 Z1453 30),(R (R Z5004 u76 76) u96 96),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2355,Z5679,Z2355,Z2355⟩,⟨Z3095,(R Z6618 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z762 15),(R Z4328 u96 96),(R (R Z7660 u40 40) u104 104),(R u15 Z762 15)⟩,⟨Z1799,Z5130,Z1799,Z1799⟩,⟨(R u113 Z2527 113),(R Z5818 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),(R Z6790 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z163,Z3596,(R Z7131 u98 98),Z163⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4592,(R (R Z7828 u40 40) u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2105,(R Z5275 u84 84),Z2105,Z2105⟩,⟨Z2781,Z6198,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z411 1),Z3773,Z7263,(R u1 Z411 1)⟩,⟨Z1366,(R (R Z4910 u76 76) u96 96),Z1366,Z1366⟩,⟨Z2254,Z5564,Z2254,Z2254⟩,⟨Z2981,(R Z6456 u98 98),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z646 79),(R Z4104 u76 76),(R Z7447 u98 98),(R u79 Z646 79)⟩,⟨(R u30 (R u22 Z1509 22) 30),(R Z5024 u76 76),(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨Z2374,(R (R Z5733 u96 96) u106 106),Z2374,Z2374⟩,⟨Z3124,(R (R Z6652 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4416,Z7687,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1826,Z5151,Z1826,Z1826⟩,⟨(R u49 Z2543 49),(R Z5848 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R Z6844 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3370,Z6873,(R u65 Z24 65)⟩,⟨(R Z964 u84 84),Z4484,(R (R Z7756 u98 98) u116 116),(R Z964 u84 84)⟩,⟨Z1886,Z5186,Z1886,Z1886⟩,⟨(R u113 Z2634 113),Z5970,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3654,(R Z7160 u116 116),(R u65 Z233 65)⟩,⟨Z1285,(R Z4672 u106 106),Z1285,Z1285⟩,⟨Z2146,(R Z5305 u84 84),Z2146,Z2146⟩,⟨(R u63 Z2826 63),Z6236,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z472,Z3858,Z7294,Z472⟩,⟨Z1398,(R (R Z4955 u76 76) u96 96),Z1398,Z1398⟩,⟨Z2295,(R Z5605 u96 96),Z2295,Z2295⟩,⟨(R Z3017 u106 106),(R (R (R Z6542 u40 40) u98 98) u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u70 Z715 70),Z4180,Z7577,(R u70 Z715 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5054 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5770 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,Z6736,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z7049,(R u1 Z45 1)⟩,⟨(R Z996 u24 24),(R Z4520 u96 96),(R (R (R Z7779 u40 40) u104 104) u116 116),(R Z996 u24 24)⟩,⟨Z1941,(R Z5238 u84 84),Z1941,Z1941⟩,⟨Z2671,Z6010,Z2671,Z2671⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3704,Z7182,(R (R u70 Z299 70) u86 86)⟩,⟨(R u30 Z1301 30),(R (R Z4734 u76 76) u84 84),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2204,(R Z5510 u96 96),Z2204,Z2204⟩,⟨(R (R Z2883 u24 24) u40 40),Z6302,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z512,(R Z3946 u106 106),(R Z7356 u98 98),Z512⟩,⟨Z1414,(R (R Z4984 u76 76) u106 106),Z1414,Z1414⟩,⟨Z2342,(R Z5654 u96 96),Z2342,Z2342⟩,⟨(R u127 Z3063 127),Z6580,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4224 u84 84),Z7625,(R u79 Z749 79)⟩,⟨Z1765,Z5103,Z1765,Z1765⟩,⟨(R Z2504 u104 104),(R Z5797 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3234 63),Z6764,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,(R (R Z7100 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1129,Z4560,Z7811,Z1129⟩,⟨Z2016,(R (R (R Z5261 u84 84) u96 96) u106 106),Z2016,Z2016⟩,⟨(R u113 Z2744 113),Z6148,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3746,Z7234,(R u79 Z346 79)⟩,⟨Z1330,(R Z4857 u96 96),Z1330,Z1330⟩,⟨Z2242,Z5545,Z2242,Z2242⟩,⟨(R u113 Z2953 113),Z6420,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z585,(R Z4064 u76 76),Z7390,Z585⟩,⟨(R Z1494 u94 94),(R (R Z5008 u76 76) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2359,(R (R Z5710 u96 96) u106 106),Z2359,Z2359⟩,⟨Z3101,(R (R Z6632 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z766 15),Z4356,(R (R Z7671 u40 40) u104 104),(R u15 Z766 15)⟩,⟨Z1809,Z5136,Z1809,Z1809⟩,⟨(R u113 Z2531 113),Z5829,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),(R Z6819 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z167,Z3616,(R Z7135 u98 98),Z167⟩,⟨Z1235,Z4608,(R (R Z7832 u40 40) u104 104),Z1235⟩,⟨Z2122,(R Z5281 u84 84),Z2122,Z2122⟩,⟨Z2791,Z6204,Z2791,Z2791⟩⟩,⟨⟨(R u1 Z424 1),Z3799,(R (R Z7273 u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1375,(R Z4917 u76 76),Z1375,Z1375⟩,⟨Z2258,(R Z5570 u106 106),Z2258,Z2258⟩,⟨Z2988,(R (R Z6466 u40 40) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z657 79),(R Z4120 u76 76),(R Z7451 u98 98),(R u79 Z657 79)⟩,⟨(R u30 Z1513 30),(R Z5028 u76 76),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2382,(R (R Z5737 u96 96) u106 106),Z2382,Z2382⟩,⟨(R u63 Z3140 63),(R Z6662 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z888,Z4432,(R Z7736 u98 98),Z888⟩,⟨Z1833,(R Z5158 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2547 49),(R Z5852 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R (R Z6849 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3298 127),(R (R Z6856 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R Z915 u86 86),Z4452,(R Z7743 u98 98),(R Z915 u86 86)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z5163,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2572 113),Z5865,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3632,Z7147,(R (R Z191 u76 76) u84 84)⟩,⟨Z1259,Z4636,Z7839,Z1259⟩,⟨(R Z2134 u106 106),(R Z5290 u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2802 u86 86),Z6211,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z441 65),Z3826,Z7278,(R u65 Z441 65)⟩,⟨Z1383,(R (R (R Z4926 u76 76) u84 84) u96 96),Z1383,Z1383⟩,⟨Z2264,Z5579,Z2264,Z2264⟩,⟨Z2995,Z6474,Z2995,Z2995⟩⟩,⟨⟨Z671,(R Z4146 u96 96),(R (R Z7472 u40 40) u104 104),Z671⟩,⟨(R u30 (R u22 Z1518 22) 30),(R (R Z5038 u76 76) u106 106),(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨Z2390,(R Z5748 u96 96),Z2390,Z2390⟩,⟨(R u127 Z3162 127),(R Z6678 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,Z6879,(R u65 Z29 65)⟩,⟨Z972,Z4496,(R Z7761 u98 98),Z972⟩,⟨Z1900,(R (R Z5224 u84 84) u96 96),Z1900,Z1900⟩,⟨Z2654,(R Z5990 u98 98),Z2654,Z2654⟩⟩,⟨⟨(R u70 Z277 70),Z3672,Z7166,(R u70 Z277 70)⟩,⟨Z1290,Z4692,Z1290,Z1290⟩,⟨Z2151,(R Z5310 u84 84),Z2151,Z2151⟩,⟨(R u127 Z2846 127),Z6264,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z483,Z3864,Z7303,Z483⟩,⟨Z1403,(R Z4969 u76 76),Z1403,Z1403⟩,⟨Z2318,Z5615,Z2318,Z2318⟩,⟨(R u63 Z3025 63),(R Z6556 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4196 u84 84),(R Z7596 u98 98),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5063 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2454,Z5775,Z2454,Z2454⟩,⟨Z3215,Z6744,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3489,(R Z7058 u98 98),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1064,(R (R Z4528 u96 96) u106 106),(R Z7794 u116 116),Z1064⟩,⟨Z1958,(R Z5245 u84 84),Z1958,Z1958⟩,⟨(R u49 Z2707 49),Z6022,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3721,(R (R Z7195 u40 40) u104 104),(R u15 Z315 15)⟩,⟨(R u30 Z1306 30),Z4759,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2218,Z5522,Z2218,Z2218⟩,⟨(R (R Z2906 u104 104) u116 116),Z6316,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4008 u96 96),(R (R Z7363 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z4990 u76 76),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2348,(R Z5660 u96 96),Z2348,Z2348⟩,⟨Z3085,(R Z6590 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z754 79),(R Z4240 u84 84),(R Z7647 u98 98),(R u79 Z754 79)⟩,⟨Z1787,(R Z5116 u96 96),Z1787,Z1787⟩,⟨(R u49 Z2515 49),Z5803,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),Z6777,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z139,Z3560,(R (R Z7111 u40 40) u104 104),Z139⟩,⟨(R u88 Z1159 88),Z4574,(R (R Z7821 u40 40) u104 104),(R u88 Z1159 88)⟩,⟨(R Z2028 u104 104),(R (R Z5266 u84 84) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u22 Z2763 22),Z6174,(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z3761,(R Z7251 u98 98),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1338,(R Z4887 u106 106),Z1338,Z1338⟩,⟨Z2247,Z5554,Z2247,Z2247⟩,⟨Z2965,Z6432,Z2965,Z2965⟩⟩,⟨⟨Z591,(R Z4084 u76 76),(R Z7424 u98 98),Z591⟩,⟨(R u30 Z1501 30),(R (R Z5014 u76 76) u106 106),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2364,(R Z5721 u96 96),Z2364,Z2364⟩,⟨Z3116,(R (R Z6640 u40 40) u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z793 79),(R Z4380 u96 96),(R Z7679 u116 116),(R u79 Z793 79)⟩,⟨Z1814,(R (R Z5141 u96 96) u106 106),Z1814,Z1814⟩,⟨(R u113 Z2536 113),(R Z5840 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R Z6826 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3324,(R (R Z6865 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z940,Z4468,(R (R (R Z7749 u40 40) u98 98) u104 104),Z940⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5172 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2594,Z5890,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3639,(R (R Z7152 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1265,(R Z4649 u106 106),(R Z7846 u116 116),Z1265⟩,⟨Z2139,(R (R Z5295 u84 84) u106 106),Z2139,Z2139⟩,⟨Z2806,Z6218,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R Z7284 u116 116),(R u65 Z450 65)⟩,⟨Z1390,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1390,Z1390⟩,⟨Z2285,Z5586,Z2285,Z2285⟩,⟨Z3006,(R Z6482 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R Z693 u6 6),Z4154,Z7479,(R Z693 u6 6)⟩,⟨Z1553,(R Z5043 u76 76),Z1553,Z1553⟩,⟨(R Z2397 u106 106),(R Z5752 u96 96),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3166 127),Z6696,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,Z6883,(R u65 Z34 65)⟩,⟨Z979,Z4504,(R Z7765 u98 98),Z979⟩,⟨Z1920,(R (R Z5228 u84 84) u106 106),Z1920,Z1920⟩,⟨Z2664,Z5998,Z2664,Z2664⟩⟩,⟨⟨(R u70 Z288 70),Z3684,(R Z7171 u116 116),(R u70 Z288 70)⟩,⟨(R u30 Z1294 30),Z4708,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2155,(R Z5432 u96 96),Z2155,Z2155⟩,⟨(R u127 Z2852 127),Z6272,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z502,Z3874,Z7330,Z502⟩,⟨Z1407,(R Z4975 u76 76),Z1407,Z1407⟩,⟨Z2328,(R Z5634 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3049 127),(R Z6566 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4206 u84 84),(R (R Z7613 u40 40) u104 104),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5068 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2478 u40 40),Z5783,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3225 u94 94),Z6749,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z7064,(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R Z4538 u96 96),(R (R Z7799 u40 40) u104 104),(R Z1074 u86 86)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5249 u84 84),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2727 113),Z6108,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3726,Z7215,(R u79 Z331 79)⟩,⟨Z1317,(R Z4774 u84 84),Z1317,Z1317⟩,⟨Z2230,(R Z5532 u96 96),Z2230,Z2230⟩,⟨(R u49 Z2921 49),Z6336,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4036,(R (R Z7378 u40 40) u104 104),(R u79 Z557 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5001 u76 76),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2352,Z5668,Z2352,Z2352⟩,⟨Z3091,(R (R Z6604 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z759 15),Z4320,(R Z7651 u98 98),(R u15 Z759 15)⟩,⟨Z1796,(R Z5127 u96 96),Z1796,Z1796⟩,⟨(R u49 Z2524 49),Z5812,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z6785,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z159,Z3578,Z7117,Z159⟩,⟨(R u88 Z1218 88),Z4582,(R (R Z7825 u40 40) u104 104),(R u88 Z1218 88)⟩,⟨Z2095,(R (R Z5270 u84 84) u106 106),Z2095,Z2095⟩,⟨(R u22 Z2769 22),Z6187,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3765,(R Z7255 u98 98),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1343,(R Z4907 u76 76),Z1343,Z1343⟩,⟨Z2251,Z5558,Z2251,Z2251⟩,⟨Z2977,Z6444,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4096 u76 76) u106 106),(R Z7444 u98 98),(R u15 Z631 15)⟩,⟨(R u30 (R u22 Z1505 22) 30),(R Z5020 u76 76),(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨Z2368,(R (R Z5725 u96 96) u106 106),Z2368,Z2368⟩,⟨(R Z3121 u116 116),(R (R Z6646 u40 40) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4408,Z7684,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1820,(R Z5147 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2540 113),(R Z5844 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z6841 u40 40) u98 98) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z6869,(R u65 Z21 65)⟩,⟨Z961,Z4478,(R (R (R Z7753 u40 40) u98 98) u104 104),Z961⟩,⟨Z1874,(R Z5176 u106 106),Z1874,Z1874⟩,⟨(R u49 Z2610 49),Z5962,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3645,(R (R Z7157 u40 40) u104 104),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1274,(R Z4660 u106 106),Z7851,Z1274⟩,⟨Z2143,(R Z5301 u84 84),Z2143,Z2143⟩,⟨(R u63 Z2815 63),Z6226,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z463,Z3847,Z7289,Z463⟩,⟨Z1395,(R (R Z4935 u76 76) u84 84),Z1395,Z1395⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5600 u96 96),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3014 u106 106),(R Z6534 u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u70 Z708 70),Z4168,(R Z7486 u116 116),(R u70 Z708 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5051 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5761 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u30 Z3195 30),Z6712,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R (R Z7046 u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z986,(R Z4514 u96 96),(R (R Z7776 u40 40) u104 104),Z986⟩,⟨Z1929,(R Z5234 u84 84),Z1929,Z1929⟩,⟨Z2668,Z6006,Z2668,Z2668⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3699,(R Z7178 u98 98),(R (R u70 Z296 70) u86 86)⟩,⟨Z1298,Z4724,Z1298,Z1298⟩,⟨Z2189,(R Z5490 u106 106),Z2189,Z2189⟩,⟨Z2870,Z6288,Z2870,Z2870⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3881,Z7341,(R (R Z509 u76 76) u106 106)⟩,⟨Z1411,(R Z4981 u76 76),Z1411,Z1411⟩,⟨Z2338,Z5650,Z2338,Z2338⟩,⟨(R u127 Z3057 127),(R (R Z6575 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4214 u84 84),(R (R Z7617 u40 40) u104 104),(R u79 Z746 79)⟩,⟨Z1735,(R Z5072 u84 84),Z1735,Z1735⟩,⟨(R Z2501 u104 104),Z5787,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R Z3229 u94 94),Z6760,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,(R (R Z7075 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),(R Z4550 u96 96),Z7803,(R u30 (R u22 Z1085 22) 30)⟩,⟨(R Z2001 u40 40),(R (R Z5258 u84 84) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2738 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3737,(R Z7228 u98 98),(R u79 Z341 79)⟩,⟨Z1324,(R Z4819 u106 106),Z1324,Z1324⟩,⟨Z2238,(R Z5540 u96 96),Z2238,Z2238⟩,⟨(R u113 Z2946 113),(R Z6412 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z579,(R Z4052 u76 76),(R (R Z7382 u40 40) u104 104),Z579⟩,⟨Z1473,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1473,Z1473⟩,⟨Z2356,(R Z5689 u106 106),Z2356,Z2356⟩,⟨Z3096,Z6624,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z763 15),Z4332,(R (R Z7667 u40 40) u104 104),(R u15 Z763 15)⟩,⟨Z1800,(R Z5131 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2528 113),(R Z5819 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),Z6791,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z164,Z3604,(R Z7132 u98 98),Z164⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4596 u106 106),(R (R Z7829 u40 40) u104 104),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2107,(R Z5276 u84 84),Z2107,Z2107⟩,⟨Z2782,Z6199,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R (R Z7265 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1369,(R Z4911 u76 76),Z1369,Z1369⟩,⟨Z2255,(R Z5566 u106 106),Z2255,Z2255⟩,⟨Z2984,Z6458,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z647 79),(R Z4108 u76 76),(R Z7448 u98 98),(R u79 Z647 79)⟩,⟨(R u30 Z1510 30),(R Z5025 u76 76),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2376,(R (R Z5734 u96 96) u106 106),Z2376,Z2376⟩,⟨(R u63 Z3127 63),Z6655,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4420,(R Z7733 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1827,Z5155,Z1827,Z1827⟩,⟨(R u49 Z2544 49),(R Z5849 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R (R Z6845 u98 98) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,Z6874,(R u65 Z25 65)⟩,⟨(R Z965 u84 84),(R Z4486 u106 106),(R Z7757 u98 98),(R Z965 u84 84)⟩,⟨Z1887,Z5187,Z1887,Z1887⟩,⟨(R u113 Z2635 113),Z5978,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3656,Z7162,(R u65 Z237 65)⟩,⟨Z1286,Z4676,Z1286,Z1286⟩,⟨Z2147,(R Z5306 u84 84),Z2147,Z2147⟩,⟨(R u127 Z2834 127),Z6244,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z475,Z3860,Z7295,Z475⟩,⟨Z1399,(R (R Z4959 u76 76) u106 106),Z1399,Z1399⟩,⟨Z2300,(R Z5606 u96 96),Z2300,Z2300⟩,⟨Z3018,(R (R (R Z6543 u40 40) u98 98) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z720 u94 94),Z4184,(R (R (R Z7590 u40 40) u98 98) u104 104),(R Z720 u94 94)⟩,⟨(R Z1631 u24 24),(R Z5055 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5771 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3208,(R Z6738 u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3464,(R Z7050 u116 116),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1023,(R Z4522 u96 96),(R (R Z7780 u40 40) u104 104),Z1023⟩,⟨(R Z1945 u40 40),(R Z5239 u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2672,Z6012,Z2672,Z2672⟩⟩,⟨⟨Z300,Z3710,Z7183,Z300⟩,⟨Z1302,(R (R Z4740 u76 76) u96 96),Z1302,Z1302⟩,⟨Z2211,Z5511,Z2211,Z2211⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6310 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3976 u76 76),(R Z7357 u98 98),(R u15 Z518 15)⟩,⟨Z1415,(R Z4985 u76 76),Z1415,Z1415⟩,⟨Z2343,(R Z5655 u96 96),Z2343,Z2343⟩,⟨Z3068,Z6582,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4228 u84 84) u106 106),Z7628,(R u79 Z750 79)⟩,⟨Z1770,(R Z5104 u96 96),Z1770,Z1770⟩,⟨(R Z2505 u104 104),(R Z5798 u106 106),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3235 63),(R Z6769 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,Z7101,(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z4562 u106 106),Z7813,(R Z1153 u24 24)⟩,⟨Z2022,(R (R Z5262 u84 84) u96 96),Z2022,Z2022⟩,⟨(R u113 Z2745 113),Z6152,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z349,Z3756,(R Z7235 u116 116),Z349⟩,⟨Z1334,(R Z4861 u106 106),Z1334,Z1334⟩,⟨Z2243,Z5547,Z2243,Z2243⟩,⟨(R u113 Z2955 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z587,(R Z4068 u76 76),(R Z7392 u116 116),Z587⟩,⟨(R Z1495 u94 94),(R (R Z5009 u76 76) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2360,(R Z5715 u96 96),Z2360,Z2360⟩,⟨Z3107,(R (R Z6634 u40 40) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z767 15),Z4360,(R (R Z7672 u40 40) u104 104),(R u15 Z767 15)⟩,⟨Z1810,Z5137,Z1810,Z1810⟩,⟨(R u113 Z2532 113),Z5831,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3258 127),Z6820,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z174,Z3617,(R Z7136 u98 98),Z174⟩,⟨Z1236,Z4616,Z7833,Z1236⟩,⟨Z2128,(R Z5282 u84 84),Z2128,Z2128⟩,⟨Z2793,(R (R Z6206 u40 40) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u1 Z426 1),Z3800,(R (R Z7274 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1376,(R Z4919 u76 76),Z1376,Z1376⟩,⟨Z2259,(R Z5571 u106 106),Z2259,Z2259⟩,⟨Z2989,(R (R Z6467 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z658 79),(R Z4124 u84 84),(R Z7452 u98 98),(R u79 Z658 79)⟩,⟨(R u30 (R u22 Z1514 22) 30),(R (R Z5029 u76 76) u106 106),(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨Z2383,(R Z5739 u96 96),Z2383,Z2383⟩,⟨(R u127 Z3151 127),(R Z6663 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z910,Z4436,(R (R Z7738 u98 98) u116 116),Z910⟩,⟨Z1834,Z5159,Z1834,Z1834⟩,⟨(R u49 Z2548 49),Z5856,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),Z6851,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z6861,(R u1 Z5 1)⟩,⟨Z917,Z4456,(R (R Z7745 u98 98) u116 116),Z917⟩,⟨(R (R Z1866 u98 98) u104 104),Z5164,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2574 113),Z5868,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3633,Z7148,(R (R Z192 u76 76) u84 84)⟩,⟨Z1260,Z4640,(R Z7841 u116 116),Z1260⟩,⟨Z2135,(R (R Z5292 u84 84) u106 106),Z2135,Z2135⟩,⟨(R Z2803 u86 86),Z6212,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z446 65),Z3827,Z7279,(R u65 Z446 65)⟩,⟨Z1387,(R (R Z4927 u76 76) u84 84),Z1387,Z1387⟩,⟨Z2273,Z5582,Z2273,Z2273⟩,⟨Z2998,Z6476,Z2998,Z2998⟩⟩,⟨⟨(R u30 Z677 30),(R Z4148 u96 96),(R (R Z7473 u40 40) u104 104),(R u30 Z677 30)⟩,⟨(R u30 Z1519 30),(R (R Z5039 u76 76) u106 106),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2394,(R Z5749 u96 96),Z2394,Z2394⟩,⟨(R u127 Z3163 127),Z6684,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z6880,(R u65 Z30 65)⟩,⟨Z973,Z4498,(R Z7762 u98 98),Z973⟩,⟨Z1906,(R Z5225 u84 84),Z1906,Z1906⟩,⟨Z2655,(R Z5992 u98 98),Z2655,Z2655⟩⟩,⟨⟨(R u70 Z282 70),Z3675,(R Z7167 u116 116),(R u70 Z282 70)⟩,⟨Z1291,Z4696,Z1291,Z1291⟩,⟨Z2152,(R Z5311 u84 84),Z2152,Z2152⟩,⟨(R u127 Z2847 127),(R (R Z6266 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z484,Z3866,(R Z7304 u116 116),Z484⟩,⟨Z1404,(R Z4970 u76 76),Z1404,Z1404⟩,⟨Z2319,Z5621,Z2319,Z2319⟩,⟨(R u63 Z3030 63),(R (R Z6558 u98 98) u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4200 u84 84),Z7603,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5064 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2475 u40 40),Z5777,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3217,(R Z6745 u116 116),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,(R (R Z7061 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R Z1070 u86 86),(R Z4532 u96 96),(R Z7795 u116 116),(R Z1070 u86 86)⟩,⟨(R u70 Z1959 70),(R Z5246 u84 84),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u49 Z2718 49),Z6026,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3722,Z7197,(R u15 Z318 15)⟩,⟨(R u30 Z1307 30),(R Z4770 u84 84),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2219,(R Z5525 u106 106),Z2219,Z2219⟩,⟨Z2912,Z6320,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z551 79),Z4012,(R Z7367 u116 116),(R u79 Z551 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z4991 u76 76) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2349,(R Z5661 u96 96),Z2349,Z2349⟩,⟨Z3086,Z6596,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z755 79),(R Z4244 u84 84),(R Z7648 u98 98),(R u79 Z755 79)⟩,⟨Z1788,Z5118,Z1788,Z1788⟩,⟨(R u49 Z2516 49),Z5805,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3247 63),Z6781,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z141,Z3561,Z7112,Z141⟩,⟨(R u88 Z1161 88),Z4576,(R (R Z7822 u40 40) u104 104),(R u88 Z1161 88)⟩,⟨Z2029,(R (R Z5267 u84 84) u96 96),Z2029,Z2029⟩,⟨(R u22 Z2766 22),Z6182,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3762,(R Z7252 u98 98),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1339 u94 94),(R Z4888 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2248,Z5555,Z2248,Z2248⟩,⟨Z2966,Z6436,Z2966,Z2966⟩⟩,⟨⟨Z618,(R Z4086 u76 76),(R (R Z7427 u40 40) u104 104),Z618⟩,⟨(R u30 (R u22 Z1502 22) 30),(R Z5015 u76 76),(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨Z2365,(R Z5722 u96 96),Z2365,Z2365⟩,⟨(R Z3118 u116 116),(R (R (R Z6642 u40 40) u104 104) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4384,Z7680,(R (R Z810 u76 76) u96 96)⟩,⟨Z1815,(R Z5144 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2537 113),(R Z5841 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),Z6827,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R (R (R Z6866 u40 40) u104 104) u116 116),(R u1 Z18 1)⟩,⟨Z941,(R Z4470 u96 96),(R (R (R Z7750 u40 40) u98 98) u104 104),Z941⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R Z5173 u106 106),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2596 49),Z5918,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z218 u6 6),Z3641,(R (R Z7154 u40 40) u104 104),(R Z218 u6 6)⟩,⟨Z1267,(R Z4651 u106 106),(R Z7847 u116 116),Z1267⟩,⟨Z2140,(R (R Z5296 u84 84) u106 106),Z2140,Z2140⟩,⟨(R u63 Z2808 63),Z6220,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3831,Z7285,(R u65 Z452 65)⟩,⟨Z1392,(R (R Z4931 u76 76) u84 84),Z1392,Z1392⟩,⟨(R Z2289 u106 106),Z5589,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3009,(R Z6483 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u70 Z702 70),Z4156,Z7481,(R u70 Z702 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5044 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2399 u106 106),(R Z5754 u106 106),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3175,Z6700,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z7040,Z35⟩,⟨Z980,Z4508,(R (R Z7766 u98 98) u116 116),Z980⟩,⟨Z1922,(R Z5229 u84 84),Z1922,Z1922⟩,⟨Z2665,(R (R Z6002 u40 40) u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u70 Z291 70),Z3686,Z7172,(R u70 Z291 70)⟩,⟨(R u30 Z1295 30),Z4712,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2156,(R (R Z5457 u96 96) u106 106),Z2156,Z2156⟩,⟨Z2855,Z6276,Z2855,Z2855⟩⟩,⟨⟨(R Z506 u76 76),Z3875,(R Z7333 u98 98),(R Z506 u76 76)⟩,⟨Z1408,(R Z4976 u76 76),Z1408,Z1408⟩,⟨Z2329,(R Z5635 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3050 127),(R Z6568 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4208 u84 84),(R (R Z7614 u40 40) u104 104),(R u79 Z743 79)⟩,⟨Z1723,(R Z5069 u84 84),Z1723,Z1723⟩,⟨(R Z2479 u40 40),Z5784,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3226 u94 94),Z6752,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,(R Z7065 u116 116),(R u1 Z92 1)⟩,⟨Z1075,(R Z4540 u96 96),(R (R (R Z7800 u40 40) u104 104) u116 116),Z1075⟩,⟨Z1977,(R (R Z5251 u84 84) u106 106),Z1977,Z1977⟩,⟨(R u113 Z2731 113),(R Z6132 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3729,(R Z7217 u98 98),(R u79 Z334 79)⟩,⟨Z1318,(R (R Z4777 u84 84) u106 106),Z1318,Z1318⟩,⟨Z2235,(R Z5533 u96 96),Z2235,Z2235⟩,⟨(R u49 Z2932 49),(R Z6338 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z562 u76 76),Z4040,(R (R Z7379 u40 40) u104 104),(R Z562 u76 76)⟩,⟨Z1447,(R (R Z5002 u76 76) u96 96),Z1447,Z1447⟩,⟨Z2353,Z5671,Z2353,Z2353⟩,⟨Z3092,Z6608,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z760 15),Z4322,(R (R Z7653 u40 40) u104 104),(R u15 Z760 15)⟩,⟨Z1797,Z5128,Z1797,Z1797⟩,⟨(R u113 Z2525 113),Z5813,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),(R (R Z6786 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z160,Z3579,(R Z7129 u98 98),Z160⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4584,(R (R Z7826 u40 40) u104 104),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2096,(R Z5273 u84 84),Z2096,Z2096⟩,⟨(R u22 Z2773 22),(R Z6194 u98 98),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3767,(R Z7256 u98 98),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1349,(R Z4908 u76 76),Z1349,Z1349⟩,⟨Z2252,(R Z5559 u106 106),Z2252,Z2252⟩,⟨Z2978,Z6448,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z634 15),(R Z4098 u76 76),(R Z7445 u98 98),(R u15 Z634 15)⟩,⟨(R u30 Z1507 30),(R (R Z5022 u76 76) u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2369,(R Z5730 u96 96),Z2369,Z2369⟩,⟨(R Z3122 u116 116),(R (R Z6647 u40 40) u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4412,(R Z7685 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1821,Z5148,Z1821,Z1821⟩,⟨Z2541,(R Z5846 u106 106),Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R Z6842 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z6870,(R u65 Z22 65)⟩,⟨Z962,Z4480,(R Z7754 u98 98),Z962⟩,⟨Z1879,(R Z5177 u106 106),Z1879,Z1879⟩,⟨(R u113 Z2632 113),Z5964,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3647,Z7158,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1282,(R Z4664 u106 106),(R Z7852 u116 116),Z1282⟩,⟨Z2144,(R Z5302 u84 84),Z2144,Z2144⟩,⟨(R u63 Z2820 63),Z6230,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z470,Z3848,(R Z7290 u116 116),Z470⟩,⟨Z1396,(R (R Z4936 u76 76) u84 84),Z1396,Z1396⟩,⟨(R Z2293 u76 76),(R (R Z5601 u96 96) u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3015 u106 106),(R Z6536 u98 98),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z710,Z4172,(R Z7487 u116 116),Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5052 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5768 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u30 Z3196 30),Z6731,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,Z7047,(R u1 Z43 1)⟩,⟨Z990,(R Z4516 u96 96),(R (R Z7777 u40 40) u104 104),Z990⟩,⟨Z1930,(R (R Z5236 u84 84) u96 96),Z1930,Z1930⟩,⟨Z2669,Z6007,Z2669,Z2669⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3701,Z7179,(R (R u70 Z297 70) u86 86)⟩,⟨(R u30 Z1299 30),Z4728,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2191,(R Z5491 u106 106),Z2191,Z2191⟩,⟨(R Z2881 u24 24),Z6292,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z510 u106 106),Z3885,(R Z7354 u98 98),(R Z510 u106 106)⟩,⟨Z1412,(R Z4982 u76 76),Z1412,Z1412⟩,⟨Z2340,Z5652,Z2340,Z2340⟩,⟨(R u127 Z3061 127),(R (R Z6576 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4216 u84 84),Z7621,(R u79 Z747 79)⟩,⟨Z1736,(R Z5095 u106 106),Z1736,Z1736⟩,⟨(R Z2502 u104 104),(R Z5789 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3232 63),Z6762,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,Z7095,(R u65 Z117 65)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R Z4552 u96 96),Z7804,(R u30 (R u22 Z1094 22) 30)⟩,⟨(R Z2002 u40 40),(R (R Z5259 u84 84) u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2739 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3739,(R (R Z7231 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1328,Z4824,Z1328,Z1328⟩,⟨Z2240,(R Z5541 u96 96),Z2240,Z2240⟩,⟨(R u113 Z2947 113),Z6414,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z580,(R (R Z4054 u76 76) u84 84),Z7387,Z580⟩,⟨Z1490,(R (R Z5006 u76 76) u96 96),Z1490,Z1490⟩,⟨Z2357,(R Z5692 u106 106),Z2357,Z2357⟩,⟨Z3097,Z6628,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z764 15),Z4336,(R (R Z7668 u40 40) u104 104),(R u15 Z764 15)⟩,⟨Z1801,Z5134,Z1801,Z1801⟩,⟨(R u113 Z2529 113),(R Z5821 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3255 127),(R (R Z6811 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z165,Z3613,(R Z7133 u98 98),Z165⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4600,(R (R (R Z7830 u40 40) u104 104) u116 116),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2108,(R (R Z5278 u84 84) u106 106),Z2108,Z2108⟩,⟨Z2787,Z6200,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z415 1),Z3793,Z7267,(R u1 Z415 1)⟩,⟨Z1370,(R Z4912 u76 76),Z1370,Z1370⟩,⟨Z2256,(R Z5567 u106 106),Z2256,Z2256⟩,⟨Z2986,Z6460,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z648 79),(R Z4112 u76 76),(R Z7449 u98 98),(R u79 Z648 79)⟩,⟨(R u30 (R u22 Z1511 22) 30),(R Z5026 u76 76),(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨Z2377,(R (R Z5735 u96 96) u106 106),Z2377,Z2377⟩,⟨(R u63 Z3128 63),Z6656,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z864,Z4424,(R (R (R Z7734 u40 40) u98 98) u104 104),Z864⟩,⟨Z1828,Z5156,Z1828,Z1828⟩,⟨(R u49 Z2545 49),(R Z5850 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),(R Z6846 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,(R Z6875 u116 116),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z4488 u106 106),(R Z7758 u98 98),(R Z966 u84 84)⟩,⟨Z1892,Z5189,Z1892,Z1892⟩,⟨(R u113 Z2636 113),Z5980,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3661,Z7163,(R u65 Z238 65)⟩,⟨Z1287,Z4680,Z1287,Z1287⟩,⟨Z2148,(R Z5307 u84 84),Z2148,Z2148⟩,⟨(R u127 Z2837 127),Z6248,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z480,Z3861,(R Z7297 u98 98),Z480⟩,⟨Z1400,(R Z4966 u76 76),Z1400,Z1400⟩,⟨Z2312,(R Z5607 u96 96),Z2312,Z2312⟩,⟨(R u63 Z3019 63),(R (R (R Z6544 u40 40) u98 98) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4186,(R Z7592 u98 98),(R u15 Z726 15)⟩,⟨Z1659,(R Z5059 u84 84),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5772 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3209,(R (R Z6741 u40 40) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7052,(R u65 Z63 65)⟩,⟨(R u22 Z1025 22),(R Z4524 u96 96),(R (R Z7781 u40 40) u104 104),(R u22 Z1025 22)⟩,⟨(R (R Z1946 u6 6) u40 40),(R (R Z5240 u84 84) u106 106),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨Z2673,Z6014,Z2673,Z2673⟩⟩,⟨⟨(R u15 Z308 15),Z3716,Z7184,(R u15 Z308 15)⟩,⟨Z1303,(R Z4747 u76 76),Z1303,Z1303⟩,⟨Z2212,(R Z5514 u106 106),Z2212,Z2212⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6312 u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z519 15),Z3980,(R (R Z7359 u98 98) u116 116),(R u15 Z519 15)⟩,⟨Z1418,(R Z4987 u76 76),Z1418,Z1418⟩,⟨Z2344,(R (R Z5656 u96 96) u106 106),Z2344,Z2344⟩,⟨Z3071,Z6584,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z751 79),(R Z4232 u84 84),(R Z7630 u116 116),(R u79 Z751 79)⟩,⟨Z1782,(R Z5108 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2509 49),(R Z5799 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),(R (R Z6772 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3555,(R Z7104 u116 116),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z4564 u106 106),(R (R Z7818 u40 40) u104 104),(R Z1154 u24 24)⟩,⟨(R Z2024 u104 104),(R (R Z5263 u84 84) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2750,(R Z6158 u116 116),Z2750,Z2750⟩⟩,⟨⟨Z353,Z3758,Z7236,Z353⟩,⟨(R Z1335 u94 94),Z4878,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2244,Z5549,Z2244,Z2244⟩,⟨(R u113 Z2956 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z588,(R Z4072 u76 76),(R Z7395 u116 116),Z588⟩,⟨(R Z1496 u94 94),(R (R Z5010 u76 76) u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2361,(R Z5716 u96 96),Z2361,Z2361⟩,⟨Z3109,(R (R Z6635 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z768 15),Z4364,Z7674,(R u15 Z768 15)⟩,⟨Z1811,(R Z5138 u96 96),Z1811,Z1811⟩,⟨(R u113 Z2533 113),Z5832,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3259 127),(R (R Z6822 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3618,(R Z7142 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1251,Z4620,Z7836,Z1251⟩,⟨(R Z2130 u106 106),(R Z5283 u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2796,(R (R Z6207 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),Z3809,(R (R (R Z7275 u40 40) u104 104) u116 116),(R u65 Z434 65)⟩,⟨Z1377,(R Z4920 u76 76),Z1377,Z1377⟩,⟨Z2260,Z5573,Z2260,Z2260⟩,⟨Z2990,(R (R Z6468 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z659 79),Z4140,Z7459,(R u79 Z659 79)⟩,⟨(R u30 (R u22 Z1515 22) 30),(R Z5034 u76 76),(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨Z2384,(R Z5743 u96 96),Z2384,Z2384⟩,⟨(R u127 Z3152 127),Z6668,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4440,(R Z7739 u98 98),(R (R Z911 u84 84) u86 86)⟩,⟨Z1838,Z5160,Z1838,Z1838⟩,⟨(R u49 Z2549 49),Z5857,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3293 127),(R Z6853 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R (R Z6863 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z922,Z4460,(R Z7746 u98 98),Z922⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5165 u106 106),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2576 113),Z5869,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3635,(R Z7149 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1262,Z4644,(R Z7843 u116 116),Z1262⟩,⟨Z2137,(R (R Z5293 u84 84) u106 106),Z2137,Z2137⟩,⟨(R Z2804 u86 86),Z6214,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z447 65),Z3828,Z7282,(R u65 Z447 65)⟩,⟨Z1388,(R (R Z4928 u76 76) u84 84),Z1388,Z1388⟩,⟨Z2274,Z5584,Z2274,Z2274⟩,⟨Z3002,Z6478,Z3002,Z3002⟩⟩,⟨⟨(R u30 Z683 30),Z4150,Z7475,(R u30 Z683 30)⟩,⟨(R u30 (R u22 Z1520 22) 30),(R (R Z5040 u76 76) u106 106),(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R Z2395 u106 106),(R Z5750 u96 96),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3164 127),Z6688,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,(R Z6881 u116 116),(R u65 Z31 65)⟩,⟨Z974,Z4500,(R (R Z7763 u98 98) u116 116),Z974⟩,⟨Z1918,(R Z5226 u84 84),Z1918,Z1918⟩,⟨Z2656,Z5994,Z2656,Z2656⟩⟩,⟨⟨(R u70 Z284 70),Z3680,Z7168,(R u70 Z284 70)⟩,⟨Z1292,Z4700,Z1292,Z1292⟩,⟨Z2153,(R Z5312 u84 84),Z2153,Z2153⟩,⟨(R u127 Z2849 127),(R (R Z6267 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z485,Z3868,Z7306,Z485⟩,⟨Z1405,(R (R Z4972 u76 76) u106 106),Z1405,Z1405⟩,⟨Z2326,Z5630,Z2326,Z2326⟩,⟨(R u63 Z3037 63),(R Z6562 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4202 u84 84),(R (R Z7605 u40 40) u104 104),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5066 u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2476 u40 40),Z5779,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3220,Z6746,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7062,Z88⟩,⟨(R Z1071 u86 86),(R Z4534 u96 96),(R (R Z7797 u40 40) u104 104),(R Z1071 u86 86)⟩,⟨(R u70 Z1960 70),(R (R Z5247 u84 84) u96 96),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u49 Z2719 49),Z6102,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3724,(R Z7199 u116 116),(R u15 Z320 15)⟩,⟨Z1308,(R Z4771 u84 84),Z1308,Z1308⟩,⟨Z2223,Z5530,Z2223,Z2223⟩,⟨(R u49 Z2917 49),(R (R Z6322 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4016,Z7368,(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z4995 u76 76) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2350,(R Z5662 u96 96),Z2350,Z2350⟩,⟨Z3087,Z6600,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z757 79),(R Z4248 u84 84),(R (R Z7649 u98 98) u116 116),(R u79 Z757 79)⟩,⟨Z1789,(R Z5120 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2517 49),Z5807,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3248 127),(R Z6783 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z149,Z3572,(R Z7115 u116 116),Z149⟩,⟨(R u88 Z1162 88),Z4578,(R (R Z7823 u40 40) u104 104),(R u88 Z1162 88)⟩,⟨Z2083,(R Z5268 u84 84),Z2083,Z2083⟩,⟨Z2767,Z6184,Z2767,Z2767⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z3763,(R Z7253 u98 98),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R Z1340 u94 94),Z4897,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2249,Z5556,Z2249,Z2249⟩,⟨Z2968,Z6442,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z620 15),(R Z4088 u76 76),Z7429,(R u15 Z620 15)⟩,⟨(R u30 Z1503 30),(R Z5017 u76 76),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2366,(R Z5723 u96 96),Z2366,Z2366⟩,⟨(R Z3119 u116 116),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4396 u106 106),(R Z7682 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R Z5145 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2538 113),(R Z5842 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),(R Z6839 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R (R Z6867 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z943,(R Z4472 u96 96),(R (R (R (R Z7751 u40 40) u98 98) u104 104) u116 116),Z943⟩,⟨Z1871,(R Z5174 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z5919,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3642,(R (R (R Z7155 u40 40) u104 104) u116 116),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1268,(R Z4652 u106 106),Z7848,Z1268⟩,⟨Z2141,(R (R Z5297 u84 84) u106 106),Z2141,Z2141⟩,⟨(R u63 Z2811 63),(R Z6222 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z455,Z3832,Z7286,Z455⟩,⟨Z1393,(R (R Z4933 u76 76) u84 84),Z1393,Z1393⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5598 u96 96),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3012 u106 106),Z6488,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z704,Z4160,Z7482,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5045 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2400 u106 106),Z5758,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3177,(R Z6702 u116 116),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3436,Z7041,(R u1 Z37 1)⟩,⟨Z984,Z4510,(R (R Z7767 u98 98) u116 116),Z984⟩,⟨Z1923,(R Z5231 u84 84),Z1923,Z1923⟩,⟨Z2666,(R (R Z6003 u40 40) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3688,Z7173,(R (R u70 Z294 70) u86 86)⟩,⟨Z1296,Z4716,Z1296,Z1296⟩,⟨Z2157,(R Z5466 u106 106),Z2157,Z2157⟩,⟨Z2859,Z6280,Z2859,Z2859⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3878,(R (R Z7336 u40 40) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1409,(R Z4977 u76 76),Z1409,Z1409⟩,⟨Z2330,(R Z5637 u106 106),Z2330,Z2330⟩,⟨(R u127 Z3051 127),Z6572,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4210 u84 84) u96 96),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u79 Z744 79)⟩,⟨Z1733,(R Z5070 u84 84),Z1733,Z1733⟩,⟨Z2492,Z5785,Z2492,Z2492⟩,⟨(R Z3227 u94 94),(R (R Z6757 u40 40) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,Z7067,(R u1 Z104 1)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R Z4544 u96 96),(R (R Z7801 u40 40) u104 104),(R u30 (R u22 Z1081 22) 30)⟩,⟨Z1989,(R Z5256 u84 84),Z1989,Z1989⟩,⟨(R u113 Z2732 113),Z6134,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3733,(R (R Z7220 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1322,(R Z4780 u84 84),Z1322,Z1322⟩,⟨Z2236,(R (R Z5535 u96 96) u106 106),Z2236,Z2236⟩,⟨(R u113 Z2940 113),Z6404,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z568,Z4044,(R (R (R Z7380 u40 40) u104 104) u116 116),Z568⟩,⟨(R u30 Z1452 30),(R (R Z5003 u76 76) u96 96),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2354,Z5676,Z2354,Z2354⟩,⟨Z3094,Z6612,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z761 15),(R Z4326 u96 96),Z7658,(R u15 Z761 15)⟩,⟨Z1798,Z5129,Z1798,Z1798⟩,⟨(R u113 Z2526 113),(R Z5817 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z6789,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z161,Z3585,(R (R (R Z7130 u40 40) u98 98) u104 104),Z161⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4588,(R (R (R Z7827 u40 40) u104 104) u116 116),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2104,(R Z5274 u84 84),Z2104,Z2104⟩,⟨Z2774,(R Z6196 u98 98),Z2774,Z2774⟩⟩,⟨⟨Z406,Z3771,(R (R Z7258 u40 40) u104 104),Z406⟩,⟨Z1364,(R Z4909 u76 76),Z1364,Z1364⟩,⟨Z2253,Z5561,Z2253,Z2253⟩,⟨Z2979,(R Z6454 u98 98),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z645 79),(R Z4100 u76 76),(R (R (R Z7446 u40 40) u98 98) u104 104),(R u79 Z645 79)⟩,⟨(R u30 (R u22 Z1508 22) 30),(R Z5023 u76 76),(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨Z2373,(R (R Z5732 u96 96) u106 106),Z2373,Z2373⟩,⟨(R Z3123 u116 116),(R (R Z6651 u40 40) u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4414,(R Z7686 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,(R Z5150 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2542 49),(R Z5847 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R Z6843 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R Z6871 u116 116),(R u65 Z23 65)⟩,⟨Z963,Z4482,(R Z7755 u98 98),Z963⟩,⟨Z1885,Z5183,Z1885,Z1885⟩,⟨(R u113 Z2633 113),Z5968,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,Z7159,(R u65 Z232 65)⟩,⟨Z1283,(R Z4668 u106 106),Z1283,Z1283⟩,⟨Z2145,(R Z5303 u84 84),Z2145,Z2145⟩,⟨(R u63 Z2823 63),Z6232,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z471,Z3854,(R Z7291 u116 116),Z471⟩,⟨Z1397,(R Z4953 u76 76),Z1397,Z1397⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5604 u96 96),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3016 u106 106),(R Z6540 u98 98),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u70 Z712 70),Z4176,(R (R Z7571 u40 40) u104 104),(R u70 Z712 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5053 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5769 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u30 Z3197 30),Z6735,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,Z7048,(R u1 Z44 1)⟩,⟨(R Z995 u24 24),(R Z4518 u96 96),(R (R Z7778 u40 40) u104 104),(R Z995 u24 24)⟩,⟨Z1932,(R Z5237 u84 84),Z1932,Z1932⟩,⟨Z2670,Z6008,Z2670,Z2670⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3703,(R (R Z7181 u40 40) u104 104),(R (R u70 Z298 70) u86 86)⟩,⟨(R u30 Z1300 30),Z4732,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2203,Z5509,Z2203,Z2203⟩,⟨(R (R Z2882 u24 24) u40 40),Z6298,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3886,(R (R (R Z7355 u40 40) u98 98) u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1413,(R Z4983 u76 76),Z1413,Z1413⟩,⟨Z2341,(R Z5653 u96 96),Z2341,Z2341⟩,⟨(R u127 Z3062 127),Z6578,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4222 u84 84),Z7622,(R u79 Z748 79)⟩,⟨Z1737,Z5102,Z1737,Z1737⟩,⟨Z2503,(R Z5796 u106 106),Z2503,Z2503⟩,⟨(R u63 Z3233 63),Z6763,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,(R Z7097 u98 98),(R u65 Z118 65)⟩,⟨(R (R u22 (R Z1099 u6 6) 22) u24 24),Z4556,Z7807,(R (R u22 (R Z1099 u6 6) 22) u24 24)⟩,⟨Z2015,(R (R Z5260 u84 84) u96 96),Z2015,Z2015⟩,⟨(R u113 Z2743 113),Z6147,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3745,Z7233,(R u79 Z344 79)⟩,⟨Z1329,(R Z4855 u96 96),Z1329,Z1329⟩,⟨Z2241,(R Z5544 u106 106),Z2241,Z2241⟩,⟨(R u113 Z2952 113),Z6416,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z581,(R (R Z4056 u76 76) u84 84),(R Z7389 u116 116),Z581⟩,⟨Z1491,(R (R Z5007 u76 76) u96 96),Z1491,Z1491⟩,⟨Z2358,(R Z5708 u96 96),Z2358,Z2358⟩,⟨Z3100,(R (R Z6631 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z765 15),(R Z4344 u106 106),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u15 Z765 15)⟩,⟨Z1808,Z5135,Z1808,Z1808⟩,⟨(R u113 Z2530 113),(R Z5822 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),Z6816,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z166,Z3614,(R (R Z7134 u98 98) u116 116),Z166⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z4604,(R (R (R Z7831 u40 40) u104 104) u116 116),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2109,(R Z5280 u84 84),Z2109,Z2109⟩,⟨Z2790,Z6202,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z420 1),Z3794,(R (R Z7272 u40 40) u104 104),(R u1 Z420 1)⟩,⟨Z1371,(R (R Z4914 u76 76) u106 106),Z1371,Z1371⟩,⟨Z2257,(R Z5568 u106 106),Z2257,Z2257⟩,⟨Z2987,Z6464,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z656 79),(R Z4116 u76 76),(R (R Z7450 u98 98) u116 116),(R u79 Z656 79)⟩,⟨(R u30 Z1512 30),(R Z5027 u76 76),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2378,(R (R Z5736 u96 96) u106 106),Z2378,Z2378⟩,⟨(R u63 Z3139 63),Z6660,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u22 Z875 22),(R Z4428 u96 96),(R Z7735 u98 98),(R u22 Z875 22)⟩,⟨Z1832,Z5157,Z1832,Z1832⟩,⟨(R u49 Z2546 49),(R Z5851 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R Z6847 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3397,Z6876,(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z4492,(R Z7759 u98 98),(R Z967 u84 84)⟩,⟨Z1896,(R Z5222 u84 84),Z1896,Z1896⟩,⟨(R Z2645 u116 116),Z5982,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R Z7164 u116 116),(R u65 Z239 65)⟩,⟨Z1288,Z4684,Z1288,Z1288⟩,⟨Z2149,(R Z5308 u84 84),Z2149,Z2149⟩,⟨(R u127 Z2840 127),(R Z6256 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z481,Z3862,Z7298,Z481⟩,⟨Z1401,(R Z4967 u76 76),Z1401,Z1401⟩,⟨Z2313,(R Z5610 u106 106),Z2313,Z2313⟩,⟨(R u63 Z3023 63),(R Z6548 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4188,(R (R Z7594 u98 98) u116 116),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5061 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5773 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3211,Z6742,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7053,(R u65 Z64 65)⟩,⟨Z1043,(R (R Z4525 u96 96) u106 106),(R Z7788 u116 116),Z1043⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z5243 u84 84),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨Z2700,(R Z6018 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3718,Z7186,(R u15 Z309 15)⟩,⟨Z1304,(R Z4749 u76 76),Z1304,Z1304⟩,⟨Z2214,Z5519,Z2214,Z2214⟩,⟨(R u88 Z2889 88),Z6314,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z525 15),(R Z3984 u84 84),(R Z7360 u98 98),(R u15 Z525 15)⟩,⟨Z1424,(R Z4988 u76 76),Z1424,Z1424⟩,⟨Z2345,(R Z5658 u96 96),Z2345,Z2345⟩,⟨Z3073,Z6586,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z752 79),(R Z4236 u84 84),(R (R (R Z7645 u40 40) u98 98) u104 104),(R u79 Z752 79)⟩,⟨Z1783,Z5113,Z1783,Z1783⟩,⟨(R u49 Z2511 49),(R Z5800 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),Z6774,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3557,Z7106,(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),Z4568,(R (R Z7819 u40 40) u104 104),(R u88 Z1156 88)⟩,⟨(R Z2025 u104 104),(R (R Z5264 u84 84) u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2753,Z6168,Z2753,Z2753⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z3759,Z7237,(R (R Z375 u6 6) u40 40)⟩,⟨(R Z1336 u94 94),Z4879,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2245,Z5550,Z2245,Z2245⟩,⟨(R u113 Z2958 113),(R (R Z6424 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z589,(R Z4076 u76 76),(R (R Z7416 u40 40) u104 104),Z589⟩,⟨(R Z1497 u94 94),(R (R Z5011 u76 76) u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2362,(R (R Z5718 u96 96) u106 106),Z2362,Z2362⟩,⟨Z3110,(R (R Z6636 u40 40) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z786 79),Z4366,Z7676,(R u79 Z786 79)⟩,⟨Z1812,(R Z5139 u96 96),Z1812,Z1812⟩,⟨(R u113 Z2534 113),(R Z5838 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),Z6824,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3619,(R (R Z7145 u40 40) u104 104),(R Z189 u76 76)⟩,⟨Z1254,(R Z4624 u106 106),(R Z7837 u116 116),Z1254⟩,⟨(R Z2131 u106 106),(R Z5284 u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2800,(R (R Z6208 u40 40) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z437 65),Z3813,(R (R Z7276 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1381,(R (R Z4923 u76 76) u84 84),Z1381,Z1381⟩,⟨Z2261,Z5575,Z2261,Z2261⟩,⟨Z2991,Z6470,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z660 79),Z4142,(R (R Z7468 u40 40) u104 104),(R u79 Z660 79)⟩,⟨(R u30 Z1516 30),(R (R Z5036 u76 76) u106 106),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2388,(R Z5746 u96 96),Z2388,Z2388⟩,⟨(R u127 Z3153 127),Z6672,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4444 u106 106),(R Z7740 u98 98),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1843 u40 40),Z5161,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2550 49),Z5858,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),Z6854,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34254 ok34254)
