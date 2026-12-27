import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s20442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298086833846011674640) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 7896134310629814681664) (lf 1466419) (lf 1466419)) (node (lf 139103322218701) (lf 81369229508628) (lf 139103322218701) (lf 139103322218701)) (lf 3359063)) (node (node (lf 13624369291) (lf 119860458373144) (lf 13624369291) (lf 13624369291)) (node (lf 35737953558553) (lf 1004400583371014164) (lf 35737953558553) (lf 35737953558553)) (node (lf 1657395039200723052) (lf 107759387836452) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 10939072536)) (node (node (lf 3691192343) (lf 8043744272225569259548) (lf 3691192343) (lf 3691192343)) (node (lf 13356277897) (lf 1099000916973879352) (lf 13356277897) (lf 13356277897)) (node (lf 8389615725) (lf 972875381953134642) (lf 8389615725) (lf 8389615725)) (lf 112161864310830)) (node (node (lf 1564815) (lf 819754095744565300) (lf 1564815) (lf 1564815)) (node (lf 6241853509) (lf 74769609555976) (lf 6241853509) (lf 6241853509)) (node (lf 3522845) (lf 990910672525819992) (lf 3522845) (lf 3522845)) (lf 123158389456992))) (node (node (node (lf 1597575) (lf 1134992876326060056) (lf 1597575) (lf 1597575)) (node (lf 8929061901273685835922) (lf 981897982155374670) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843297) (lf 9002839851673342902292) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 5301739535) (lf 819740897712603164) (lf 5301739535) (lf 5301739535)) (node (lf 137451705688242) (lf 990873288258060308) (lf 137451705688242) (lf 137451705688242)) (node (lf 16846315699) (lf 91264834158630) (lf 16846315699) (lf 16846315699)) (lf 138549404860440)) (node (node (lf 48932092846089) (lf 98963563118632) (lf 48932092846089) (lf 48932092846089)) (node (lf 129207314800843) (lf 108858027147334) (lf 129207314800843) (lf 129207314800843)) (node (lf 115457138689183988937637950) (lf 945857082321141816) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 878307492667850806)) (node (node (lf 15100813469) (lf 1008918478797406260) (lf 15100813469) (lf 15100813469)) (node (lf 103367511432038939215151126) (lf 990866690986557448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3506473) (lf 702640709391581200))) (node (node (node (lf 1220741) (lf 927837185984806936) (lf 1220741) (lf 1220741)) (node (lf 3557072917) (lf 1008919573745631310) (lf 3557072917) (lf 3557072917)) (node (lf 1925315) (lf 9002956945263654748180) (lf 1925315) (lf 1925315)) (lf 3449251)) (node (node (lf 1225023081257508872) (lf 7600869292068403839004) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 516155) (lf 134155384815652) (lf 516155) (lf 516155)) (node (lf 2023607) (lf 882796791798988838) (lf 2023607) (lf 2023607)) (lf 981891931620196380)) (node (node (lf 12550627475) (lf 1135012667535654952) (lf 12550627475) (lf 12550627475)) (node (lf 1071978770998051014) (lf 122609640030288) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8658067521) (lf 945863679390908484) (lf 8658067521) (lf 8658067521)) (lf 112163273834560)) (node (node (lf 88255274414891845003001860) (lf 8264979114614571089974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15101272279) (lf 7969876220142187741192) (lf 15101272279) (lf 15101272279)) (lf 3277113) (lf 79172353720336))) (node (node (node (lf 7305658333200028598407) (lf 1135007169977434136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93694038668630720082395158) (lf 1004403881100640264) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16040943819) (lf 111055640805412) (lf 16040943819) (lf 16040943819)) (lf 810737552788455440)) (node (node (lf 7748434236364146507923) (lf 9297996768450533867548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630403) (lf 1098983323579875366) (lf 1630403) (lf 1630403)) (node (lf 1153056760913395896) (lf 9003001991155533185062) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 13691543592)) (node (node (lf 270351) (lf 8264952088618760306734) (lf 270351) (lf 270351)) (node (lf 133605361344659) (lf 1098997064119607384) (lf 133605361344659) (lf 133605361344659)) (node (lf 3326211) (lf 108858899562566) (lf 3326211) (lf 3326211)) (lf 13691543664)) (node (node (lf 32438747488267) (lf 7896071256936496496698) (lf 32438747488267) (lf 32438747488267)) (node (lf 1810525) (lf 801722100888141844) (lf 1810525) (lf 1810525)) (lf 3162439) (lf 918834389205827600)))) (node (node (node (node (lf 90119) (lf 9298167898639304491024) (lf 90119) (lf 90119)) (node (lf 92487031319406406334308386) (lf 9298086860234290741312) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1135030266232520860) (lf 801722102901522452) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3359067)) (node (node (lf 13758603403) (lf 963883575726948376) (lf 13758603403) (lf 13758603403)) (node (lf 31339638497305) (lf 1004410478975811604) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852679251) (lf 120952453726244) (lf 7852679251) (lf 7852679251)) (lf 98966985670680)) (node (node (lf 5838921751) (lf 1008892085954936860) (lf 5838921751) (lf 5838921751)) (node (lf 14564237449) (lf 1004413780731969604) (lf 14564237449) (lf 14564237449)) (node (lf 8389501021) (lf 8117540267814424346674) (lf 8389501021) (lf 8389501021)) (lf 878301994975412276)) (node (node (lf 2214830105) (lf 8264979113515059462196) (lf 2214830105) (lf 2214830105)) (node (lf 5973254165) (lf 972852292208590856) (lf 5973254165) (lf 5973254165)) (lf 3473695) (lf 79167521751056))) (node (node (node (lf 1335443) (lf 102258474024984) (lf 1335443) (lf 1335443)) (node (lf 3557187621) (lf 981902380201885782) (lf 3557187621) (lf 3557187621)) (node (lf 106390194929471084095471648) (lf 7748515297854340235284) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3178861)) (node (node (lf 9731956871) (lf 927827290380107804) (lf 9731956871) (lf 9731956871)) (node (lf 4362559517) (lf 1099000914557960212) (lf 4362559517) (lf 4362559517)) (node (lf 8389566565) (lf 7231925408891845099558) (lf 8389566565) (lf 8389566565)) (lf 878297595318222876)) (node (node (lf 84628054252196339615170568) (lf 1008906378532012072) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8634058124478159274122) (lf 1004421477447696454) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105567) (lf 1098979471933440056) (lf 2105567) (lf 2105567)) (lf 100066497790006)) (node (node (lf 1335331) (lf 927840486801653812) (lf 1335331) (lf 1335331)) (node (lf 118211661586583) (lf 8117369107938839773192) (lf 118211661586583) (lf 118211661586583)) (lf 3309867) (lf 7084252365015470014480))) (node (node (node (lf 2617319431) (lf 837768490630152216) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 9298140915524447191126) (lf 101716973740181) (lf 101716973740181)) (node (lf 133056612024482) (lf 9003001981259928535060) (lf 133056612024482) (lf 133056612024482)) (lf 3416479)) (node (node (lf 1204243) (lf 810733702350274588) (lf 1204243) (lf 1204243)) (node (lf 1564859) (lf 860288695038050342) (lf 1564859) (lf 1564859)) (node (lf 2023669) (lf 9002893904764476096550) (lf 2023669) (lf 2023669)) (lf 107212853608476)) (node (node (lf 14698373275) (lf 138552156323880) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092016033906830) (lf 122610311200848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105597) (lf 1098986069003206724) (lf 2105597) (lf 2105597)) (lf 963877535526600768)) (node (node (lf 88859811084653856798556166) (lf 864791191529979958) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104576584825608357357961290) (lf 909801896888844296) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375425) (lf 6715425569931664982032))) (node (node (node (lf 9739988966106397196292) (lf 1008908577555300376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 135802102669479) (lf 945830694914506760) (lf 135802102669479) (lf 135802102669479)) (node (lf 1639371844329750628) (lf 97861903990820) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 837759150552727568)) (node (node (lf 3556974613) (lf 8265006121918684200988) (lf 3556974613) (lf 3556974613)) (node (lf 1459221259480481796) (lf 1004403883919212594) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255135803) (lf 107757508788266) (lf 8255135803) (lf 8255135803)) (lf 123156241842216)) (node (node (lf 1319067) (lf 9298023799943902789678) (lf 1319067) (lf 1319067)) (node (lf 1089990970752647314) (lf 1099000919389798492) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3375377) (lf 972892974139195472) (lf 3375377) (lf 3375377)) (lf 1008919579315667022)) (node (node (lf 10994736881380117200906) (lf 1008918479200059450) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8389369947) (lf 945837291111481364) (lf 8389369947) (lf 8389369947)) (lf 3293511) (lf 918839886764048400)))) (node (node (node (node (lf 1106053) (lf 810733698323546136) (lf 1106053) (lf 1106053)) (node (lf 100617462112403) (lf 9298122889031309770816) (lf 100617462112403) (lf 100617462112403)) (node (lf 794719) (lf 7231952420594004721684) (lf 794719) (lf 794719)) (lf 3490139)) (node (node (lf 1286289) (lf 117655261069336) (lf 1286289) (lf 1286289)) (node (lf 12416639157) (lf 1004413777510744084) (lf 12416639157) (lf 12416639157)) (node (lf 111830139851395719213236274) (lf 1098993765584617508) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 107215269134360)) (node (node (lf 14429642887) (lf 927837185984806952) (lf 14429642887) (lf 14429642887)) (node (lf 1663051) (lf 1004418178778546244) (lf 1663051) (lf 1663051)) (node (lf 1153060609606975708) (lf 882806687403638840) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 1008905283517022260)) (node (node (lf 2214797329) (lf 7600923348458071916596) (lf 2214797329) (lf 2214797329)) (node (lf 7852498965) (lf 6789149491433807593480) (lf 7852498965) (lf 7852498965)) (lf 3195173) (lf 864770297587499024))) (node (node (node (lf 2483101701) (lf 123151745089560) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412517) (lf 1135026966556016730) (lf 64324987412517) (lf 64324987412517)) (node (lf 9445746397716005191840) (lf 9002893894868871446548) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375473)) (node (node (lf 11745222791) (lf 6641611578635998052380) (lf 11745222791) (lf 11745222791)) (node (lf 8389091357) (lf 122607894986788) (lf 8389091357) (lf 8389091357)) (node (lf 16443662517) (lf 801732000385220646) (lf 16443662517) (lf 16443662517)) (lf 878301993364799516)) (node (node (lf 3959660571) (lf 1008908577555300392) (lf 3959660571) (lf 3959660571)) (node (lf 14832738501) (lf 1099000917913403462) (lf 14832738501) (lf 14832738501)) (node (lf 2056415) (lf 972878681830260792) (lf 2056415) (lf 2056415)) (lf 864793393975787578)) (node (node (lf 417827) (lf 9298122882434240004148) (lf 417827) (lf 417827)) (node (lf 9076798002144061472918) (lf 828737103596027912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506479) (lf 702640714223419408))) (node (node (node (lf 10134560903) (lf 1008905279020367896) (lf 10134560903) (lf 10134560903)) (node (lf 134152768102578) (lf 1135030259722092640) (lf 134152768102578) (lf 134152768102578)) (node (lf 7852564549) (lf 882796790993436708) (lf 7852564549) (lf 7852564549)) (lf 3506559)) (node (node (lf 10134659219) (lf 8264961085922410414108) (lf 10134659219) (lf 10134659219)) (node (lf 11806492703664705568800) (lf 909832139229970470) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2105589) (lf 972868784883367974) (lf 2105589) (lf 2105589)) (lf 107214061027368)) (node (node (lf 10478164982626875818004) (lf 1008923970718318632) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 62128917192721) (lf 972892974609006674) (lf 62128917192721) (lf 62128917192721)) (node (lf 2105537) (lf 8117540277710028996676) (lf 2105537) (lf 2105537)) (lf 1008913531800387648)) (node (node (lf 100067236438178) (lf 112162400763958) (lf 100067236438178) (lf 100067236438178)) (node (lf 138003542139091) (lf 990866690986868744) (lf 138003542139091) (lf 138003542139091)) (lf 3506497) (lf 7600869285471334072336))) (node (node (node (lf 79174032212100) (lf 927847081589604376) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925142) (lf 990866691188293640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7584210991) (lf 101160438923300) (lf 7584210991) (lf 7584210991)) (lf 981891930814890000)) (node (node (lf 99516339626117) (lf 963882480913006620) (lf 99516339626117) (lf 99516339626117)) (node (lf 12027664488512300269574) (lf 882806688410271800) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980598971) (lf 828760193340211250) (lf 16980598971) (lf 16980598971)) (lf 138549404860456)) (node (node (lf 1826977) (lf 8265105211006091182126) (lf 1826977) (lf 1826977)) (node (lf 7852466259) (lf 6567707497755597504520) (lf 7852466259) (lf 7852466259)) (node (lf 3522833) (lf 118754504278096) (lf 3522833) (lf 3522833)) (lf 117660831318102)) (node (node (lf 11745419407) (lf 8265105217603160948794) (lf 11745419407) (lf 11745419407)) (node (lf 6510321693) (lf 7231871355800711905300) (lf 6510321693) (lf 6510321693)) (lf 3244363) (lf 8265006115321614434320)))) (node (node (node (node (lf 1597573) (lf 112160655245336) (lf 1597573) (lf 1597573)) (node (lf 6863008549520194945170) (lf 1008911877164236864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843423) (lf 7748461254658811691028) (lf 1843423) (lf 1843423)) (lf 3408225)) (node (node (lf 1679493) (lf 123152819290136) (lf 1679493) (lf 1679493)) (node (lf 1531963) (lf 1004418175557320724) (lf 1531963) (lf 1531963)) (node (lf 16443662515) (lf 801731996492840998) (lf 16443662515) (lf 16443662515)) (lf 117660831105048)) (node (node (lf 48929945346057) (lf 864790088797028392) (lf 48929945346057) (lf 48929945346057)) (node (lf 120410416455883) (lf 1004423676336767044) (lf 120410416455883) (lf 120410416455883)) (node (lf 1056891) (lf 9002893914660080746552) (lf 1056891) (lf 1056891)) (lf 1135014320561684532)) (node (node (lf 6509830161) (lf 864790092018352180) (lf 6509830161) (lf 6509830161)) (node (lf 65426915254343) (lf 9002758780282980319240) (lf 65426915254343) (lf 65426915254343)) (lf 3326245) (lf 981863889643962384))) (node (node (node (lf 4630814725) (lf 819750793317302296) (lf 4630814725) (lf 4630814725)) (node (lf 7852204085) (lf 8265105228598277226574) (lf 7852204085) (lf 7852204085)) (node (lf 942183) (lf 81371108868116) (lf 942183) (lf 942183)) (lf 3539313)) (node (node (lf 44531361898505) (lf 6715425576528734748700) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389042205) (lf 122609640030244) (lf 8389042205) (lf 8389042205)) (node (lf 7986798647) (lf 7969822193439333613606) (lf 7986798647) (lf 7986798647)) (lf 112161126055964)) (node (node (lf 10537361555) (lf 963875879145439272) (lf 10537361555) (lf 10537361555)) (node (lf 61028331806791) (lf 1004423676739420234) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958079) (lf 1098979471933669432) (lf 1958079) (lf 1958079)) (lf 1008908582051905594)) (node (node (lf 55528894308389) (lf 1008905280094470196) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973401625) (lf 828737105475076104) (lf 5973401625) (lf 5973401625)) (lf 3277107) (lf 864770297587630096))) (node (node (node (lf 13355835527) (lf 864791188308672536) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 1004384089891045384) (lf 1499191) (lf 1499191)) (node (lf 1925227) (lf 990883183660941348) (lf 1925227) (lf 1925227)) (lf 878287698908119056)) (node (node (lf 14161207443) (lf 918836589034422300) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 1004421475300212774) (lf 581699) (lf 581699)) (node (lf 16443449529) (lf 9002956955159259398182) (lf 16443449529) (lf 16443449529)) (lf 102265520603176)) (node (node (lf 14832378013) (lf 123152819290152) (lf 14832378013) (lf 14832378013)) (node (lf 102158438020456222074355730) (lf 1098993765584724050) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 3219847) (lf 1098986069003436100) (lf 3219847) (lf 3219847)) (lf 1135014321366990912)) (node (node (lf 22542605918217) (lf 8265123229802647207990) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191345281055680184474) (lf 8117513223126915891208) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195205) (lf 810727105280507920))) (node (node (node (lf 5033517067) (lf 105560632983576) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558581) (lf 122605478903828) (lf 35737953558581) (lf 35737953558581)) (node (lf 16040714415) (lf 1098979471933243428) (lf 16040714415) (lf 16040714415)) (lf 107212048302096)) (node (node (lf 98966046916740) (lf 8043708243428550230044) (lf 98966046916740) (lf 98966046916740)) (node (lf 13893165191) (lf 972878680957845560) (lf 13893165191) (lf 13893165191)) (node (lf 16846250171) (lf 7969876243231931924530) (lf 16846250171) (lf 16846250171)) (lf 878301994572759086)) (node (node (lf 1826971) (lf 918834391621746740) (lf 1826971) (lf 1826971)) (node (lf 6241804309) (lf 7748299118475156291592) (lf 6241804309) (lf 6241804309)) (node (lf 3490073) (lf 134148204101712) (lf 3490073) (lf 3490073)) (lf 119857707090010)) (node (node (lf 1581231) (lf 963882483328925760) (lf 1581231) (lf 1581231)) (node (lf 139103322218715) (lf 8117315071340380995604) (lf 139103322218715) (lf 139103322218715)) (lf 3457359) (lf 1008918476381487120))))) (node (node (node (node (node (lf 90117) (lf 8265105194513416765456) (lf 90117) (lf 90117)) (node (lf 32439284441139) (lf 8043708263219759530048) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709890863261) (lf 1098959680723828756) (lf 123709890863261) (lf 123709890863261)) (lf 3408215)) (node (node (lf 10537279627) (lf 123158993305624) (lf 10537279627) (lf 10537279627)) (node (lf 31339772715033) (lf 828743701672427540) (lf 31339772715033) (lf 31339772715033)) (node (lf 13577380161132323242064) (lf 1098986069003108388) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 13086556184)) (node (node (lf 5838675991) (lf 8265105201110486532124) (lf 5838675991) (lf 5838675991)) (node (lf 1777863) (lf 891820484734795844) (lf 1777863) (lf 1777863)) (node (lf 68727329366109) (lf 97863783284786) (lf 68727329366109) (lf 68727329366109)) (lf 107214061568046)) (node (node (lf 1826959) (lf 9297978767246163886132) (lf 1826959) (lf 1826959)) (node (lf 7852499033) (lf 801715503818375176) (lf 7852499033) (lf 7852499033)) (node (lf 3359007) (lf 9003002018643323879512) (lf 3359007) (lf 3359007)) (lf 1135030262339436640))) (node (node (node (lf 1204363) (lf 95660598951960) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 1008919579919646798) (lf 1482805) (lf 1482805)) (node (lf 53332555800657) (lf 7305793440084505690132) (lf 53332555800657) (lf 53332555800657)) (lf 3539297)) (node (node (lf 3154239499) (lf 837755296490520604) (lf 3154239499) (lf 3154239499)) (node (lf 1126004372998078618) (lf 1098959680724000788) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16309182643) (lf 945847186716180518) (lf 16309182643) (lf 16309182643)) (lf 89620666974236)) (node (node (lf 84626873552489231146975240) (lf 1135006070465789992) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 129207314768011) (lf 122608834707526) (lf 129207314768011) (lf 129207314768011)) (node (lf 2105595) (lf 972878680488017976) (lf 2105595) (lf 2105595)) (lf 112162401181750)) (node (node (lf 12953329809) (lf 112162266546228) (lf 12953329809) (lf 12953329809)) (node (lf 103367511432038939215052822) (lf 6789203534629336137736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162411) (lf 6641530507245635469328))) (node (node (node (lf 1613957) (lf 963865983540641816) (lf 1613957) (lf 1613957)) (node (lf 7852171301) (lf 9298167932724164952142) (lf 7852171301) (lf 7852171301)) (node (lf 1925283) (lf 8117540251321749930004) (lf 1925283) (lf 1925283)) (lf 3187075)) (node (node (lf 1187983) (lf 7896017197248293535772) (lf 1187983) (lf 1187983)) (node (lf 516151) (lf 105014500868134) (lf 516151) (lf 516151)) (node (lf 16577880279) (lf 7748515307749944885286) (lf 16577880279) (lf 16577880279)) (lf 1008895937198424092)) (node (node (lf 14698111123) (lf 113263388508200) (lf 14698111123) (lf 14698111123)) (node (lf 999912930287337614) (lf 118753631862864) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8657969249) (lf 972885277557784644) (lf 8657969249) (lf 8657969249)) (lf 927847087293972544)) (node (node (lf 10773348927598900822020) (lf 837769593765707830) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15101272279) (lf 882780301003620360) (lf 15101272279) (lf 15101272279)) (lf 3244349) (lf 1134986279256391696))) (node (node (node (lf 1122313) (lf 864793387331960856) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 882780300131205128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16846250187) (lf 5369053220) (lf 16846250187) (lf 16846250187)) (lf 878300893047848976)) (node (node (lf 1220629) (lf 918839887569354780) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 1098969576328912934) (lf 1663171) (lf 1663171)) (node (lf 2056315) (lf 1098976173398310954) (lf 2056315) (lf 2056315)) (lf 117660831105064)) (node (node (lf 221199) (lf 810743597954924590) (lf 221199) (lf 221199)) (node (lf 1089990970954113218) (lf 1099000919121363032) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3211529) (lf 1098987168514834502) (lf 3211529) (lf 3211529)) (lf 13691805808)) (node (node (lf 58827831894059) (lf 8265006138411358617658) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510321755) (lf 828743699055018004) (lf 6510321755) (lf 6510321755)) (lf 3211591) (lf 7084387473004291375120)))) (node (node (node (node (lf 155655) (lf 1134986279256981520) (lf 155655) (lf 155655)) (node (lf 92487031301390908245950482) (lf 8043744292016778559552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1135028616763637916) (lf 7748434233061047418900) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3391835)) (node (node (lf 1679499) (lf 1008919572671741976) (lf 1679499) (lf 1679499)) (node (lf 35737953443865) (lf 891794096455729172) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852679219) (lf 7248412708) (lf 7852679219) (lf 7852679219)) (lf 107214463729688)) (node (node (lf 12282159251) (lf 9298167905236374257692) (lf 12282159251) (lf 12282159251)) (node (lf 1613961) (lf 107757508788287) (lf 1613961) (lf 1613961)) (node (lf 114852675792889672658419804) (lf 9002983983354093436978) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 837768497676632116)) (node (node (lf 2214830097) (lf 837768494254080052) (lf 2214830097) (lf 2214830097)) (node (lf 7852466197) (lf 74774038741000) (lf 7852466197) (lf 7852466197)) (lf 3490079) (lf 810727101253746704))) (node (node (node (lf 1597587) (lf 105557411561496) (lf 1597587) (lf 1597587)) (node (lf 3557187605) (lf 1008923977966157910) (lf 3557187605) (lf 3557187605)) (node (lf 106390194929471083827036192) (lf 7969876226739257507860) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3244397)) (node (node (lf 13892722831) (lf 1008892084880736284) (lf 13892722831) (lf 13892722831)) (node (lf 8389140539) (lf 105014500835364) (lf 8389140539) (lf 8389140539)) (node (lf 8389566517) (lf 7453286337776762372134) (lf 8389566517) (lf 8389566517)) (lf 810737553593761820)) (node (node (lf 84628054252200188107210760) (lf 100063074762792) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 121509793849541) (lf 990900776048754758) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105535) (lf 7969939296925250109496) (lf 2105535) (lf 2105535)) (lf 107214598438966)) (node (node (lf 303139) (lf 9298086853637220974644) (lf 303139) (lf 303139)) (node (lf 9076798002144061571270) (lf 9002812823478508863496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3359023) (lf 918820095554453520))) (node (node (node (lf 4764803079) (lf 864790088797028376) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573461) (lf 1008923971792142422) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852630117) (lf 1098959680724369428) (lf 7852630117) (lf 7852630117)) (lf 3383707)) (node (node (lf 3422724115) (lf 9297969746852769595420) (lf 3422724115) (lf 3422724115)) (node (lf 1564855) (lf 882810541465698342) (lf 1564855) (lf 1564855)) (node (lf 16577896633) (lf 7748542329347709157414) (lf 16577896633) (lf 16577896633)) (lf 1134996726765027356)) (node (node (lf 8043618171440365453450) (lf 1008919572671741992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 62128917192783) (lf 7248535632) (lf 62128917192783) (lf 62128917192783)) (node (lf 17249050849) (lf 7969939303522319876164) (lf 17249050849) (lf 17249050849)) (lf 981890282822516800)) (node (node (lf 88859811120682653817520134) (lf 9298023804341949300790) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 104576584825608357357961242) (lf 8117477194329896861704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408193) (lf 6862999522521609830416))) (node (node (node (lf 9740061023700435124228) (lf 102262098051096) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135801968418983) (lf 1004418174752014344) (lf 135801968418983) (lf 135801968418983)) (node (lf 1639378441399517284) (lf 972875381952888868) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 864780748316999696)) (node (node (lf 3557007381) (lf 864776897878818844) (lf 3557007381) (lf 3557007381)) (node (lf 13758931077) (lf 882803389875388466) (lf 13758931077) (lf 13758931077)) (node (lf 16980599027) (lf 972885277557686314) (lf 16980599027) (lf 16980599027)) (lf 123158389325864)) (node (node (lf 1319063) (lf 1008918478394753070) (lf 1319063) (lf 1319063)) (node (lf 8929206034056095482002) (lf 134148204101727) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3440913) (lf 990907372917112912) (lf 3440913) (lf 3440913)) (lf 113260637323342)) (node (node (lf 1433647) (lf 1135019268766662714) (lf 1433647) (lf 1433647)) (node (lf 6241869853) (lf 972858889278357524) (lf 6241869853) (lf 6241869853)) (lf 3342663) (lf 7600923328666862616592)))) (node (node (node (node (lf 1138821) (lf 819740897712504856) (lf 1138821) (lf 1138821)) (node (lf 133602945179827) (lf 8265123235300205346880) (lf 133602945179827) (lf 133602945179827)) (node (lf 778331) (lf 7305739396888977145876) (lf 778331) (lf 778331)) (lf 3539291)) (node (node (lf 13758603409) (lf 1135024762163740696) (lf 13758603409) (lf 13758603409)) (node (lf 12953526455) (lf 81370236452884) (lf 12953526455) (lf 12953526455)) (node (lf 16577896691) (lf 990910671452045348) (lf 16577896691) (lf 16577896691)) (lf 13691543576)) (node (node (lf 14429905047) (lf 95665028186152) (lf 14429905047) (lf 14429905047)) (node (lf 12175328519692063694914) (lf 972885278027612228) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 140754468946140) (lf 7748515317645549535288) (lf 140754468946140) (lf 140754468946140)) (lf 1008913530995081268)) (node (node (lf 4362346521) (lf 7896071253637961613364) (lf 4362346521) (lf 4362346521)) (node (lf 7852302357) (lf 747672310303211528) (lf 7852302357) (lf 7852302357)) (lf 3227941) (lf 112159849906192))) (node (node (node (lf 4630585349) (lf 7516520472) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412501) (lf 123158993436768) (lf 64324987412501) (lf 64324987412501)) (node (lf 1153045214564941984) (lf 9002902902068126203924) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3457393)) (node (node (lf 13892706439) (lf 6715398554930970476572) (lf 13892706439) (lf 13892706439)) (node (lf 4362510365) (lf 122608700391460) (lf 4362510365) (lf 4362510365)) (node (lf 16980549813) (lf 9002812839971183280166) (lf 16980549813) (lf 16980549813)) (lf 837759151358033948)) (node (node (lf 6107144219) (lf 102262098051112) (lf 6107144219) (lf 6107144219)) (node (lf 120960038027460) (lf 111057050402890) (lf 120960038027460) (lf 120960038027460)) (node (lf 2056383) (lf 9002983986652628320312) (lf 2056383) (lf 2056383)) (lf 878307492936286266)) (node (node (lf 1368227) (lf 8265123228703135580212) (lf 1368227) (lf 1368227)) (node (lf 9076798001593970114710) (lf 7748461248061741924360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522863) (lf 9297861653864642740240))) (node (node (node (lf 11208302727) (lf 98963563118616) (lf 11208302727) (lf 11208302727)) (node (lf 1098979476296319124) (lf 105013293342740) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7852564517) (lf 909818389160312868) (lf 7852564517) (lf 7852564517)) (lf 3539327)) (node (node (lf 10403094675) (lf 819740901605031964) (lf 10403094675) (lf 10403094675)) (node (lf 12953526433) (lf 105014501179430) (lf 12953526433) (lf 12953526433)) (node (lf 17248985273) (lf 990883183661285414) (lf 17248985273) (lf 17248985273)) (lf 98966985670696)) (node (node (lf 10537361557) (lf 117655261069352) (lf 10537361557) (lf 10537361557)) (node (lf 1513262256791076880) (lf 1004421478253002834) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 17248821441) (lf 972885278900027460) (lf 17248821441) (lf 17248821441)) (lf 105564055928896)) (node (node (lf 95668720124038) (lf 8265069186607118663734) (lf 95668720124038) (lf 95668720124038)) (node (lf 121510733439131) (lf 74774039101448) (lf 121510733439131) (lf 121510733439131)) (lf 3522881) (lf 7896017190651223769104))) (node (node (node (lf 1138699) (lf 963875879145439256) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651826838) (lf 1004423672310235144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449731119) (lf 972878680487821348) (lf 7449731119) (lf 7449731119)) (lf 1008895936393117712)) (node (node (lf 810733704834072708) (lf 1008918477186793500) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12027736546106338197510) (lf 1004410481391730744) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846315739) (lf 7969822200036403380274) (lf 16846315739) (lf 16846315739)) (lf 138551552344104)) (node (node (lf 1269911) (lf 8265123225404600696878) (lf 1269911) (lf 1269911)) (node (lf 5973368853) (lf 6789068426640514777096) (lf 5973368853) (lf 5973368853)) (node (lf 3293461) (lf 1098997064119550032) (lf 3293461) (lf 3293461)) (lf 1135024764781297750)) (node (node (lf 16040452263) (lf 9298167921729048674362) (lf 16040452263) (lf 16040452263)) (node (lf 68725987057693) (lf 747678907372978196) (lf 68725987057693) (lf 68725987057693)) (lf 3293515) (lf 864770300809052176)))) (node (node (node (node (lf 1138823) (lf 981870486713761816) (lf 1138823) (lf 1138823)) (node (lf 8929061901273753084066) (lf 9298167925027583557696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827035) (lf 7969822183543728963604) (lf 1827035) (lf 1827035)) (lf 3440993)) (node (node (lf 1679517) (lf 1135030259721961496) (lf 1679517) (lf 1679517)) (node (lf 3959840811) (lf 972858889278578708) (lf 3959840811) (lf 3959840811)) (node (lf 16577880275) (lf 828753594659717158) (lf 16577880275) (lf 16577880275)) (lf 123158389325848)) (node (node (lf 31337759285257) (lf 112162266054696) (lf 31337759285257) (lf 31337759285257)) (node (lf 129206509478091) (lf 122608700719172) (lf 129206509478091) (lf 129206509478091)) (node (lf 1056887) (lf 7969885253729721565240) (lf 1056887) (lf 1056887)) (lf 837769597188259894)) (node (node (lf 6510092321) (lf 9298023803242437673012) (lf 6510092321) (lf 6510092321)) (node (lf 48934106488855) (lf 828737101985300488) (lf 48934106488855) (lf 48934106488855)) (lf 3162407) (lf 1008885487810838544))) (node (node (node (lf 1122437) (lf 837765192095219736) (lf 1122437) (lf 1122437)) (node (lf 31339638464533) (lf 963883577471844430) (lf 31339638464533) (lf 31339638464533)) (node (lf 942187) (lf 1098959680724140052) (lf 942187) (lf 942187)) (lf 3424627)) (node (node (lf 1225023080250851336) (lf 6862999529118679597084) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1423205656265441332) (lf 122610042732580) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 7986667575) (lf 8117396146029278461990) (lf 7986667575) (lf 7986667575)) (lf 927831143905607708)) (node (node (lf 10537361547) (lf 981890277923356712) (lf 10537361547) (lf 10537361547)) (node (lf 100949364644900102929432590) (lf 1098989367538212938) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445859000902036996286) (lf 7969885260326791331908) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 102265521045562)) (node (node (lf 10773132748219717271556) (lf 9298167918430513791028) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 53332287348761) (lf 9002839845076273135624) (lf 53332287348761) (lf 53332287348761)) (lf 3359031) (lf 112159850037264))) (node (node (node (lf 11208417415) (lf 112162400288792) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 122604673597448) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315742795) (lf 91266713174052) (lf 7315742795) (lf 7315742795)) (lf 89619861667856)) (node (node (lf 12013756563) (lf 7600896313666168111132) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 990896932522786854) (lf 614467) (lf 614467)) (node (lf 2105561) (lf 8117540261217354580006) (lf 2105561) (lf 2105561)) (lf 107214866432040)) (node (node (lf 14832345237) (lf 1135030259721961512) (lf 14832345237) (lf 14832345237)) (node (lf 133605361377491) (lf 1099000918718709842) (lf 133605361377491) (lf 133605361377491)) (node (lf 3285391) (lf 7748542346939895201862) (lf 3285391) (lf 3285391)) (lf 113263389204558)) (node (node (lf 31338833174537) (lf 9298167919530025418806) (lf 31338833174537) (lf 31338833174537)) (node (lf 9224371956933029675162) (lf 9002956938666584981512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227973) (lf 9297969740255699828752))) (node (node (node (lf 1171595) (lf 1135012667535654936) (lf 1171595) (lf 1171595)) (node (lf 31339772813353) (lf 860278798225293332) (lf 31339772813353) (lf 31339772813353)) (node (lf 131407344681134) (lf 107757508788260) (lf 131407344681134) (lf 131407344681134)) (lf 1134996725959720976)) (node (node (lf 810733704834072708) (lf 8265069172313467502620) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 14430036103) (lf 1004421476508172344) (lf 14430036103) (lf 14430036103)) (node (lf 16846119099) (lf 9002893911361545863218) (lf 16846119099) (lf 16846119099)) (lf 837765199141748782)) (node (node (lf 1237135) (lf 7896026217641687826484) (lf 1237135) (lf 1237135)) (node (lf 7852417093) (lf 7969660047360073564168) (lf 7852417093) (lf 7852417093)) (node (lf 3522841) (lf 8117540285406610391122) (lf 3522841) (lf 3522841)) (lf 119859854573658)) (node (node (lf 1433745) (lf 1008918479602712640) (lf 1433745) (lf 1433745)) (node (lf 139103053766861) (lf 747678909252026388) (lf 139103053766861) (lf 139103053766861)) (lf 3539279) (lf 112159850627088))))) (node (node (node (node (node (lf 155653) (lf 963849492611383312) (lf 155653) (lf 155653)) (node (lf 32439150206995) (lf 8265069192104676802624) (lf 32439150206995) (lf 32439150206995)) (node (lf 139103322218653) (lf 6789203541226405904404) (lf 139103322218653) (lf 139103322218653)) (lf 3424599)) (node (node (lf 1187979) (lf 13691125784) (lf 1187979) (lf 1187979)) (node (lf 35737953542185) (lf 1004403881905946644) (lf 35737953542185) (lf 35737953542185)) (node (lf 1657395039200723024) (lf 115454224498724) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 95668450738200)) (node (node (lf 3691175955) (lf 8265123215508996046876) (lf 3691175955) (lf 3691175955)) (node (lf 1630345) (lf 1004411581708681284) (lf 1630345) (lf 1630345)) (node (lf 8389566573) (lf 1098976173398556722) (lf 8389566573) (lf 8389566573)) (lf 1135002774548742190)) (node (node (lf 8191210140627507527822) (lf 7084387492795500675124) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241853461) (lf 828737101985251336) (lf 6241853461) (lf 6241853461)) (node (lf 3408159) (lf 1098997064119713880) (lf 3408159) (lf 3408159)) (lf 138549404860528))) (node (node (node (lf 1335435) (lf 98959536488472) (lf 1335435) (lf 1335435)) (node (lf 3825639475) (lf 113263388786766) (lf 3825639475) (lf 3825639475)) (node (lf 106389051217826615441096736) (lf 7453367392674450538516) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3162467)) (node (node (lf 5301985295) (lf 864776894657396764) (lf 5301985295) (lf 5301985295)) (node (lf 137451705688218) (lf 1098983322371915796) (lf 137451705688218) (lf 137451705688218)) (node (lf 9224480056519836713138) (lf 990883183660974118) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212853018652)) (node (node (lf 84628054144109948558278664) (lf 864791188308672552) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8043708269824413548682) (lf 945864779774967878) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105591) (lf 990893079265935416) (lf 2105591) (lf 2105591)) (lf 963877534855512118)) (node (node (lf 15100813457) (lf 1135019268364009524) (lf 15100813457) (lf 15100813457)) (node (lf 119311441748167) (lf 7231925392399170682888) (lf 119311441748167) (lf 119311441748167)) (lf 3244331) (lf 6715317483540607893520))) (node (node (node (lf 13221666949) (lf 1008901980485435416) (lf 13221666949) (lf 13221666949)) (node (lf 7852171285) (lf 1135020364117442638) (lf 7852171285) (lf 7852171285)) (node (lf 1990851) (lf 972858890620960788) (lf 1990851) (lf 1990851)) (lf 3219847)) (node (node (lf 1187977) (lf 8043591149838238384156) (lf 1187977) (lf 1187977)) (node (lf 516143) (lf 860285396503117862) (lf 516143) (lf 516143)) (node (lf 16577880247) (lf 7969876236634862157862) (lf 16577880247) (lf 16577880247)) (lf 1008913529384468508)) (node (node (lf 12550627467) (lf 123158993305640) (lf 12550627467) (lf 12550627467)) (node (lf 1071978770998050958) (lf 122610042732624) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8657969217) (lf 990899676335702084) (lf 8657969217) (lf 8657969217)) (lf 927848738507571264)) (node (node (lf 1368103) (lf 918839889314185270) (lf 1368103) (lf 1368103)) (node (lf 1777879) (lf 9002893888271801679880) (lf 1777879) (lf 1777879)) (lf 3277117) (lf 6641611572038928285712))) (node (node (node (lf 22541666230281) (lf 112162668757016) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730989123407757334) (lf 1004410478170505224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 137454927306954) (lf 828760191729549348) (lf 137454927306954) (lf 137454927306954)) (lf 819744752043212816)) (node (node (lf 29139004497941) (lf 7600923335263932383260) (lf 29139004497941) (lf 29139004497941)) (node (lf 1728707) (lf 1099000915765919782) (lf 1728707) (lf 1728707)) (node (lf 8389615731) (lf 101160438923306) (lf 8389615731) (lf 8389615731)) (lf 119857706909736)) (node (node (lf 188431) (lf 9297969756748374245422) (lf 188431) (lf 188431)) (node (lf 981902380672499858) (lf 122610311331932) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3293449) (lf 8117540278809540624454) (lf 3293449) (lf 3293449)) (lf 138552156643452)) (node (node (lf 10994736881380318601250) (lf 864793390553235514) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 68725987057755) (lf 882786895388770324) (lf 68725987057755) (lf 68725987057755)) (lf 3227975) (lf 8264979093723850162192)))) (node (node (node (node (lf 155659) (lf 85764591550488) (lf 155659) (lf 155659)) (node (lf 92487031319405306755432466) (lf 8265105220901695832128) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1135030266232406172) (lf 7969795161945964691476) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3440987)) (node (node (lf 10537279621) (lf 113257214492696) (lf 10537279621) (lf 10537279621)) (node (lf 11511025036863824265240) (lf 1004411578487455764) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8255332403) (lf 134148203872292) (lf 8255332403) (lf 8255332403)) (lf 102265520603160)) (node (node (lf 14429642899) (lf 1134992876326748188) (lf 14429642899) (lf 14429642899)) (node (lf 1777801) (lf 107758515519556) (lf 1777801) (lf 1777801)) (node (lf 1153060609606975708) (lf 9003001997752602951730) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 963877534721294388)) (node (node (lf 4362346525) (lf 9297996781644673400884) (lf 4362346525) (lf 4362346525)) (node (lf 7852499013) (lf 1098953083654012936) (lf 7852499013) (lf 7852499013)) (lf 3522847) (lf 819734300642705424))) (node (node (node (lf 7158066364012550996100) (lf 13690535960) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852171315) (lf 1135024767532761174) (lf 7852171315) (lf 7852171315)) (node (lf 1153045214564942040) (lf 8117450179329202356244) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342701)) (node (node (lf 11745222795) (lf 85769423487004) (lf 11745222795) (lf 11745222795)) (node (lf 3959857181) (lf 122606686879780) (lf 3959857181) (lf 3959857181)) (node (lf 13724936101522781798452) (lf 801731998506172454) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 878300893853155356)) (node (node (lf 84628054252200188107194376) (lf 1135007169977434152) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 13758980293) (lf 1004423676470984774) (lf 13758980293) (lf 13758980293)) (node (lf 2056439) (lf 9002956965054864048184) (lf 2056439) (lf 2056439)) (lf 1135007172595253302)) (node (node (lf 319523) (lf 8265105214304626065460) (lf 319523) (lf 319523)) (node (lf 8191327264458147414166) (lf 7231952413996934955016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3440943) (lf 7600761199080276983824))) (node (node (node (lf 4765048839) (lf 112162266054680) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 9298167937122211463254) (lf 134702591025301) (lf 134702591025301)) (node (lf 7315693637) (lf 91262283989028) (lf 7315693637) (lf 7315693637)) (lf 3408255)) (node (node (lf 5570207763) (lf 7084369465202851627036) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 882796792805621798) (lf 1564847) (lf 1564847)) (node (lf 2023641) (lf 909818391442309158) (lf 2023641) (lf 2023641)) (lf 1135014318951071772)) (node (node (lf 1286173) (lf 113257214492712) (lf 1286173) (lf 1286173)) (node (lf 53331750412305) (lf 134148203995216) (lf 53331750412305) (lf 53331750412305)) (node (lf 17249050817) (lf 8117513256112264724548) (lf 17249050817) (lf 17249050817)) (lf 981891934036115520)) (node (node (lf 100617059360903) (lf 963882482657837110) (lf 100617059360903) (lf 100617059360903)) (node (lf 104576584825608357357895706) (lf 945830694042075144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440961) (lf 7084360451406527102992))) (node (node (node (lf 9740061028098481635332) (lf 1135009369000722456) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7010591510958326464662) (lf 972852292678778888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1957999) (lf 1098976173398310948) (lf 1957999) (lf 1957999)) (lf 878307490117713936)) (node (node (lf 83417800140907063963435012) (lf 9298023790048298139676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 112163408068740) (lf 1098983324385181746) (lf 112163408068740) (lf 112163408068740)) (node (lf 16980599019) (lf 134148203872298) (lf 16980599019) (lf 16980599019)) (lf 10939662376)) (node (node (lf 1319055) (lf 112161863893038) (lf 1319055) (lf 1319055)) (node (lf 6241853523) (lf 134155384815724) (lf 6241853523) (lf 6241853523)) (node (lf 3457297) (lf 1098993765584617552) (lf 3457297) (lf 3457297)) (lf 1008923975214694486)) (node (node (lf 11142328850567594852366) (lf 8265069188806141919290) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725718605853) (lf 1098959680723779604) (lf 68725718605853) (lf 68725718605853)) (lf 3162443) (lf 7896071233846752313360)))) (node (node (node (node (lf 1204357) (lf 837755296490422296) (lf 1204357) (lf 1204357)) (node (lf 102816485367955) (lf 981890279399964736) (lf 102816485367955) (lf 102816485367955)) (node (lf 778327) (lf 7453313349478921994260) (lf 778327) (lf 778327)) (lf 3318163)) (node (node (lf 1679505) (lf 1008926169741606936) (lf 1679505) (lf 1679505)) (node (lf 12953526453) (lf 122605479264276) (lf 12953526453) (lf 12953526453)) (node (lf 16846332147) (lf 1098997064119549988) (lf 16846332147) (lf 16846332147)) (lf 113262784528408)) (node (node (lf 963870385950048390) (lf 819754091852234792) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12175256455500754599946) (lf 1004421477313478724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139105000128732) (lf 7969876246530466807864) (lf 139105000128732) (lf 139105000128732)) (lf 98966986162228)) (node (node (lf 6509830169) (lf 8043645206227906461748) (lf 6509830169) (lf 6509830169)) (node (lf 1761367) (lf 7969741112153366380552) (lf 1761367) (lf 1761367)) (lf 3260709) (lf 927820693310210064))) (node (node (node (lf 2483200005) (lf 138546786926616) (lf 2483200005) (lf 2483200005)) (node (lf 3825639461) (lf 1135030265090900064) (lf 3825639461) (lf 3825639461)) (node (lf 1153045214564909216) (lf 9002920916466635718676) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3482023)) (node (node (lf 13892968591) (lf 7084333436405832597532) (lf 13892968591) (lf 13892968591)) (node (lf 8389140533) (lf 122608834625572) (lf 8389140533) (lf 8389140533)) (node (lf 138554908754100) (lf 7231952430489609371686) (lf 138554908754100) (lf 138554908754100)) (lf 864780749122306076)) (node (node (lf 3959644179) (lf 1135009369000722472) (lf 3959644179) (lf 3959644179)) (node (lf 1695823) (lf 972888576562495562) (lf 1695823) (lf 1695823)) (node (lf 2023663) (lf 990893080339775544) (lf 2023663) (lf 2023663)) (lf 112162669617210)) (node (node (lf 1466531) (lf 981883682330198068) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 7969822176946659196936) (lf 1777753) (lf 1777753)) (lf 3162419) (lf 810727101253877776))) (node (node (node (lf 13355786375) (lf 1135006070465789976) (lf 13355786375) (lf 13355786375)) (node (lf 134152566751380) (lf 122610311200831) (lf 134152566751380) (lf 134152566751380)) (node (lf 6778560549) (lf 91264834125860) (lf 6778560549) (lf 6778560549)) (lf 107212047581200)) (node (node (lf 12013707411) (lf 9297978754052024352796) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231119008) (lf 945860936248999974) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007257) (lf 91266713518118) (lf 2007257) (lf 2007257)) (lf 107214463729704)) (node (node (lf 14832345243) (lf 1008926169741606952) (lf 14832345243) (lf 14832345243)) (node (lf 1728595) (lf 990907373118521426) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 9002983993249698086980) (lf 3162371) (lf 3162371)) (lf 107215269527616)) (node (node (lf 100066766635142) (lf 9298086854736732602422) (lf 100066766635142) (lf 100066766635142)) (node (lf 120410684874907) (lf 1098953083654373384) (lf 120410684874907) (lf 120410684874907)) (lf 3547567) (lf 8043591143241168617488))) (node (node (node (lf 2885804043) (lf 981890277923356696) (lf 2885804043) (lf 2885804043)) (node (lf 9076653868811560468630) (lf 1098953083654496264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040943823) (lf 990893079265738788) (lf 16040943823) (lf 16040943823)) (lf 1008913528579162128)) (node (node (lf 85771907383428) (lf 112160655933468) (lf 85771907383428) (lf 85771907383428)) (node (lf 12027736550504384708614) (lf 1004418177973239864) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315707) (lf 9002839868166017318962) (lf 16846315707) (lf 16846315707)) (lf 810743601377476654)) (node (node (lf 1269903) (lf 6863008549512073887796) (lf 1269903) (lf 1269903)) (node (lf 6241804357) (lf 7231790284410349322248) (lf 6241804357) (lf 6241804357)) (node (lf 3375385) (lf 120953527566416) (lf 3375385) (lf 3375385)) (lf 1008926174237950042)) (node (node (lf 16040452239) (lf 1135009369001164858) (lf 16040452239) (lf 16040452239)) (node (lf 8389369885) (lf 7748380189865518874644) (lf 8389369885) (lf 8389369885)) (lf 3342667) (lf 9298023783451228373008)))) (node (node (node (node (lf 1204359) (lf 1008892084880637976) (lf 1204359) (lf 1204359)) (node (lf 8929043885775664726162) (lf 1135012667536048192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827031) (lf 8117396136133673811988) (lf 1827031) (lf 1827031)) (lf 3473761)) (node (node (lf 918820095555354756) (lf 138546787516440) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 3959775259) (lf 972858889748545556) (lf 3959775259) (lf 3959775259)) (node (lf 16577880243) (lf 882796790993469478) (lf 16577880243) (lf 16577880243)) (lf 10939662360)) (node (node (lf 48929945329673) (lf 963869282075574312) (lf 48929945329673) (lf 48929945329673)) (node (lf 113813212455051) (lf 1098986069003329604) (lf 113813212455051) (lf 113813212455051)) (node (lf 1007735) (lf 909828285167910968) (lf 1007735) (lf 1007735)) (lf 878304194132918326)) (node (node (lf 10805813393) (lf 927853685504589876) (lf 10805813393) (lf 10805813393)) (node (lf 65426780905495) (lf 882780298319052808) (lf 65426780905495) (lf 65426780905495)) (lf 3309863) (lf 79172353589264))) (node (node (node (lf 10000343173) (lf 864786790262095896) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864357) (lf 8265123242996786741326) (lf 64325255864357) (lf 64325255864357)) (node (lf 106994141370981130044981282) (lf 7969939277134040809492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277173)) (node (node (lf 1225023081257508878) (lf 7084360458003596869660) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 1423205655862738972) (lf 122610311200804) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 2023667) (lf 828753598149492774) (lf 2023667) (lf 2023667)) (lf 963877533110681628)) (node (node (lf 12550643867) (lf 1008911876090232872) (lf 12550643867) (lf 12550643867)) (node (lf 131405532717255) (lf 1099000918181838922) (lf 131405532717255) (lf 131405532717255)) (node (lf 8658067569) (lf 9002902928456405270596) (lf 8658067569) (lf 8658067569)) (lf 1135009371618508858)) (node (node (lf 10773348927599102173218) (lf 1135006070466281524) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6510288921) (lf 882780299124572168) (lf 6510288921) (lf 6510288921)) (lf 3424567) (lf 927820693310341136))) (node (node (node (lf 13355901063) (lf 1008906378532012056) (lf 13355901063) (lf 13355901063)) (node (lf 65424767508531) (lf 860278797419986952) (lf 65424767508531) (lf 65424767508531)) (node (lf 7315742763) (lf 1098969576328445988) (lf 7315742763) (lf 7315742763)) (lf 107212047712272)) (node (node (lf 14161240211) (lf 8264979100320919928860) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 1004423674323501094) (lf 680003) (lf 680003)) (node (lf 2105529) (lf 9002983976757023670310) (lf 2105529) (lf 2105529)) (lf 105564055535656)) (node (node (lf 990879889489084564) (lf 138546787516456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120410953375891) (lf 990910671653404760) (lf 120410953375891) (lf 120410953375891)) (node (lf 3293443) (lf 945864778902536262) (lf 3293443) (lf 3293443)) (lf 113263389466702)) (node (node (lf 31338833158153) (lf 1135007169977909302) (lf 31338833158153) (lf 31338833158153)) (node (lf 9224371956933029609626) (lf 8117540244724680163336) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293509) (lf 6863008529720864587792))) (node (node (node (lf 1269899) (lf 113263388508184) (lf 1269899) (lf 1269899)) (node (lf 31339772813337) (lf 1004393986301149204) (lf 31339772813337) (lf 31339772813337)) (node (lf 62129856946257) (lf 945863679390810148) (lf 62129856946257) (lf 62129856946257)) (lf 89620666875928)) (node (node (lf 98966516703364) (lf 927827292662120476) (lf 98966516703364) (lf 98966516703364)) (node (lf 963883583311200390) (lf 1004423675531460664) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2072701) (lf 9002902918560800620594) (lf 2072701) (lf 2072701)) (lf 878304193596047406)) (node (node (lf 1564823) (lf 8043600170231632674868) (lf 1564823) (lf 1564823)) (node (lf 5570600981) (lf 8117233999950018412552) (lf 5570600981) (lf 5570600981)) (node (lf 3391773) (lf 9002984000946279481426) (lf 3391773) (lf 3391773)) (lf 1135026963804553306)) (node (node (lf 1581201) (lf 112163071852608) (lf 1581201) (lf 1581201)) (node (lf 121510733389981) (lf 9002758786880050085908) (lf 121510733389981) (lf 121510733389981)) (lf 3211601) (lf 7896134284241535614992))))) (node (node (node (node (node (lf 548869) (lf 8265123208911926280208) (lf 548869) (lf 548869)) (node (lf 92484965266054652776169490) (lf 927847083871420480) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1008927827197264028) (lf 7231925398996240449556) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3277145)) (node (node (lf 1286283) (lf 138552156323864) (lf 1286283) (lf 1286283)) (node (lf 35737953542169) (lf 882786897200971796) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990771) (lf 118753162035236) (lf 1990771) (lf 1990771)) (lf 107214061027352)) (node (node (lf 3691175943) (lf 9298140883638609985564) (lf 3691175943) (lf 3691175943)) (node (lf 1777861) (lf 909834883244310596) (lf 1777861) (lf 1777861)) (node (lf 8389566557) (lf 9002956961756329164850) (lf 8389566557) (lf 8389566557)) (lf 819754099167117364)) (node (node (lf 1318945) (lf 918836590645035060) (lf 1318945) (lf 1318945)) (node (lf 7852466245) (lf 74772159692808) (lf 7852466245) (lf 7852466245)) (lf 3440927) (lf 702640708586242064))) (node (node (node (lf 1597579) (lf 100059182333976) (lf 1597579) (lf 1597579)) (node (lf 31339638579237) (lf 1135020369486250062) (lf 31339638579237) (lf 31339638579237)) (node (lf 106390194929471084095537184) (lf 882786896194338836) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3309923)) (node (node (lf 9731956875) (lf 112160655343644) (lf 9731956875) (lf 9731956875)) (node (lf 4362559541) (lf 1098959680724262932) (lf 4362559541) (lf 4362559541)) (node (lf 2007157) (lf 91266713206822) (lf 2007157) (lf 2007157)) (lf 783715955829489692)) (node (node (lf 84628054252200188107210772) (lf 112162400288808) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8634058123378647646346) (lf 972886377539240006) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105583) (lf 101162318168120) (lf 2105583) (lf 2105583)) (lf 1008913531129298998)) (node (node (lf 15101075617) (lf 8265069185507607035956) (lf 15101075617) (lf 15101075617)) (node (lf 135804116164807) (lf 801715505831755784) (lf 135804116164807) (lf 135804116164807)) (lf 3260715) (lf 6862891436130552741904))) (node (node (node (lf 1105927) (lf 819754091852234776) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 8265123247394833252438) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990819) (lf 9002983966861419020308) (lf 1990819) (lf 1990819)) (lf 3391869)) (node (node (lf 1319057) (lf 8264952078723155656732) (lf 1319057) (lf 1319057)) (node (lf 1581247) (lf 801731999512805414) (lf 1581247) (lf 1581247)) (node (lf 16577650871) (lf 882796793678037030) (lf 16577650871) (lf 16577650871)) (lf 89620667564060)) (node (node (lf 14698111115) (lf 13691125800) (lf 14698111115) (lf 14698111115)) (node (lf 1071978770998018190) (lf 120952655151184) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8657838145) (lf 107759387934788) (lf 8657838145) (lf 8657838145)) (lf 963875884313002048)) (node (node (lf 30239724216359) (lf 8265006136212335362102) (lf 30239724216359) (lf 30239724216359)) (node (lf 1843417) (lf 891787498379329544) (lf 1843417) (lf 1843417)) (lf 3350935) (lf 918829991159250960))) (node (node (node (lf 79790579942186610048679940) (lf 963872580610506776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101717107957927) (lf 74773166686216) (lf 101717107957927) (lf 101717107957927)) (node (lf 13429788193594314408036) (lf 882803388063301668) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 878301992559493136)) (node (node (lf 1946361877) (lf 8043645193033766928412) (lf 1946361877) (lf 1946361877)) (node (lf 1613893) (lf 122610311200810) (lf 1613893) (lf 1613893)) (node (lf 8389615707) (lf 972878680487821354) (lf 8389615707) (lf 8389615707)) (lf 119859854393384)) (node (node (lf 86441664369572614215221262) (lf 8265006131814288850990) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1089988771729391762) (lf 1098999263142862940) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3326217) (lf 8117540281008563880010) (lf 3326217) (lf 3326217)) (lf 1008919577168183374)) (node (node (lf 10994736874783047434250) (lf 9298023806540972556346) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53332555816989) (lf 81369229459476) (lf 53332555816989) (lf 53332555816989)) (lf 3260743) (lf 9297996761853464100880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783712100156669976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816619602099) (lf 963875880890449984) (lf 102816619602099) (lf 102816619602099)) (node (lf 1826911) (lf 9002812830075578630164) (lf 1826911) (lf 1826911)) (lf 3473755)) (node (node (lf 1187973) (lf 1008923970718318616) (lf 1187973) (lf 1187973)) (node (lf 106115288719541) (lf 909808494965243924) (lf 106115288719541) (lf 106115288719541)) (node (lf 7718199347) (lf 972892974139195428) (lf 7718199347) (lf 7718199347)) (lf 105564055535640)) (node (node (lf 12282159239) (lf 810743593928343592) (lf 12282159239) (lf 12282159239)) (node (lf 118760544960648) (lf 945863680263340100) (lf 118760544960648) (lf 118760544960648)) (node (lf 140754468946164) (lf 1098976173398786098) (lf 140754468946164) (lf 140754468946164)) (lf 981891933230809140)) (node (node (lf 6509830173) (lf 918839889179967540) (lf 6509830173) (lf 6509830173)) (node (lf 6241689621) (lf 747672307753074696) (lf 6241689621) (lf 6241689621)) (lf 3178789) (lf 837748699420622864))) (node (node (node (lf 1409359877) (lf 117653515862040) (lf 1409359877) (lf 1409359877)) (node (lf 29140480991253) (lf 1008926176989413466) (lf 29140480991253) (lf 29140480991253)) (node (lf 1013431976714764448) (lf 882786898073387028) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3285391)) (node (node (lf 13892706443) (lf 1134992876326158364) (lf 13892706443) (lf 13892706443)) (node (lf 8389091381) (lf 122607492284452) (lf 8389091381) (lf 8389091381)) (node (lf 16980549875) (lf 8117369124431514189862) (lf 16980549875) (lf 16980549875)) (lf 819744752848519196)) (node (node (lf 1269787) (lf 864793387331960872) (lf 1269787) (lf 1269787)) (node (lf 14832738507) (lf 1098987168514957382) (lf 14832738507) (lf 14832738507)) (node (lf 2056431) (lf 8117540271112959230008) (lf 2056431) (lf 2056431)) (lf 1135014320695902262)) (node (node (lf 352291) (lf 963869283820683316) (lf 352291) (lf 352291)) (node (lf 9076798002144061571222) (lf 7453313342881852227592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3457327) (lf 8264843985735028801552))) (node (node (node (lf 9597689991) (lf 963869282075574296) (lf 9597689991) (lf 9597689991)) (node (lf 101167217918100) (lf 9298167939321234718810) (lf 101167217918100) (lf 101167217918100)) (node (lf 7315693605) (lf 801731996492808228) (lf 7315693605) (lf 7315693605)) (lf 3441023)) (node (node (lf 5570453523) (lf 918834390011133980) (lf 5570453523) (lf 5570453523)) (node (lf 1581121) (lf 891817740720455718) (lf 1581121) (lf 1581121)) (node (lf 2023609) (lf 945847186716491814) (lf 2023609) (lf 2023609)) (lf 95668450738216)) (node (node (lf 2214830101) (lf 1135020364117164072) (lf 2214830101) (lf 2214830101)) (node (lf 62127843434513) (lf 134155384815696) (lf 62127843434513) (lf 62127843434513)) (node (lf 2105569) (lf 9002956971651933814852) (lf 2105569) (lf 2105569)) (lf 1008911880586788928)) (node (node (lf 819750800901554310) (lf 1008918478931623990) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510733439179) (lf 972852292208951304) (lf 121510733439179) (lf 121510733439179)) (lf 3473729) (lf 918833289694183440))) (node (node (node (lf 9740061028098951421956) (lf 112163071459352) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 9076653869361651925158) (lf 1004421473286946824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7584211023) (lf 882806686598234148) (lf 7584211023) (lf 7584211023)) (lf 112161125957648)) (node (node (lf 99516339626131) (lf 927853683893977116) (lf 99516339626131) (lf 99516339626131)) (node (lf 1630279) (lf 1099000916571226162) (lf 1630279) (lf 1630279)) (node (lf 16980599003) (lf 990910671452045354) (lf 16980599003) (lf 16980599003)) (lf 13087146024)) (node (node (lf 1564833) (lf 8265069182209072152622) (lf 1564833) (lf 1564833)) (node (lf 5973368901) (lf 666607514057605128) (lf 5973368901) (lf 5973368901)) (node (lf 3490065) (lf 990910671452045392) (lf 3490065) (lf 3490065)) (lf 1008923977362178134)) (node (node (lf 11142328850567594819598) (lf 9298086856935755857978) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8389402717) (lf 6789149498030877360148) (lf 8389402717) (lf 8389402717)) (lf 3195211) (lf 8043645186436697161744)))) (node (node (node (node (lf 1335429) (lf 864776894657298456) (lf 1335429) (lf 1335429)) (node (lf 133603213615283) (lf 9298140903429819285568) (lf 133603213615283) (lf 133603213615283)) (node (lf 778319) (lf 828743700665794580) (lf 778319) (lf 778319)) (lf 3375457)) (node (node (lf 1286277) (lf 1135026961187029016) (lf 1286277) (lf 1286277)) (node (lf 105565532897460) (lf 945837291984273428) (lf 105565532897460) (lf 105565532897460)) (node (lf 16443662547) (lf 134148204101668) (lf 16443662547) (lf 16443662547)) (lf 117658683621400)) (node (node (lf 13745439023113) (lf 837768490630152232) (lf 13745439023113) (lf 13745439023113)) (node (lf 12175328513094792527882) (lf 990899676537126980) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140754468896988) (lf 8117450199120411656248) (lf 140754468896988) (lf 140754468896988)) (lf 107214464221236)) (node (node (lf 4362346513) (lf 8265006135112823734324) (lf 4362346513) (lf 4362346513)) (node (lf 48934106587207) (lf 747672312182259720) (lf 48934106587207) (lf 48934106587207)) (lf 3309861) (lf 963849490866044944))) (node (node (node (lf 4630683653) (lf 810743593928343576) (lf 4630683653) (lf 4630683653)) (node (lf 3825639445) (lf 138552156323952) (lf 3825639445) (lf 3825639445)) (node (lf 942181) (lf 972858889278717972) (lf 942181) (lf 942181)) (lf 3506545)) (node (node (lf 1187857) (lf 918829991964557340) (lf 1187857) (lf 1187857)) (node (lf 8389140509) (lf 14965932068) (lf 8389140509) (lf 8389140509)) (node (lf 7986896951) (lf 828753596270444582) (lf 7986896951) (lf 7986896951)) (lf 878307490923020316)) (node (node (lf 6107389979) (lf 112163071459368) (lf 6107389979) (lf 6107389979)) (node (lf 44535523139655) (lf 990902975072010314) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023647) (lf 9003002001051137835064) (lf 2023647) (lf 2023647)) (lf 927843788759089210)) (node (node (lf 29139809902597) (lf 9298140896832749518900) (lf 29139809902597) (lf 29139809902597)) (node (lf 6510288983) (lf 8117396129536604045320) (lf 6510288983) (lf 6510288983)) (lf 3227955) (lf 837748699420753936))) (node (node (node (lf 11208351879) (lf 837769590141796376) (lf 11208351879) (lf 11208351879)) (node (lf 134152768102548) (lf 666607518017028104) (lf 134152768102548) (lf 134152768102548)) (node (lf 6912794663) (lf 972868784883023908) (lf 6912794663) (lf 6912794663)) (lf 734172510832263184)) (node (node (lf 14161191059) (lf 7084387479601361141788) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 972882534013272102) (lf 565315) (lf 565315)) (node (lf 2007225) (lf 1098969576328790054) (lf 2007225) (lf 2007225)) (lf 107214597963816)) (node (node (lf 10805813397) (lf 119854284357672) (lf 10805813397) (lf 10805813397)) (node (lf 6107619411) (lf 122609640243282) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 9003002007648207601732) (lf 3187075) (lf 3187075)) (lf 1135012670153392192)) (node (node (lf 31338833174565) (lf 8265105215404137693238) (lf 31338833174565) (lf 31338833174565)) (node (lf 9224371956933029675210) (lf 7969939270536971042824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178821) (lf 8264952072126085890064))) (node (node (node (lf 2885902347) (lf 1008911876090232856) (lf 2885902347) (lf 2885902347)) (node (lf 1515577) (lf 1099000913752653832) (lf 1515577) (lf 1515577)) (node (lf 16040943791) (lf 101162317971492) (lf 16040943791) (lf 16040943791)) (lf 89619862257680)) (node (node (lf 98966516703378) (lf 1135019266753396764) (lf 98966516703378) (lf 98966516703378)) (node (lf 14430101703) (lf 972882535221231672) (lf 14430101703) (lf 14430101703)) (node (lf 16846250203) (lf 882803388868755506) (lf 16846250203) (lf 16846250203)) (lf 819750800632234030)) (node (node (lf 1564827) (lf 7084369478396991160372) (lf 1564827) (lf 1564827)) (node (lf 7852499027) (lf 666607517010395144) (lf 7852499027) (lf 7852499027)) (node (lf 3424537) (lf 1098999263142838352) (lf 3424537) (lf 3424537)) (lf 1008926176385433690)) (node (node (lf 1071961176664227982) (lf 927853686309896256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709890977997) (lf 7969741118750436147220) (lf 123709890977997) (lf 123709890977997)) (lf 3359055) (lf 927853683088670736)))) (node (node (node (node (lf 1335431) (lf 85769423388696) (lf 1335431) (lf 1335431)) (node (lf 8929061900174174208146) (lf 963883583645859918) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827023) (lf 828743702544842772) (lf 1827023) (lf 1827023)) (lf 3490145)) (node (node (lf 3154255887) (lf 810733698323644444) (lf 3154255887) (lf 3154255887)) (node (lf 104466155454618) (lf 1004421474092253204) (lf 104466155454618) (lf 104466155454618)) (node (lf 16846315731) (lf 909818389160345638) (lf 16846315731) (lf 16846315731)) (lf 13087146008)) (node (node (lf 48932092846101) (lf 1008905279020367912) (lf 48932092846101) (lf 48932092846101)) (node (lf 129207314784459) (lf 1099000917779185732) (lf 129207314784459) (lf 129207314784459)) (node (lf 974959) (lf 7969903268128231079992) (lf 974959) (lf 974959)) (lf 864791194952532022)) (node (node (lf 12953329821) (lf 981896881033134132) (lf 12953329821) (lf 12953329821)) (node (lf 103366625961301253300994070) (lf 74772159741960) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3375401) (lf 1134986279256260624))) (node (node (node (lf 13221568645) (lf 112161863352344) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864341) (lf 9298140911126400680014) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990891) (lf 8117513229723985657876) (lf 1990891) (lf 1990891)) (lf 3252619)) (node (node (lf 10035389081661512728584) (lf 918833290499489820) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 532543) (lf 134148203995172) (lf 532543) (lf 532543)) (node (lf 2023639) (lf 9002839861568947552294) (lf 2023639) (lf 2023639)) (lf 981874339434151964)) (node (node (lf 14698127515) (lf 105560632983592) (lf 14698127515) (lf 14698127515)) (node (lf 131405532684431) (lf 115455096930384) (lf 131405532684431) (lf 131405532684431)) (node (lf 8658067553) (lf 9002920942854914785348) (lf 8658067553) (lf 8658067553)) (lf 112163072270400)) (node (node (lf 10773348921001831055364) (lf 7600896327959819272246) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1549291054346977304) (lf 7748515291257270468616) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3473719) (lf 1008885487810969616))) (node (node (node (lf 13356032135) (lf 100063074762776) (lf 13356032135) (lf 13356032135)) (node (lf 31339772698647) (lf 747672311309844488) (lf 31339772698647) (lf 31339772698647)) (node (lf 7181262891) (lf 101158828195876) (lf 7181262891) (lf 7181262891)) (lf 783715955024183312)) (node (node (lf 14161436819) (lf 837755300114546716) (lf 14161436819) (lf 14161436819)) (node (lf 1614019) (lf 105014501408806) (lf 1614019) (lf 1614019)) (node (lf 1777849) (lf 990883184735125542) (lf 1777849) (lf 1777849)) (lf 107215269134376)) (node (node (lf 270359) (lf 918833291707449390) (lf 270359) (lf 270359)) (node (lf 133605092909203) (lf 1004423677678944344) (lf 133605092909203) (lf 133605092909203)) (node (lf 3318163) (lf 972886377069412422) (lf 3318163) (lf 3318163)) (lf 123158993854560)) (node (node (lf 1333096278779019272) (lf 918839889582620730) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 9224371956382669815962) (lf 9002983960264349253640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342661) (lf 7084369458605781860368))) (node (node (node (lf 1663115) (lf 117661435084824) (lf 1663115) (lf 1663115)) (node (lf 35737953558569) (lf 122605478952980) (lf 35737953558569) (lf 35737953558569)) (node (lf 70926084186193) (lf 972885277557686308) (lf 70926084186193) (lf 70926084186193)) (lf 107212852920344)) (node (node (lf 1237015) (lf 9298086840443081441308) (lf 1237015) (lf 1237015)) (node (lf 1630405) (lf 1098979471933562936) (lf 1630405) (lf 1630405)) (node (lf 68727732084845) (lf 9002920932959310135346) (lf 68727732084845) (lf 68727732084845)) (lf 878307492130979886)) (node (node (lf 1826967) (lf 8264961099116549947444) (lf 1826967) (lf 1826967)) (node (lf 7852417045) (lf 9002677715489687502856) (lf 7852417045) (lf 7852417045)) (node (lf 3490077) (lf 9003002015344788996178) (lf 3490077) (lf 3490077)) (lf 123156241973344)) (node (node (lf 12886327440) (lf 1135019269169315904) (lf 12886327440) (lf 12886327440)) (node (lf 139103053766813) (lf 828743699055067156) (lf 139103053766813) (lf 139103053766813)) (lf 3277139) (lf 8265069165716397735952))))))
set_option maxRecDepth 524288 in
private def p20442 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159a2aec6150ab918ce31a86328bf318d42fc45af8c6a16ba248c6410921181632086048c771924323460b8c92182a2b0c64b0ac1182632586088c03192c30045f78c9617da2ddc64b0b7518be317863c8c0f18bc30345c58c5e17122e0c62f0b8117c631f85f08b8718fc2e145fd8c8a17f221ec6430879155632185548a43194c29046278c9a1482312c6510a4116363278520892318ec248443d8c4a10f22c5c6270879059e2c581668b1316240b345878b1a059a2c1c58702cd15862c18166801f1584007455d8aba003a2aac555001d070e0d5844b03850f2e20983ca874310541d0439f882a0e7a1d1c41507450cee20b833a862b0b6c18a431385b60c4a213c411084d109620884249987066c6614e35859238d216ac2c705a938860d98e2085db0b7c1764e2985ca38a2700c1991c0137562a38dd49c23117c7084deb85c637aa192c2e3064937ce2518df29b9f0b646e74d9587fe36520fbc2cd03ed0d2620f83489b0f0b8c6c343d788360f5a194c2e3065136460da8d908687107c1a14341883e0d021a3c41f068d09be165826e84e70b2c1394275859609d21b1c2e506c5390e16482a0853f0b2414f41d58366075210cc1b5043108760da821c86d70b941b5436585ca0d920e7c1b3039d0ece20e83b2876310741d843af883a0eba136c2cb04d909c61658270844306d4110421b836a086a10fc1b5043d0bf617082fc864f0b8c193436985ca0da21d5c41d07550eb620e83ac8863106421843df88360f7a1edc41b07b50f6620d83d887bb106c1ee4d8d85c63632217c419085d10b620c842c886710642194e3b85c238ea70fc2e51c3d36c620e8db09ba706d46e94dbb859636ea720c0451b4538fe0938e2b8c3615de320857698df31bc1c98c788b0b16140b34cdd97e22ff466e8389199116f632085bc97eb2fd47154e3d9bd2167a71dc05f05f938e605880ad005933160108de6998710442a3842697ef2fdc1b8838b070e30a25fbcbf706fe0dec6154bf7987a0e4c6a5436785ca0d9a5f8cbf1198a0e4c5fb4bf187160e1c5f84bf59c722fd41c98cc29c730dfc1bd8bf09c6f0dfc6a645818baa1602274c13709d20d5c1e54e3589e20a82215c411085538ce208818f07e2109a718c03d00e138be6188d5506e6353a716cc491aae0df46bf436789460d9a715cbfd19b20df4664436781be0d9a176c04305d90a8e16482a29c53035c1b44e27803200840384e25807a03d4711c01d00e1388602981d49c3f106c20e8362841706c41054e1d85ca035c1b34e1b9c362f641b98bdc9c370e141bc8bd685ab153416a4d3f85ca0d9a2b2c6150ac917b669e8d3f066e35220e8c1b303a116ae04f82c308e2150c1a88ddd090a17b42d54e19813e07ba152c2c90549385e16484f10549385623b84488abf0b6c22f855f1c21384e164849509320a82708c1af00f207a22eec6150bb915ce30a85729c1f0b1c2a981a705a938362a984329c1715342894e0986a2150c703c4711c0b1874701c6350c6612120f6c471058a027c0f64e018822150c1a884288a2f026c04880870a2e015c0164dff85ae11341744dfd889614142354dfb8bfe163a6fcc4eb0a9214ea21ac553086937de26784dd0a75079e03c81e68b6b190c2da44358832069c21a4cb5996a07740ed8c50996b32d40ec8c6e99033204229844f1ab13206640844b190537d66fa8d4708a235e26fac44b089a35226f9c0df06d5158e2b185d89bab0afc6ea4df180660ba26f7c2e100b202d417e41d38366017c0f981d29bdb099c6c9432580fe0c926f5c13f02760c923fbc35106961fda6f4c64b0b5515f6324857c89db17b42fb44eb89da13ac2244de78366074a6c9c1b31b2537960ec8c8a9bc70b1c16a4de189de0ffc2894ddf88e212126eec471038e07ba1a2c41f016a0d126edc411033637542148dd98ba2187e310861e9baf0b0c13f8dd583360b426e9c4a301be08726e8c28b050627126e7c457009a0bd26e6c1d91b9706fc6e4c06b0b2316442b1c6450ac5371e63982431a65371631585929b8718043258574837b06ac0de4dc188b611a26dfc1ab0387090c0e14dbd88ba11a26dbc2e908d6176c315c63f0c55168e6db85a29b77131c08982709b7306ac0e14db78c86175a6dac15b01e90bb619882ec9b67114c12381c29b63131c08983ae81fb1324268853a81ef03f400a80f69b5f106421a44db899a136c29d4dad9b5203ca6d5c45b08d536a606980d103090d1623c83449b17107c23c83488a2f054c0ab8087030a03446c545158a2a148c28b4d8b83660274016815302ae362a6c7c05d005916a60da824b1b1d001e00380030b51369e20f83449b4b16742f4c6150bd117b632586308bc3190c2f645578aae17826d1c2df05d9318622e845b18c117fe32185a28bc715642f7455b8ab617fa2dcc55b0b7115662ac85e28b53116c18b455f862e157c2d44da188d6367e2f686430c5117ce29e84848b6f035407d455f8abe17ca2cdc6430b3516962db863f0b4936760608d9b8c3a15b631a856c9b330434088802c9b2f043c085802c9b2b13bc09f83da9b27017c0ea4d918492035410e4d8f81aa126410e4d8d827604fc19341bf835606fa632cc650472089411a8c6c98cb3634116824318c9363663c822919e9362e02d81849b0f010c6c34d89808203ea6c3c32d05d9) (ReplayFast.packedGroup 6 0x2242774c18f1dcf38141ac4ee58a8a11bc0cb834f0b9f173c1684ee38a860d447028e008b9f380c2e7406f8bba01ba770c41d08363b7a70fc4971c3d3b7e06b83649be70b946f94edd89f605241524eb1856e0ac4431481b90363ac440e41c9809a07225b8cb71046208cc5b74b7196e2091c5c14edb89de0f5a76cc4bf075517560d585d49daf04fc1ef4ed584623022768c26703a9170e278850e8767131c1d945b99b720af42e185928b4f033c114820d1da236e221bc0350536032c0f485a70bfe16e42c7820d086e36e2769c455007236e2768c5b50b1d3b2608e806c9d8f0034106446b88ba11aa761c62b1bf93b062cd81c89d7b0054011809c9b6b01046da4dc5859a0b1c0ff4da19b8a11a2570c07908be0cdc18b4adf812a07fa56dc29b1d81178e2f1831695a7164475e4ad1892e34fa567c50915b52b2e24b8448958b168c17449159d862452561c01101f105be01c816e9557004400e80f882df05bc0e04a7b8096046c03644a18aae175c308430189420ba2066c3010199297622f831692eb00446d145dd8b2206fa180c2cb059a0742066c0cd14f617745658e4115562b7c2278ac3158a36842ee8acb155625d456f8ac3065a2b440188a5d00062b4c18b833706022b3a4bacadf0bba2b2c555897504460cb45688ac515b7113c6dc8dc51b552b16562850915b52b5e3158ad58a1211aa564c01b01392b16555897504462b141848aca958b033453d8e410bba0cc456545dd955625d4299c2230613115401c8db902df165c2ee82e8819b03347698ae0819b0334555803512ea088c299852b02de05dc5628ad515b60e3c1c28acb15ae0c2456485970ae603b41f883eb1b0e0f74219889495ab3b1c26c80e312ea0bb456a4ec795ae0e241768aca95ab2b2c1be8ad51da2093a564ca5d155625d41118ebd03ba135c5644ac59d9204741c48ec714b9033606680cb15aa3b445624ed387160e4c56b830715953b4616482cb1d9f037c25182209d9b010c6d14ac388ba2b0a765c62b08cd3b06001800503d21694106498d8552263274fc15b1b1122ee45e88bb0556232a733c0d701f125d616482cb12ea2b1410d8dd31d3e126456a8a7b06fe2b824bacaab05960b1c7608e6705960b244ba829b15853b2626a8ad69d8f0c2c5654e6785960b1c14b8e67058e3b0c5644ec5892e38a2761cec304fe0a0c4254ec3904a0a0448c4e679cce2b1416582c715563b0611382971591399e16482cb04363a7c24c8a7b15c2091c55544a19cce06fa24ec4a109393afe60b8d29048e31c275ec03503753aee0b983de9b1f061406c8d8e9d73153c27040a7814e02a40164eb78a9e3ada73fc54b1cfd38be71782d08c2b069c30a4eb7834210c275ac1a51b5d04ee0cc834d02753ace6cb802d042209c21d9c113076539ae0ca8e6a9d630f944104eaf832a04aa06cc0dd01b20612756c03d01e92736080810313993aae09e82a49d5304fc18f83dc9d4f11e405a83469d4b011407c4e738a7a0d441f78e729d470d442a183f11ce53a866cd80bc8b13162405e45838b0615dc0914e9f81aa086274ec11307613a6e17282e307b13a6618c8e989b6736cc05f4e998a46149c1ee8e9782ea369a74ac5770b053a4e0ba83dc9d230ef46614e8f89f20a922c5c03d0b1600b2746c03d1d17162c0384e898aee17341684e8785f20d0a742cda901f13a0e0a482a29d030d5c1cf4e7f880210ca73ec0e702a139ee30586189cf3064473bc065017d04ee05080bc827304e409d802c8b1315b42c44e758a4a14b42894e739c0e380224ec49d0a7539c62c78db88c9b027c238864c9cdf0fcc736c53f06b1393e09f8e4e9cd710ac715812a9c1b152c2008e0c9cd315dc2b54e678b32177a732cd9b0855398e6f485689cc3376c0954e5f9b2e09ca72ec4fb07bd396e047808500590e8e25d8109074515f62be85849cb3014c6f34e57820604aa72ac13f07b9394e09983ed1ca3139c1e64e4f86320f72726c3190689392e0d084030865392618c8e47829213ec1ee4e4585ee0d0a2bdc1250af6184a717c56f0ba136fe2a18dbf1bbd38662a18df188de37c424246398ba618e2706c1a5086537c66db842a9bb715e42e84dd78266139c6e6c357079536fe1ac8db78c3e18da6d9c5f70ad111ce23981ee9b3b02fc32584848ca738046cd80be8ca306846d7458b809e01440c2455d8aba162a327c3511b3a3802312c1670c49193605e84830c9715c431c464985ee0ec2323c0a1017d191629f83f3084d190e06f84a3043d03ee008801d01f5145e02085168c830b5c6db463f8062373231ecbf71c5d18d615f8dda89d3104c274455f80f2157a310c2c51c310a8616682a08c2b1064706461185ae37c20f3c45f03cd175601a8db28853114c6df42078a8e375a0d8c1b1040d06ee0d581ba85a30afc16841e5835e07920f4c1af03d10d66208842885eb0b6417a4265858609920e5c1ad039507260d681c883df0b140f7431785b60c5a131c2c304c509861618260838306ac0e0420d83620832104c1b104110ba616b82e885e30b6417842f385b20bca16ec2dd06b10f3620983cc8793104c1e445878baa161a2e9c5d50ba516ce2ea85b28af717542bd45718baa15c20b3c62102cd15fe310857e8b8f1884308456f8c4215ba2bcc6210af1003e2e3800e8b33171c2cc45678b8e)) (q (ReplayFast.packedGroup 6 0xee44a844838a86120c1ac4b978966143a31cc639128d249e41689370502249a5c5cb9718ee3fac5c54b97997a3fac0eb8b96997b2ee40ec8cbc9fd707740ed8c5a9bcb0474034494399aa37945e94639928a0d2c4a144818c72120252ec07914b93fa61b983851afd3f9e1c5838306e230fa5bac38b16e93f960ee81d9197d31760ed8c5c9fc70dbc6484fe1982230841bd8c189fbf095c7e282508b23095c133825480d300c403485911b713f760f98de687530ea41ef4bdb97b60e4c1be8d2c97b734641bf8d1296f32f6c5ba8b7906f62dfa5edcfdd07260df45ed4fdd978a0dfc5df4fdb86fa32427ecc0411f2d3f5e63e8be506fe320a6e4c1d91b913f565da8c7303b232e2773c5431dcd32de5e78c8703b23342638cc71172732dc5c98b86996f076c0ee8c5498e332dc63881d917612e4e0eb8b929b9301242278dc89fa72fac08d8c729b9300c46e481c09fa30dbc1c38bda9f4b128c7d24fb9889a32027c1cfb91f053f3e29785270a253e362a18e049f073e347c14fcd877a20627e5cc3f06f630b27e4c54505a13f1e22a83009f8b035407a4fc38d860aa439c4fc1831239f2240c54509013efe25984e09f7b0c641a14fbb85c20b7c1874fb99f1a064c0c6881c9f6f3edc15582b711b93ede4f982a912153ed6273813307da0f2a7d9c7a70fe91f8e02681ca8c770ad431d47a78f4e1ea415887e29f630ab415788ec8b7f16bc2df4faf857227ca3d3c2ab056e1e9a7d6c24118753eae0c981890f513ea61f288e69f4f03d412749e5833610aa31dc2af13c9142e31d850a9f4b037c1b44f7d841e3df41514b7196e236ba7d1c35113f93e860b484329f3f005c012809c959300445644f9d88ba19027c5cbcf1f16348a7cdc8e913c60ac450d4f99855623624f7c2a913dd3e5e06b80f49f2b04041304f93893208727c8c0ab068502a605480609f1f012c6e5c0311b9506ee0188dc903753e360cd818f032a205a7c5c11b186d3e261158cf49f0f287447582b113c93e1647683e7142d3d767b28f5c91c30a9c15982b511c13e0e43b818911d101be227806e9f0327f44fd834b13ed01f603e807b03093dfe40e80eb10a13df60b982709ef7008c07a4f37842e3cda7bcc1b504e93bae29f8eea9eef035474f4f75887e11ea7b9c16b075d3a0e10b8e829ee309c4137810f1bcd3dbe0808e3e9d6b0f1c75a4eeb832a0ef407483ef1dd53db610782a29ed706cc0da826e9ed310546eb84e70c4f182c3134e2b842e0a8a212c3f101ce109471581249ecf010407a4f6585ca0b841d54f63842609c27b0c245192931ae1198c6a9c7f0ef40ca80e71c7e38ca7afc5270a6a12c414884e09ebb36641d84f5187623d441d54e55832a04047ae43ff87fe39527aece3f084936ee1078dba8227044c13a4f5b834e39fa79cc10907413b5607380e911911efe0ca81910f7d31a676a8c8d17ce08cc634412d825a3ce27acc05506853d5e29f83ef084d0f6e0b483da9eab0d5c1d04f5387823a727a8c10d06d13d3e0808e6a9e9b05cc13a4f4b9bb61a627a4c543085501be018806e9d2b3a540934d378a12141469b4f47829205041b44f45822609ca760cec10b1d0c0601c83009d973b2c2c941c988ae07225b8c16b0761172e30585ca825b2dc45bf822f175504a6096815f0251000600082e8935326a43ec834d13711ef63e087bd1e870d2c3df4f4180b6075279fc833127e0a044954f3d90660ef44ac450d87f6143279dc05f1bcd3ce65b88b8c9e3f281c1a68a1881cb039478f45e980a6014413a459d8b3a17a46e745638ac6184279bc13d0545145e0d985168b4f123c2d34437845610da320c44d0c813cbe2618f2e8c6b066431a4f35889a36aa6ebc3eb1bad37761628ddc9e6711547994ea987fa3aa2737c18f1cdd393e1fe8e4e83cf06bc0f34d9588363652799c03905d11cf67998f350e7a0aa43654f3585560adc3594f338e621d5c15886b49e630f3c1934f2f888e11146cc802d05f60ec2748c3e31d213cb618e80af06853a762638e9c9e5704fc1ed4f2980b20612793c29103a13b5676a822f048e341276aced518753c9624e821e8d33064c09346978d2e1a642244f23831a065c0c987869e433c8407580e710953c8640b80e911793c7e1ab83eb187d3a8623a84489d330fdc18c8e99086605a40b683dd0a5e369a31ac09f06a23a8470045538a8e18d219dc0a1069e11bc19d4431834e154c2184f1d833e378a78ac46f1dc520161b9838b07123c5458f47fd8ffa0d2c4024f1b8c46174c6ea4f19848e08cc5574f1787ca221a78ace1f16213c4e01d8f089e2300740ea4f0f8bd2165a53dc02f14f53bde20e841f1ded3c3641883b7105d3c2e22d8dfc9e13014c78245dd8bba01b2783c24901aa010407c4f05818a01c2781c23504522ba2780c26704353bfe20d841f00fe0ca277ec41b083e0cb4192464f8332193a31fc0490c7d3bee19b8eec9df300f471180f89def2ab471d8ab49987066c2a382d11bb2330a77ace9502493bce1a680a10332399405f4b299dc22c4256cc41d083e2b6471d8b289b6f2b7471d8b2c890736dc2414ef189320354125821e9ddf0cbc1924eed809a115c1794eeb9c7e109a1b5c43f06d5225e1a58884912b107420d8df29037206c775889507e6225a775c3e707da226a444c419083a107c444888f0696) (q (ReplayFast.packedGroup 6 0x2a867fc84bf1ee529a625f800507b60ebc0b58ff8804b00942244a63800a0f6c2a5842d1b5e10040b58b67144312fc1d743db800a104c20a83db1442298c524854b085a28a62008a2894c700141ed8a211417153c480c435082a104c5058651056e2402510c00507b610d420b841312e60bdc5018a21147e3fe40d088f9856e23e2510c413082e00141ed897305ee152c21689d9880228824b9cff902d640224aac417082628821edc411082600140398a2f0822104c20b8a3d14f63a9c4b98415148e3a744ec877505ca3cb41ed8d9902220bac0e7830f007a25542f3c1c717e10f6e324853509860d0418d8448800b104c20a8411078e00141e28a4680d701ac5ac8b0e80d70dec1ed4005800a01ac2f3830314bf0d041a1852f02ea0f7a2f3c06b000a0c0c1a0800500d60c0c2ac82e5078e10442f383fb0ab60d6c3af8ea08ab71054208855b0ab1179e172806b078e0014039841508220f143b68a4d1d4212ac4d68303082a10441a28f910686200c0bd80b308221054447897109be0c347b189511bce275c03281c714bd1766526855b87f628aa2acc341068614bc74943d987ae0f642978e9689ef052472e448987f6288a1d2c2951bc5002e27984f7089100162ac83c3060e0b8c2ac800b000a01cc2ad84170822288c2098a2f0ebe17641d2835d06b62bfc244838d00822a822ecc37b071a2d522adc073000a002c58b84110a0e145451a45598016105420883c714550326032895080d70f14035400b882a104420b80c906320f14005448987260e4458b42dd81560d1a064c3c505b900161e2800501920b76209841508220f1c52340c9882e105420883f7063228e2002c3c5000a01ae20b84150822002e1e38a38800b01cc5b583cf061a0c1c1818417082a00145878a69164a11442ec400580e62dac1e783031d4e0c84186830705c6104c20a848916063cbc2f585e70ace156c16e837b06fe001400580c9019e298c5438aeb0ab201ac0da830d14c6112456184df159a076c5784559862202dc2ac4ac383a2379c1098ac296070dec5814f2f882e1054178804b06f6298a5b5c3c516cf104c20a8a2896c310542088a2a96b30e4c54b4b3b802e00a407a4b2f80263dea58ec4c308912c1e0fd8f3a8ab32c3c583807f0ab10c5620b841306292bfe7508341068e01fc059802c95c7153c2164a5794da0e2c52b4ad395420e2c5ae4abf87060e4454e4a7b882e104c20a8411148e0bdc51e4a75803a03d22f7c6291b5515662f785590139181e00980708bfb0bdc18743158bca155c2f885d7062a000c17445ef82b60f6a2acc04107b70dfc54343bf80fe00b2039c3db163a01cc1858a7480e70efc57f83db163a01cc5538abf047607745698a7b05fe2cba22dc4170826116c18943bf80e62a9c2ac8a750bde0efc2f345ef8ab229d41ed8b1d082e10542fe43bf8c0e105420884df16c204741df455987b60c2c58e43db80e62a9c1ed838916c10f6e1ed8f33157d0f6e20b84150bae155c181830d15c501ce5b58073163a0f6c59d84170826105422d83130bde1564185902e8bfb0bfc2fe43db80e62c741ed832b1c810f6e0398b1d008a368c5b38073163a105c20a84111e5e0c7c18c83db0ece28e48188b6106da2d641ad82df08910f6e0398b1d008a0c1c1ed442f8a9e392a1edc42d1d6e10bc2918f9707b53cbe5b38073163a0114797903116c23adc7cb836d16b140c6039830716393cbe5b38073163a105c20984150822291c51e831d060e01145b0836d16b2035c7978e28a05f0bfc571ca750bfb2cbc1a9c04b05e101ce20b8415157e11541a98a7500e62cbc2ecc04b09420bc2039c07306062d82039cabf06a629d48168ae300be0b840d9841708263ccc2eb85e100821764016807300fe0c5459d45d981ae0dbc5ac4353807a2afc20b84111e66175c2ec85570bfa0d4c05b8071082e1054023805505e22cba816c1d91f8d15560ec8031037e165c2b2804900d904d62ff807703d204d42aa4ee988de0fc41a58ee8a057150c1ac44678a0a112c233502986a20d3c4d35027895e3a82812c2cb098214ea119c233048e08c4603423397ca08cc6335023893e126c29d4493892a124c29d502181de03c471c4afb949a0aac4f84473814a11ca57bcafb15ee06126e1cdc30741407e25e84489bb70a2c6ed501d8aa20a5478e4e2f832e38ba80dcd2b1a660dec68a5019897e405e17b864902f60d1a80ac4d709ba143a809c19700ca38be71780be9bb701947578ddb1ba940466ed8fc8a01b150c806500f88de02846ce500d83320d442154025804a0c9a805c1c704c9402625f83b0a00f0d841ef50058a9e0f1c2165003836607da800c4031d6d3ffe71780bc9ffb0c0c1a34ffb896614527fcc54f1b5d3ba62a18ee891470aac4514fb7851609fc42e492f914a2504158892e921b0aac4864f9b9f6e3e6a7fbc5430a7e28727ecc15b1fb13eae0c88faa9ec713147b14e8389f63a0a75ac54f1d693cde27a8f3687ff13bc1ff4f45898e3d12754c4f71d51363e1708d8e9f1b3e347a44ff5877a21e27f9c2f71d393fc631e8bf707120dbc6204fef8326220a7edc08107aa052a0b7c45502dd05160a282a497d32fa47ed8bec97d30dec1c98be89fdb0ee4506448189023f22448c3b711213fae4e3828310ed2e5e293852f172d32f61078e3498ef) (ReplayFast.packedGroup 6 0xcdc79985d70bc22974573436186c2303c1bd8c0a86c30e4c1be8d0686bb3b040df4323a01a37647e4432187c63a4473d84e880e7027c2c4406b8a3614641ab83a10796182c301400580e6001421a806b082e104c1908a0306460d7451f8361080623e21b0c06b12a90d76002806b082e104c4ec432395c60012190c0050642152c1fc842c8643105c03580051ff210d42a7842d07ee0c844fb82b7144d0c8600281a100d6105c477400580d6001420b84110642222c20b841111f6104c51e80e709ae252c1918a430966269c07b828915050c8e1588edd13d9051e0a3832286b700ec1df432180d6105c2098411147a2a1c002806b082e104c2088a3d06b61d9c3b483211d5211221adc4170822288c035c06b000a14ac2938523081e03f219fc2931e390c8624a84971e550c4e0a484f706ce05f627d82a280d705f4208806b082a223c0be806b000a105420883131206104c1908a46867b0a2c4a843218eda1dbc515800b1c9d0c4e20a84110826291c18989ad096629341588edd13e10c4e20a84110626283416380e7029a088c07b832105722932190c41508221db43b78413148e103c2779027204a14ec4eb84cb04fa2a0a189c0e7029a1054208876d0ede104c523840f059e0c4c52684ef204e12cc4d680f7050e294c54184cb0a7505f60358413082a0f1c21a842d0ca205f44808a29149105f60358e9907f205f4035841511e20c4e15b82b11dba2782035c06b02f6032625f83c50c9101ae035807389aa0012035c00500d601cc064849703030bdc50540c98a6a0bdc7a8406b80d601ce17b834680d7001403984970a6a3d9423a806b089101ce29a833d141501ae297841100d605cc0b58daf0ebe0c641d4834280d714d4324400580e600141ed806b03020c4c6d7816d06420324722432180d6001418983db085a0fe41fb8651086a105c51389f7056e23ba18fc5270a4a405a189c54f00d50606035854f00d600141ed842d07ee194421a8181082a27e415b88f0830301ac00283db085a0fe41fb817d882a28b2064c17d074d01ae1ed800500e61054208806b06260e9c19082e506b60bdc3b6800b0192369c750836105ee105420885270a6a0e9c1a289710eda0be427089511e7606045f881c713ae0a4c72d81fe830310542088181135a0a545068e83202a2bea0c0c4150822088c2558a4d07fe03da064c415082201ac1ad82f70eda0c841728073081e060419f80c91c3a126c18f89ad095637e4526431f80d61054208835b05ee1db419082e5067e103c0c083db00160d9c6fb8250819300141ed806b06420b94055831f06b60bdc0398305082a104452b80c9111d0d6e19082e500d601cc00283db06260e9c1a2840f082a1044187855906820d0c1e985350a7205b40bd80af0c92156c3b68971149a3a842558361135a162c7af89511c42179c4eb432180e600141ed8313074e01ac52f8073000a0f6c18983a700d60f6420a841105c20bdc3b6800b1dae240c2ec8415082213dc15889f086270c4c039800507b601ac0be82ff06820d0c29a817b015e02cc324806b05be0f6c20a84110eda3a841b0802d05d628aa18fc415082219cc40182f706b60c82189c073000a0f6c035817d05da0f620bec3191b46011455f8ad3079e05f41c5837f16a105f654e8371152d01ae0be82ff082e104400283db082a28e43b3876900d60c7c209800b09120d6c224845906ba2c9c536831316690d7620b84110ed21d9c20a8a3907b601cc002817d063e01ac0058489070612a452b835d14e112a620b8411000a0f6c20a8a390ece1da40be831f00e60e0c005848906b6112422c82ff082612a459b8b2b0627012c17885e50be20c4a254c2ed02f90d7620a8411082e28e41ae804514c512261ef817305fe0eb2191c14300590c7e0be841708221da43b3841514720f6c002807309120d6c2248323063e25d2244c17d05fe105c20884151472001476c432386ba0d6c1e78449064600b40228abf15a505f61ed800500e605f41d3c3a7070e0e0c1b88b17079e2c3a1d3cb1306f60e345a883cf16b905f620b841100e60014035830f082a28e417d817d074e12a452b8489148612ac4d3894b111601943ff8a690522274c0ea8bf1038e07ec4b74a69882e10442708551140a0a2c578838715f112a620b84110ed21d9c20a8a3907b605f41ae800b0952004c0a383dd14c7105c2088a8701e912a620b84110ed20014035830f0ece105451c83db02fa0d7417d80410059122620a8411082e28e41ed817d0ece1da41ad844914c6288a0bec417082200141ed841514721d9c3b4800b07be05cc510406b80e600141ed830b082e10443b48767082a28e42078305095212241d683ab00d605cc0b5817d021a2c741ef83230b15122601d83db082e1044254841514720d6c3b4876714d205cc6cc848907ba0c8c22444a9882e10443b487670015122620a8411082e28e45348073000a0f6c1858e9d06ba0f3c2448a4309523d0453d8a8787fa288a53dc4170822222c0028073082a23ec07a80e717e22a1c5478a8b062a373a244c3db082e10442444a69800a10542088417201228e2531c31f07f60cca190cea106820c84224433d8a5e0cf475d83ae94170eb41d5817b0a6a0d1a1edca0b07b600142098411082a291c25f8a7b0755282e0028413082a298c5348a0b1491)))) (q (q (ReplayFast.packedGroup 6 0x1b7c01082df05ca08740e78bf50e1209f412d86ad06c2039c603470984ee1f8c39786b105721c223f1c0270aa213c46f1816905491dde3bb83e307e21b023bbc6c507d61dda036c03300d91dbe1f78cc28ebb064c7e4475986ae3ce23a8cf1b13c91bf616082c50df91a5e0c481910cb118660fe80268a17142c30c469192a20e1c1b78d2c819f123c067444188821a443a84441876a28a4220876f0d230ed475a86908883111422086968eab019428d4751876e0ee434d4697877a1a5a3a6c4c109c1169616f82e50b4a282c1bc838f1a95169616f82e5185630f41ba8c42841b130413740cf819e0a6c10685a51c211d261a78dc08e8b04f414f4733848609046234721931a238237fc43508111ade04a875c8d23389c7dd466d9f76031471345d98062113c6d081be8b5f083c137826d0a5a17622b1c44d0c2101b62b1806c891314b429184e087f715247df439d83260a2c7e440a588ae1f8a035cc4706fa35f2013c7210ea2104433686df0dfe0b140158021004e00643a08745014a12244fa839d01261adc0c7806b0e9216bc2be869080d70e74399861700d50e761ce87590042006401580270cda12241fd874d0e421d441f3875480d71c843a886910776040c01080190056009c24489f5073a1d641fd874d00d6109a399c021003200ac013866d0e8212244fa86df0dfe1d1405287210ea2104416287330ac127d61ce875907f61d3433681330eab024c35b43fb87f628e23a0c2e105c63e42399c1030d211c86336839d0eb238343a0466d8dbe07fa305c3b51fe117e60cc80bc873b0e7435b809b0e8116be17082e507661c840808690873b0b8c172839d09ee0ac4399439d873a1d443a68585145a1d222c2c3f3031e14fc1db8dd71cf6109a1cec7410eaa289c3a485850e9a0e7475a866c8b0b153c1fb89f4873b04cc209818b0dbe1bfc04f84710a7a0b1417082e305ca375c1ab8f690c1e182c2c285af0bf20ac41ce81ed0676157c6ad46df83f61b7a241c34b0905290613481d4947f366c700457d8afa39f2393c2e105ca0404081872707661dba51ec1691bc519c61f883e30cb204fc33842d5833e0b5236fc1f90dbd28ee14a8e0e94730b8c1728eda945b0f14514c4bf1ec9235e1e388d6944f12fc1e18f648dbf0d243a2875508de19b41a780a1144e1d6429e86df145a3672513ce270cda1b7c3aa83490e8a0d3c0508a2714521d42516c1910d2128a60158021004e0064244840105be0b945de8bcd06ea2f42513ca270e9a066405f856d0c3a0f8c7004a2785c60b9427783d707f61d021a4c47905c20b8c05a83488dbf19b434880650dbd198e33180650da9287e6bd8d5106f6360a505c2df05ca35ec6a8837d188527d67d08e9a827f04fc74d49e7816a362a341c20f0751039617286d50dc61a0c37380e50d490e7e08185770c0a1a641bc839e931b0adc31348e18c4e23844c649e1852236ea115c22b0ca3090c328422b84562fb41168be0845708ac1228c6c93b3229c15b89488edb350c6b98393186d08ce119876c924b0a1c13e892493af0b845658a2093a7311c5f582311819243676a881f01d6214a46fcf87121a237c15b89f4921b0aa4486494d929a0d344ac49a7877a292a4b8c4af0891218e43d82af10c525be15c89e692ab04341d745c38a9a170a4a8cd1306e23462480cc31070630b247cc8f9188a0e1c62548f987120e4c6c2435f85c204341d7835f0891235e2a58401085922ee0438b2e912f0a6c76381e8911f0d3444648079d6a01c2401c5051f391ff60c783e706b1044e26381128edb100c6414769879e3e921fcc3f91c751d9e81183688ce70f3c1b44651848208a4607464f887e12d20aec2ed02b9189e45d88e11f62235a303c3311c81058624e8220818307c46f340bb817605840604603858604042c345e79106225c43e45d982e60a8a2c5c0a11b660cea2adc3591cf60f322acc3c7086914e627a8e2a8a57154478e433f8aa20cfa28dc1c7013e11c43108e63017d146623884e98a8640341a88e0489570f441b144a997b63f8224dc43f043e3dc2244c7410e7e00b2094c12903263a22207c86f138a09f44c74403846633ec1178c3087ff3454695837d18350fe66d88d9287b706847fc43d39d3a3cec7a243a9898209c21d3c21104d90c9615889de8603064c0cb879a80d32af41808b1905fe2cb41e9830116322d2477e8b390832107420f833700d228e450f8a3b06a202543fe406986022c6477e8b3916920cdc20c841f00d20c94520406986022c6477e8b3916920cdc5b28a550a6214a420c841b083e11fc23e8069074e28f4183809b16be144c47d83991ed2290a1d3c30116320c9618383b716bd01a61808b1916923bf459c833707520c942988529083205e420f830714461fdc5af81fd01220d441dd8513054a27dc4708068864b113c5b24301864a29cc22a86110602177c0ee859915fa3b4c26b824316d10c960628b49083e0c14596806308aa00e452a8419083a103c20d83a716723bfc1928ae708b22d9432082e90bae177c2ed85570b3218ac7698dbd08fe11f41868b5f07b60fe41a58803100e0e5c1cc84e70c4e0f221fcc305165a3bb47898adc87b7106420f864f069e026c15c88fa874f2d2418283a716590f6600d860687a70c2c53943bf86a2252a1d4c41d083e01240258db6874f) (ReplayFast.packedGroup 6 0xb962ac84450cb61bb437885af0db20ac417245af86a203fc0da87451c1239bc3514589838e377471e81de8b0b06d433082af057219a43a28656888b1e0c22284d987361c42222c1b5055e0ae439c87450d8510160ed8c56873740740da82951676093a098c291036a06cc10640ff826203fc26c81f90db904c609880ff05520b96351809b0dc104c626c80ff0b0a1b6207fc0ff0262101426c85af0ebe1d6c1a58760826313640fd801f0366005c098807118e10b060508e2e826309dc26c80ff080a16bc0fc81310cee1dac3bf87530d3a02842a385ce8263101426c85af0ebe1d6c172873e81ff13640fc84d9013603fc3a986c70b0a0aa439d40ff8136111420284d90b5e161431e80ff1f861d3a07fc73d08220d440cc864d0e861ad439880a1027604c416085690ada16242fb861d01fe0cec700900d05de0e6c1f083b50e8e39d41d8464d86a2150c32682a90d7602842e7867c8c9b0d442a187370142173c346463d8cd619a415486568907066c24146198c321dd41f586c28c330fc41f186be8c17065c7e444058a9e10122c2c1b5053e390c0ba852f2005101620284d90b0a0c1c198842c8b0b16bc2238029003e005c1e38807085a0c3c1fb82fd06d22a8223bc01f002e01c2202c4d903f6136420286b90b0a1d9426c81f908ee1cfc15487348b0b13640fc82b70e7d101633785af0eb6161420287650ec20d3c29e86930b5e1d6c05081f90e7e1b842e7c28b202516be05a8479200516161e38eb68afb06d43a244d9888a13640ff426d852606d40d9826f04da149427b44d98d0a15f426c82930ded136626c86fb0b5e1bd400f801703fa01c4367865f00ca15f42c281b50406135c5d545af852a15f626c86fb036a16bc37a824f0b9e1c14158857c8b9f0b5459d45af89b21bec15682af0d4e0b543824585836a129c2c28c6504a21bd22c2c585052a1bd22d2c19100ca048a2c2c243045a07f432f86cf036a007c00b868500e201945c1457da03a1a9a26cc1b509b20a7c0b48e430a460e9226cc1b50e8a1a9c37a8e3505721c12015c149005511de0da8e34888b02540fd8700888311dc0fb4361832a0ef421543498a5a149451e82a28413039c07488be8397072c21c820885cb066c1a582df88de0082035cbf70c7a182c035419f870e0dc46a6417d87060e041b68d4e827f0fac1fa83f1149d0426158899a8127063c0c6818b0fe100ae0da817c804f06340c5866a804315142e7401980420064013819b06921d040108019004e024c1b0834b0d6d008600c8027088219b41e3809300421a6c3938193005619d47e485cd0aee1a6407380910d8900ae00c8027088219b41e3869b03261c9c04980211f9217342bb812b00ca1baa00cc66d078e04fc010802b0032042434d8713052a407437581fd0d8a03d4713867501ce01945b94109859e1b7c09f809302121a2c343901d03fa19fc75186548213008401582df00320b940848295203a03d425484d50cd9042604985430aa228b4336813f00421c340818e3f0d5a07f40cf86630212378a1d9c19320221a621a4c09300421104661832306910c860cc83510c9904fe3368223004200ac16f801905ca03e426a84df0951042626c8e270641024e1d98679027e1cac3778093004211045168eb50ee21a7c3c084bb02123abc2ba85770b7617342228264876702dc71383b2888b071c38182070dbd0ece1d984411f760f1c51686ef012600843b887810d3e12ec0848ddb1d5e1b7c2ba87030b76402a1d9c13f0e550d86010844105c1024e03186ef06c21d8c7dd802100560b7c00c82e509aa137c254809301e90d8634f80650cf10c8601582df00320b9407c8b7885c3151c3a8413f827e0a4c013829105c20b941d9869f0ee21c5c081866d004211041e3878101d23d2c6ea413f85c20b941d98021088219b4190869f0ee2040c1e387810a8e330c71f83e107c61b2409f877a86930f84338432186c2009a072c4bb0eb10086010801901ca0f1c4038fba81cb0c8407284410d36195434f900d06a2150c30e8e070c661a1c1a4869508de1212190ceb50c321d0407284410d361a5434f854703360d2c6f841a38aa2068c6f140e5864203940fe802705161b6c15480910d490c867138fbb078e0f14072827705ca11142be802705161b6c37186eb05520c8435286e71b2a0aac379457d859e0d862a886df06c113de0b58de2888b09dc27b86df004e14ac22244f785020a2c36b444581ca1bf41e383c508821a5c22282830e3a1c9433386f90d6210540818065013e04c40738ef4888b1a5c37e86db0cba1b8c37586d10d4a1054081809f02620fc42be40e581ca0a0414586d701ca0a1c14582770daa1a0c10783a182e60a7a1b0cde302d6331417140e584ee009c2a88f1d01c90b8e2608272839f14fc21340e584ee1f8c01382e505c613dc220802b05be006407a80e51c1e1ddc20485a5039e039c61f8c2d06f6135471641cf888200ac00c80f50fc60b9417184f7004e383c20485a50aa2378c0d181870dbe1b3435486c10d8a19647ab83c50c36185c35e86051bd20d5c08183a10a3e12ec31086b1038a16ba072c2770fc6009c17282e309ee0b840e783b306c20a24015801901ea1f8c01382e505c613dc707840901c90d8638c86ad0e1e1c342c28e0f0e25073e22282770fc612d4015801901ea)) (q (ReplayFast.packedGroup 6 0x3a74261821c889313bc2874447808a399a052c59d014911160178ec8839336940e44019803225c21adc01906b5002e00c800a8887006458e41478032051a09cc019027110de00c901e8867006481044258032397a209c019204d104600c8ea0814f006405343ed80323aca1f3c0191c290f3600c8e5a8797006428b43a7803237e21d2c01909d50e6e00c8d96864700646cc402d803200b2190c0190891005e014801701f10c060328b9081e70ef4079419f8706067a172c2cf0e410b6e0cd832285ab0f1480c429d85221a0a136c49f0955098e2a883a484c3066c180420782160e9a101c3c31541050e0a1900683db151c7fb4005800a2a4a0f1c005161907860028a66837300145a341b7800a2d2a0d4c0051665069e0028b3e82cf00145a6415f800a2c82083c0051685041600c81eb01fe38e2079c189084900ae1c58fe8804b0a9c7d8401f804a007a013c0ab1b4d009604880f2803f007c0da80271c6a03cc04d8734803f00ac1cd802701e600ac16a801f004a1bb4082833f0e51041607f81b503660412012c02b004e03cc16a801f01fe06d40d980250cb609b433281058406071c627824309ae32ca012c0f30056007c04d80f3004e15346f08025067e1c8a012c01901fe027c2238443004a009c07982d504ee080c0af86e1040603fc16281b5035206cc0e38ddd158e32646278cab0b5a16c40f181e1053a06e40db82db0b7a059c1318107020a12e425b855c82bf03fc04f802701e60b5413b815f03221a040e38ddd0b7e098200fc0ff0cc2027c38a802701e600ac16a82770da609b400f87068227150c19040f381e63ad407f81eb03fe03cc01381a71cfe3e7a00fcddd0b5a16f407f86d3038e02dc00f801700e21a24089829b1f29044e07f81b3038e01945c740f3836a009c71a80f30796044c07981b5004e38d439d86c7055a081a089c0f303fa06d40138e3501fe044c31a86690cae0ab41cd8660822703cc01383e103da382a079c0f30d6a06d40138e350e9e1d4c07f873f012a3a8c31e40f3836a009c71a8fc301fe03cc15482b30e761c2c089863d0c6a0f847fd4113836a009c71a80950e6903ce0da80271c6a3f0c08980f30d661b1c1f3829b01fe06d40d986a3038e32b2089c3cd022606d40138e3504da0b9438d43e786a21ae404a863c879b009c0da8e35079a1acc35782a702621aaa1e6c027036a38d415482b30e3604c4385420787361c520f6c4ef0c3103ce079802701fe081c35186e90dda07f42a1865b06a207b42d8861f1c021ff41f086e509de382a103c0f3036a009c71a820707971ce436182ad09b1081e07981b5004e38d40fe83cb0e7619a41a882068797007c00b807101fe06cc1e58b8f1702071c0eb8b9b05260b961cd82e4879703fc0da81b3073609b417281c71932080c33080650d110b9635782ad0e0d081e00f81b3002e318c65081d900e22e7a079c0f30227044c39f40f381e60aa408986b881e706d40138e3502261cd2013c02701e603fc0f581ff01e6024439e4151877a330a015c02b01fd04de04881fe822703fc0f58ade805707ac0ff402781e606d40158e43053e044c2718523025e05a409e80270eae1bc4396877d0d9609fc0c6813702a2081c1e641518c26174c7e48784826f03fc01386f102261cb40e380f30eae06d414f813d0d9600ac3be81691c86148c14c81b306220acc1038151026e31641f685ff0c523cd41768c50826f054414c8137082104b60968e10840f0f841f384330f0504de708844f025b17fc2f74027836a0a7c09e8169025e390c291811301e603fc09b82e5038e009c35a827f040e06d4721852f053e04f407986b50a820c4415a86ab005605d420983cb01fe04b416885c91bd211cc6d386ba825b065c0968656879706d40d98caf194a316465d815108ba01e4282843719c209345fc4207856a03fc01586bf038e11141e58206888b00ac14c8447036a00a40d98ccd18a6327c655844f08ba102c1b48cca840f10cc36183e5040e172c728441387d21afa1f6c1b3189a3844629402781fe03cc0da829f027a04dc08982e5038e00ac15b82b90e960fb4013815180560a640da81b318b632c46538cdf0796333422f80791c2210dc2ff8bfb0b1e181c7698cc6804f00ac07982b70e960fb415c8113036a0a7c09e82e50822054401380950e7d10460158299088e06d401481b3189a3264652844f05da327401c85a706d2328a0a8c0f300560a640d9815118b20bb4628844d0796314c708873f0abe17fc04a862918aa1d2433543cb8032111c22183ca82a3006422e802b0532111c0da84430366113c0a88caf05da32a4769858f0bfe384465583cb865e00920a8c02b01e61d2c20981b5053e04bc72184e3053203fc20583cb0c2616040a884370146180c347440b891e2b6c2d342e58e3e0adc35741378dba0adc351412d812a102a079c1fd01e5044e0da81b31c860a7c2968f4c81e703fc0da81b30ab2111417280f30cf61e140cc83510a86381c80686a100ca0eec28d877302261cb2079c2e508ee156422285850cee03cc3bc802b0e760e6c157871481e7066407f809f082206d40d9839b0d3a1c54032828901e62e4410681c70e5103ce38a869d01fe0b140da8029002e135c149812d0e52038c07981010b0615f409b873a8b0b156422285af073616122d7ce7301fd) (q (ReplayFast.packedGroup 6 0x3ac3c345f781ce03a43d143d780160f5a11fc23b047e32322f7c5090a0e35e22e5c44f08a6312a1d6c323075916fe66a850919a516f66458509191116c600583dc8b5f1544270422f93a6091c1178d0a8b5b3b747d245a980ca06441458e610c1514ee2218f5c851f083c1474537820a07da298c1751bd6363423a83468a530d2c3cd4513804603e227dc4fb0a2631041c68c288a270dd41bb8c3089f73f2c62444c3898613ec090811d17c513ee5c2811f16dd130e7e98b88837b113c0de406980d2130a26dc0691d15127603484fa892701a43b3443b80d23a1221cc06909b505860348160883f01a4792407d80d201f220ec0692045106e0348492883301a46d6440b80d212721e5c0691b1d036603480d8874f01a474642f380d20f2a138c0691bed096603483a681fb01a407e420b80d236a20e0c0690a7506160348184830721dc1db887282f33c341de8c7682e310dc270415d80763c12065c06902a636b2034c0cb02e205e40ae841f060a01a45488a8d066e060c79985d70bc2297453f4183819629e2034c51300d2056c0ae80e380763d9c00e8f04819705e41be81c102f20b9c06584d5100a060a065c41f02f200dc0718dff0bae070459e8b5b0196102a071c1c105e62db2065c0cb02e207040ae830516620cdc07185570b6a178477d827115ca096410542f39c3e2d5a138c43b087209c212cc2591c4109c618b800905e507061c9817883072d8c70f8b5282e305c40e08b4482e3060c0b88397168205e470f8ee1169e0e4c54a418382ba0c14591417184e205e4173818306de201470f8a99049a05c457a427181c6106420e8271067b0ef44d641798b5e05e458a81c1861a05720bcc179030505fe22b843c82f316bc26a817f151216bc58a8e1f162205741828b05072e135c57981718a5205c426b8de30a6210740bc81c104e221cc12584b30546224c15588668383106420e83bd067a28320bfc5af09aa201458a415d8a2601a40ae817f05da29920bfc1c102fe09dc294853709c205740e08a6f1c3e0dbc53541c189aa057453b830714ca0704770839314b107062d6815d82fe16a40ee80e302de106c018815d163e114c0e085930c562c6c20f8f0b1611106e183853702fe09dc29484e102bb144c03482ed02fe16a40ee80e302de057426a8b1482bb16c41da85a902fe048413b81710a2601a470f81dd01c610640bc8537083609c41fd840902de05745888373151116c60bf812102fe09dc1da82710a2601a420d84190a6e0fec0ad84088b5305fc52d85a9157604842d885bd06de2acc17f8ab5156e0e5c44445b18b522aec0bf82770b7e0dcc55c45a98a2601a42d482ed156613541c98ac08b5316f426a83070b522b0220fc51300d2106c20f8eee82ff16c426f817e8b6316c42e585af1629172e5378abb01c60b9c18782ef15b207640b745b18b6205fa2decab91dc229e22d8c4d70b5e060e4028183163e2aa41b78ee116b5060e402838706e22ca4544417f8b62060c0bf817102f216f4579830715ee16fc1b98af48b7f14a429b8e1f09c116f61be8af51c3e0e4c58045b1830605fc0b88179150a16c457b8a851dc22bd426a830716020dec57945b19dc22bd42d7836f15e516be28982ed00d116b653b8a6b06f62992138c0e30832107442883b7109d08c60ec81be81c708c426b80e2846309c4111851300d208c45608aef04823ddc554458580a63b42118c231048616142d4c37b1565167628286408b0b090c1228a7904e22abc06a82231d4908c61188ab904862d6a118c3551c3e3b84118440b912a2bba071c0e308162c041218ab08817038c20d841d04e22ba46f98af508162a140bc818302fe05c426a837315ed102e071827115d214c40bc85ae84e3038c11682291582135c55840e38b0a09c426a80e3081509c62c282770a6205fc0bc85370b5216bc13840e38b0a387c07185ad0b6208d42ce45b183b6075c55c8a5b072e0c1455a45ad81c60a1414482770a5210740b88de310e5167655c83971ded038e0718585846a16b2071c4d504ee1614071859c8b0b09dc29b817f0b0a09c42988179046a29e42d7c2a51de116162d78e1f083a107c2d485b11c7638842c28a9f15322a3452c8397024220ba2c2c5af0b5216c471082771c3e107411d8abb15723bdc2c28397105d16c653e823b155916be13b859d04ee14dc0bf81c504e608d42d485ad84722b022d4c2770b523c0c1128aae8b3b1674120823515091676558823714f1102e55d823b153d0dae14d840a86530dac194457d872e373a118c41b083a08c46f9857d1531161608e811f14c1144e2c283e10a6214a428945858b0a106420d813f0b3a0f8c1f4890a8b3b106c20c813f120e0fbc482458581360f8429885290a26106420d85850b3a28ba2d3c3b7077a21fa2cec3e9146916161f783e31461160e78b88808afb2d6c1238ab8846315f45548a7904622a022becf1915de08bc560455d8a6a149c23a84eb09c1146e75888150556205a1a4c4bb1e710a3e14783491efa09c429184f68a2f154427b83a889f700ec74544eb89620c82271c0d5049603e2239cedd04410436239810d0759136625f84e0890b150c24240a58202040c05244c380ba3ca20a4c14909f63db225cc0b3005912de0b2812a8957025c0438322891f0d440cc865288ef0d3c7a144738756) (ReplayFast.packedGroup 6 0xfa4482412980ca04a23a3cc83178a076466447459f4a3b7432142c581ba3f6a039c2c500e51d0e48582af11b91d064b287db137a26ec2d589828e7f1ab43d7834f11f51cf64dd88c70562262239dcea71b261c42369c7111b26279a345c3771a9516b62d68ece86d33e943458368867b1aec369833d06a2214239cc22b1ba601aa37cc6f9191a09145f347379a920e2c61343df80160f7a39ac3f511551cc61d2850e8e5f0fc4661472d89320832395c929123e09f44184729927a0ad44ad472792820b844ad45079a6e34e42838d348e4b1f0c3dc82ab0f6d1c8e3d087c305621eda0e4c1c91dd91c8611682451809194e0cc818f0f0d05160a286531c851c7e1108ecf12a91c7604b808708491c6e358882a8d231a4480d4719883a0d8a38bc0ef05e516c602f8424850b09fc14289148a37146c2d8887b055221b235ecc5f193607645cd467b9762047460b46658cf61af433247058e0a371a030c2fb00c11c5663983091a291b5e36b8c1107163462389c4051fa91c4623c80b503ed1c3e03287f88e1b004453a470983ba076c62c4037806600dc5b946d7870e0e2461046d58dce1c2233fcf3b061d0a1636a86d684ff0a1433f884b04fe211a33fc28b050625da202c67f08091c2e7f28c78804f1044013449b9bce007424d47099b263d04804470789a2132412c841b096910162028b888e0b08d411c8c948e0715446f145e3827e0fbc2f1470193120aac4dd44db89ea390a166c4db018a0b340ff466d8cda0f7237ec9eb13fe0aa447b45e993c60abc50d44db89ae0c2c26d8305061a031477c82970dce13040ae867d0bd11bee29f8ef28df3090c7d646f780763c4c29b46f58726323226dc4db018a0f6400f8305078a12fc01d8f5c8de7202415587e48de327ec4f482ab14691bbe5f48fd68ddb1fa41a789f689b70c2c26d8249061a19f226dc4db04a9198633086ed10120d3c52146ed86960d4440044db818a136c71246eb876e0ef444946e9949a0ee444d46e7878a3a72372c3bd10e11b8e48183b910391b861e290088dbf107419046dd856e27ba36dc0eb01d2206236ccc8318fe0dc463e45a78b4e28ac1dc888286370c6c190466383ae3f1a20fc52906a2223a10fc21f1eea107a330c80b14a20d3452244db8076054c0ab84da89f7198427d83910cc51b5e413827910551b5614489248da71f5c3c583bb0fa5118e36984628ce73cc421f867288c72134145898e850b0a24142827b10b11186230846304e11b4e144828510dd196e230865a8d9b1ed44908351123d1ade36686b68da3104416e46cf879e0d92366c7f70ff60d3451246cb933a268c1a589a08d9326a481487d106961f5a363c36500d514a63ce85290f290cf61dc833c8d8b15dc2d246c38f2622141a888828d83268c3e7835113411afe6b48d7306fe30da35ec28b04fe2182332c6650cf50fb626083ec8d771aec44888988d770ee44d346b78ff2288c1a78a32894b0d1c29a852f094a104235ac3751af91ace15589308d6320a415588348d2b1a5449346af86a20d3c4f646ad91fa1ec41a6890888ef350c1848c86877f1ef44a687bd08ee0efa355c411068d1aa64a387bb06a22512353c8f511de0d2c47946a5802a388a351c243061119761c5865c8c8b113c2354473893211ca28bc18f0c8913ce1498516828713cc0a1439f93ae40220d7c3b9073d04d60d78134890711bc24143ed9ed60fb222fccef1aca336c6b7845f1acd1a86120824318411a7e0a082a48cdb0e0433643dd8d3e0f74480469f9aa235541c88c2a8d3b1a7460883731a2519b61c3866c8d3b0dbc1c48c18847f08fc75f46999a22305c1c98d2881c3126407046959ba21a5234bc6970d320ad415b88c68d371a6c143828510611a6e428828b123d198e1bc86631a9d0fe618183f88d33265c15c88e88d2f242c50d82b3137510967b584248d2b21bc13f885a8d271a54349467b8cf621ea332c66510691a5649782b7055224d2349c8af1146229210ac215053d1a3e4fd8a35056e23ca224c2b71469101e28a8449080d04260848984804b00944b7468d832a21ba1afc2b113fd00a6014835e8cc338b43308e3709f5124e06c84928a170fbc1f888f686b314fc285835881c3125c070468b892e0952344c50517a91a1e0e38cb88d0b0a2c17040f181de03c401644438a5a110a341ccb517591a067658db88cff07740eb8b948cfb0d9c03542cb85960e6c016818501b609d233dc9410506272a33cc831127a0a044944677908a071c42e420b841603d233ac3f107de22ba338c9d9126d178e1f1890688bf117c03c83370bc63bea337cbd303ba322a32ac407089210322d8c51b104108fe32a823f047a30ea27cc5b11035114622884551f72325a27ac4f509f119b61ee8c4889c314d429384e088871194221466b89ea0a8a334c3f31f51199e20e8d3e863b0c746d34665850224b2086cdd30219198e1c784fa8cc313ec1c98e2c845f274c1178c6b1929060e0c183bd1fd9197e0ca879089f313e4190465d87260e446a843dd87120e2c1c28d56828f002c0a383dc8cb7118c0e0465991f2354a269c4cb09a6070232bc01f074a159e25981598a92143a09cc1d502720e6c0c2415582b205540c244458ace111232ac23f17cd194e10a802c8c9b0354016463d818e030c0c24619809e3d622fbc5f70f16))))) (q (q (q (ReplayFast.packedGroup 6 0x39d47e782588593035c74f42c785920b1c6e28091012a032a339c45d15a917ae71280c502ae054c24ecdc50939179e29e8545057515ee2268ad48acf04341b344458da63272203ceb50b4d0916109824486e7179c31c43318f6a247c4908635121d05be2a882930e99032e065816e854f1524203416f8ec605bc46c82a7117d05be15482b3130d032e06586fd02de159a192c10303120fac40280e70af505be06586fd003e0e92065c0cb1f32238a065c2b70649020605b83cd008e372a038c16f19f6032c0408bab0c0e34340388cb318da07640188d0f089e06fc671859308ba2b5a0b7c081175601c4659902d18d9020640a80cb018a34140388cb318da2bb479985d70aae05bc0eb830d060a33d46858cfd1c623bec7768dcf0afa0b34352804f00a233fc19a83951a0e0b4c040818482df3f1c63640cb981e032c5d5830b19f60e241868d0a8197303c0388cb318da07640248445019605bc1988d0c82df303c1c288208197303c0658cff02de33ec6d1830700260054685838506e634343398d0682df01c4659804918da07640b78c0e819701c4659804918da076460780cb088b33ec0b7c45500da03a40b740cb80e232cc0248c6d03b2303c68282ff060e33f477d8d0b088a17aa038c847019607ec6878071175631b4227861119f60c1c17f8ea70fce0bb46828d0d15c6142433048478196343c0388bab18da00c4671845d089e07ac2eb85df0bb617fc2cc862b03ca36e4157864480e3032c0fd8053007601c2065c0cb1bce007412a882f8c4e3d9a065cc6d1a1e113c6f3805700b6011c0088e59175607441d484df0526342c0ff8c6d15da02dc31e80cb181e08ac6f2482d85220ea2413c22b061120861838d0a902b0c2c67d480b90160ae415b89189017227c15a88a4900f19040198b848e431c847c48c208e3b130438e45f9817a17e4334426184c20b4234ec0910fce371400f84d7095e201c1f3869c900f007c26482588fcf007c3f345278136025c6d143639ea20d8a18fc527063d20160998dcc89270f44249480181ee30da3b8c28b05a116261418588863f0f0417b831f0ee20d1a293c2f70a4e14d41e08b708ffb15741a345e78bce0a2c7c047f79ed609bc24c832088c7118c49b882d050e246a3f3c3a502b11f9622e81e88fc7007c19047dd9a2e0c2463a4759856e22aa346c68d1fde27ea346c19b0d191b66140828712f11a7629581fe8bbb00c42ee411586621452054c2fb0151017602e811481530c8c054436d86da0e0c6b6421d843a1d6436c43ff8d3a0ffa2a5c4f10a96143a10ec21d0db11f461b88bbe8ddf0d9c12944a989522fd40eb86ee86fb305c688837d1a411ef6315846a88a3114464042cb81520b2a1eac2991de10b2e7bc82ca86530dfc5e640dd81ba020604083d506511ede6778d091b02324c6bd836b88ba0daa3d9c01f0a7314e43d8ce8f0641197e130865e8cd3098433481910fe119fe72c867e8cd3098432f88768a5319a47c2410d9d3a04321a5c34b1e3e0d44294465f8332197a39acf23102d19d633a873512b51ca6394891e8f5f1ebc4cb475f93e20ee4434468f8a161a3a3a8c9a107de26923a4c2fd061d1cfe28d80650efd0c766618696827f04fc18e46af9f6e3faa356c3c71d7119b60ee8b788c9b245c49182ab123117a628d83bd1f350fa62f483bd021105de3a889bb07d226ca065c1770195178e1da866c86b72b241ad43ed85220fb2059c0b31d0d06d60da864c827306cc09c44438a6a110a065c16901950dae114836a873f0f141cf431d8bc61d22057c0af06391a8604d8f66815f0be4057465393861abc3ee44c59a8a05bc64442f38d5a1cfc1a886ad0ebe1cfa10ec3871fc5047e08f812116ed086e0ca865281b7087410d80db1c2d09162628f70819b071406682f28473091411bc235047208dc5f642458d4231e41228be28f5f06643e647ad97762eb41bd8bb28f0b087434f821a8e671ccc7b08bea8f070f1c1ed478190aa0ee44d8477f9f661e9c3f382a90f651bb66f78e3b03ed1b1637689fc8b9f151416885cf0b9a0594362477d88de11c4420477b9f461fa23bcc3bd1095144e1a28f3b0a251dde2088da68eeb2f9c642837f19191dce6218d8306fe35ea363cd6f1ae60ddc6b440af815e0d1a18ec02d015e0c721a5c34b0fe500f600a803d0d8d1dc60b68dae86b7007c75e835a8ed734f46e78cc886970d2c3f8476797be0dec5eb4765918e1e8c1a888c88e871d0c1568fae86c70d8c0354717810e025c0164627838a033438b4513868602cc6f340f98a2603e41cd80d504e9042643182a7056a21b2012c1090c4e0b94012434b86960d443f5410985ca04243134529869e281225cc52911160d3c44c40af815e12e23b1c98f11c60ab44ef476197aa076466b475f86961eb23adc47108de24423aac1910ea91d5e7e8836f070e1d5a3accc8f06f632523abccd903b23242289c0130a251d4e5d28ca903b2319a369c1d91739067e1a78a08819f2f645d48ba1019e2f2a0bec17d033d1ad60bd86aa8d171b4c0ff417d82fa1ad41c6868a8d6b05f435a8d548ea30f8c1f789b68e0307dc0ff45e98e0217a415a82a713e51d3e0ec8cda8e97212442a82ab10951c0638089968d67256c359893c893f3b747d2849e833f287c0cf8d5706de35fa24fce43053e127c7a347499216) (ReplayFast.packedGroup 6 0xbc418e4189858e108440c818906a602ac47a85431e9207e470388b681570d4c40c82c711c602ac1ad88e3103223d416384210d4e0d443d58209878a23c445381af8206150c21082150516173466183b3035e1a3c10482ef172e0b72055c353098223d416384210d720dbc35383510f56031445381fb1ee202ac79d8712815702ac16e86ab093213821b7c8e306a62064163835b85c20a2c45343539f9a0b1e479881911ea156447185450326229c14582150b9a15dc75a87ab00ca0b1c18f88f10772395a163c7ab11ea151447782c705810c8e3aa88b6863b07f43d5431584ee0a4c40c88cf114e01947a742f186a21564479427586ce3d146e9426b86ca37cc00e810b1bce09d2113c01b0b61078e0e683ec83c3117437e41b997d60e4c64a41b797aa140c5e941a984d607540b0c01d02c101ce0f580ff07cd00060008072834f00043014167800215820afc0010b0d041e000852080f7104c26940598bc60f7422c831d1885001620d8320800318f4000838903c6000417683850371000600284d90002057a002c107000a010402c816702ae3e5a02cc01f01ae0104000807b005a01640af41678082059c0a98f9682cf059c24b8e1d003e01040c288bb0645041e1b781a6800307842f8835303c6041c0db800103520cbc1c081b883c306dc0f0835303c600040d480c506b601fc00f803b0be20bbc0b384c907b63d745b041e186a6078c0f0844d0942089a118c0310461000620b8415089a116c18a85e105e2175c0004353861607841138d870bca06dc1a981a88c97092c7bb463d820e17c626a816689b30bfc0f143538be2116a0b3c16706a613640d3863d03c60e4c7ec80048c7b0bb41a9c1b902ce0e340f1838306a513661bd81e306e20d4e183810684b70f0c2a784d8844f105c20a83528397096c11381ca8c4b07cc13845f9832e3ffa015c5f900563f9c00745f980561dcc007837718790b1e3d588ef069e23d2105c2c7041517d616386d289270b1c24945dd858e1c620aac2c702a9176616387068b970b1c3334461858e118210fc2c7043d16e6163865a89a70b1c2694139858e04e22d1c2c70c7910ee163843a88730b1c21c4161858e058203ec2c700f91076163841c88370b1c20d4419858e10621e5c2c70795036616380d8874f0b1c1d34271858e09c212cc2c704b103f616380fc83830b1c0e04185858e0612078c1f31cb101a6163815301e2055c034431d871e0c722c6cd3f0b0b0b1c7ba841c81b7036c71a411f823e3e2a2bec86f00ca24da2b1c5591d6a06320c4c195031223ca2afc84d04f2216a2aac6d9081d15060a680e70db6213218dc31b0eed0e1e1c38389001d140612080350b711396387894489b7113456281e6895b14f4701431d871a003a172c08f012a368a0bbc2cf093605dc14582d682ef126c1678177077a3ad434b417785ca0b3c76e8eb502ee0c7224dc855056e20420c6c18d1f561cd2248c05308ff031471840798ac6168c03c446b8a0a122c2564079853601e43f2439191fe0aac46d437984da01aa052c519101d00ae052802b07220de46be445987ba19742f1838f1b0510f614a82cc88171414225845d08d618a4100c5ff0b6a080216cc29b02590806245889682ff0b640bf402f84022f9c0178b86880311c40f741df8506071c0ef43eb85220b8a1f2c44f1b7108560c98770839f0fac40240c187de073a02bc057018105060a08214879319a4210865e81f3126c0e84017802e03e20a2c01f02890e667e8876686d7007c398435d878a1b5219cc01f09b50c5e27383e507910ba62008514839f06541de81ce831b06240c5818d0f210b5e405894112460acc4574205817e192c2424201806200d45bb4135833239942fc4121824215142a08a36824327f429e89fe814b00ac3b9400f97da08045bf80a518623f1c0ec81dd17fa003c61040a5824208045bf82ff1866003c5fe80a517d9048609a820116fe0bfc619804b060e311c610812117da172c2ee413584022dfc09a8c2103ba2fb209ac20116fe2fb40ec8bfd001f003c55281f31806081414c8135053601c2102c205001f2fb42e5820116fe379c0238f3b1866074414981ff016e003c6e54205954a07cc10281b309ea09c2102cc0303e607ac552813504022dfc5f680310ca2312c2e5845d1b7237ec0f2413584ce3b4400e84dd02c1003e0ec8bfd0b9630ec02582d9006206ac55282d71806116421f8461026a30d46dc8079066e157c111831705323c042fa8071040a003a09acc3b0b1e17840ec8bfd154a0b5c2308ae11869029662585cb00960b640188277154e2a8c31f81d908ae15540df835d032202942c7809f1806117417481351d290ba62e58031189606fc2c9862b0096117416c858f026a155c6e585dd023206445538aa3187602e42ec846b08fe11f41a782f10732140431242d78366137416b81d11e4e099c14981ff01221cc426d802485af06cc19084dd17da300c55281f30dbe102c62080711896172c1b5420197da30ec1858c31060a30cc1848663061a311c01c845505d2175c2ab8c4b0b0a2ff46e783991dda0ce42be84570bb618ac16b8c0303562a9c551845d0c8a36f421e853d09ca163424882010ca116161858c310b0a209a331c30b1862198c7898bfc8cc7198c610410982121d2a37ec29b03c901b6226806c8da7)) (q (ReplayFast.packedGroup 6 0x5460a883f1039905460a88832845b20cc0818547059e0acc15480691c7e2484499895702923cfa0d2c1a50a9e251c7258e7f115a0adc4ae41cd812222b200dc011003607342124189903a21a4158889a830b0fdc216417d95a21bba0abcde712ea19fa037c11d00dd054e1fe8e4881e70684079414187ee2b8a079c3c31ff103be1f883f513750346273803e814f0d440798165091d01f60b280f280d3073c28e818880bb18ec116401789ae010400b901d09be399c0ad817d0082026c6d1401789be007c034832502ae054c0a084df0082005c0bd80d108760a44044805d061d005e267804102ae054c0c2801702ae054c0c2801f008203bc21980a703fd01a6255801f02ae0104804807d144201a4733432582ae010412684cb0876005e14b8057002d06ae0d586c685bb0224187426187320db2116c9990556262a0d6c22d081504e61458138835310bc07b418987720622088c52503510186088806082ff06b40bf41138a46044a11bc2370e41004e00983aa844f0044113413b84460fa2054c011015104e60c985ce822714bc249403f87720c9201ec03f0079036e1c98036811b151c71986230ba61084130408381b6020c1f5886f110e0adc05540838106036c4438091011a021c1f5886f056a0aac4268865027a3b74747829f064e083c345408d8f260f9c44180db110e221443e813b0a1228fa041c3e707d621bc44180db110e2214041887d07de120a041c3e711062214041883f022602443c94083816a11e43888359033a0234041813905b90d6638880b506b2103e04b862702ae10ea1acc3e70d86103c426841307ce0fac346886f1106036c44388810b06139c2a9835904ee129c12b441387d621bc06d88871dba0aac432440f87d621bc06d82b5110d0fae0fe80db110e0f9c4418793110a07e4739883e87cf036c44387830156156415b886e876704f4107829e854f02ac07b83b281b71a7405580db054e12cc42681fd056621ba153c0db1d6a0a9a06dc3e710ca036c2a583ea81b702ac3c9888509662134159886f03f220fc06d8ea31105036e1f388650966213405582b310de12bc707829301b50fae34e82a687cf1f9c05584b3055a2132160c06505810f76022820a87b716e41ef43d78fc2273c1a889d08767150401b43ab804614da1b8c453089e35e21b7c043071200da1b6cbc10fa22f121adc7c506a225821a9c197032221e21a0c40f0aaa157a19acdb10e910c8e36b8042863b196447c8c2f0716356218ac50f08190bc607b869d0c9d0b967d2820285b710d4166411f9f16047c33d42c7827e17a422f420781ee3c8401b404380862ed4103830b1a29081e6918043176a0c1468d8d31018a31cc79985d70bb6155c315820703f210d472c8cb91df63bb468f83350d6e11341978ce70ce634ba103c2e700862ed46398f330bb618ac2eb85ff0e2a34c406281ff03d6339c22e8645055e0792021cd3119ce11740218d1518e600c438a8641044608a4120850919e600dc7bb8d2e8087018c5da8c730062339c69880431a6610a428285930c561912021cc731a62113c6738043176a00c41768d2f0a12191431685991b7208a41208cf309c600da087c3eb021e081c1e64231883e12e20bac3470d91057e0d985d8828f046c08e8d2e8283031424e40f582be184a069c0f501a2034c2d18ebc822b0904121800e81bf00d41208ace81130b9404440cf997634d463a8dc9176d02261768089200a033a044cecd1b0e007c18382ff00863a7404480df08860eac59785ad04a9037e00f804302e90226044853b075a10fc7548fa51c520952067cecd01360bb46c3801f0086051c0218fdf1d9a04541768d8706160c1c111813f01be095476f86a1019e05041188d811b06112c3db423182f20a5439f40df80860bb46c3830705fe3f1406f4205899e3d720a3c14707ae1c341b3825483570db46b583711aed037e12a802b01be3e9425183671c8e3a74110417588863d72078c2ed200903860cc8204807316cc0834037982e00dc60880391b0e305201cc0371822010c1888039183a3b34185830716e6306c17f842318260cdc07090051296222c04a80650ffd03860598f2d06820d0c00f802d082205d40bd80e109c100e601b82ed182100de60f82e7089a00e45b980370c22177c2cc8be3061208c400f823904522fbc602849909921354268832117fe19fc2dc81eb09b6305201ccbe3061200e45f78bff17c63ccc2eb85570356007c226845d04720c1460984c909a23bec0bf8c15090e16e4190403997c60c2401c801f01e239640f58bff09b608e460a84d1042909960e386210a3e099210ac4c90b72001209cc05f027108266ba85051aed06be35786788313040c7aa40ab858e3f3440c88a704120b1c21080ab04ee085447182e10d4e330c0c488f11fe60b5414b8b970a1506261638421015609dc10a88e305c21a9c0c487ab035e23d2104c1890f5602ac13b82c711ea0854471842105c208243534215863a06260558277058e23d42a1835105b60c5447140ab91ea0b1c40c80ab119e062447182810eba174430f8353201a1eac0c488e3103202ac4678281114e08540fd81d10d0e22da10ac2c70842062447188190156233c14082e10d4e23d41e281af11e1062605588cf10320b1c47a81fd0f560d440fc8323114d02ae05588f50312) (q (ReplayFast.packedGroup 6 0x135c6f1816b02d2383c009852b03fa007c00884c909aa010c01484b3096213ac2dc8e8f013a19241d8871f075e0c1417f80d7019e0ef41188ce51a3a344467880791a4d033e0c4811d09ca00dc7ec8332816b226c0328808813b1aec04386e30ebe0ac43744087876e0ef43cb88931ce6210a030c7430e7900a626a84d700860054707852b03fa007c07b85d9025e077c01b846d070a3b8c013cf7f01ce03a446340238436006c40f889d056221aa00dc77d1dcd005600981ff012a135c00d80150d3a195c1534015802607fc00a801b09ae13540218eb501060ef4378401b80221a5200ac01f002607fc06280b70022074426b8eb509ea1a7c07e8e4309323e4c2088091044612cc76e813f081202540678ecd06e62e4c26240118026132426884d709aa3dac7b88499064216e4008801503fe009c00d8e8f02e60b8c04a81568037087c07c810b04e5005626484d709a2005427b8272802b132426884d701f2378c0b48e8e8023134426484d71ed6004c7b88499064216e426a83d309660844125817d002a068c2958de3147605a40b5816d07be0b8c09f86ff1e26379c008809d0036386c5be401b803608c41df81470986077401b401b9a4a35bc64481dd02f1005600984c909ae3dac26a81ff012a055c0874013805203c476681eb01fe135c014802301fa002c26a8061016a132400d815d0026176400a804106d20cd2011c07303e61cb2009c02909ae1354264801b02ba07ac07f806101fa002c05a85d907da021c0118b2f00260da41fc830e816b02d46d340f189ae13240f580ff0132022c21281e303e61762030c1eb01fe132426884d7042a16e40f987f6805307ac07f802909ea03f47098072805307e40148e2100a2135c0fd86a5099207ac07f82a900c2026404d84731f4e0092030c1fb0d4a0f640ae809b009e052c0fb402989ae134401481f303aa106c00e822102be20bc1274029899207ac07f82a909a2135c26a802902f602d40fa80fd083608542ec800b00c20ebc38f811a80c313540fc86ed025a03c41768527058d00a626b84d503f213240f580ff05520ab42ec84b5050a125c014847900c20bfc17e8aab07fd018626a830f0a4e0092014c4c903d603fc15482ad096a125c26a806100523b62156c1eb01fe1104275402989aa07e426481eb01fe0aa42ec864f073e00a40b98717055907de264801f03fe0aa40fb82ad80e61264258866b00490aa6257807304b1027600f84111b4e01fc18d809c84df042c1e64241889e1a0209ac0a1069a04d208dcec5049d037e5de811b184d035e06b8ecd175a2ee406f85db0c562e141848b9b048208a422e8037174615ec3258bb681bf3ccc5c240d781be0bfc06b40df84de2eb41548bb717722e14227832d01be2eba154c26f051f0bb45d6426f85ce04b626a830e81bf2e6c06f850905b204b401b83d51745035e137832f01ad09be5c28baf175a3ccc2ed862b0bae17fc5dc84551b560c245cd82af1c21035e5db8bad06ea0e3c5d9803701ae1a82131c01f027a3cdc3d8422d878a3fca0efc0f7121a00da0e6c3870ed903d600b80f6817302e407a41c98f920a0c3c541b790a20a0c4bf415590a60a0c4c041518cda1dd2097c0f70bee00da095c34f0c8d041e23e84ff020d03ee0db8bd080a715440b8405180760c340298435018a1a941ec8f0503fe041404e805102aa3ada046c463054d014e04180c500a61adc1828ea700c61aa404683d702020a0c09580fb12da077c2cf8de90b760992095c083050604043fc87c7032a077c2d08579077a04aa07dc35112d6027c2c4408d818a014c35b83051d4e07fc72c830d003e0a4c260816f04de0b8c24c86b480a700ec782805300a20314046830d060a018c26b90090b4e357c66880fb128a251c3dd81a50a32072207dc12f0085023601d8f0500a2054424880fb061a0c1480487e70b4e010c6b88d73011a14144a440fb887a03ea0a8c0fb087a095c07dc305018a018c0a8822d04c63a9c0ff82d301f61be44d089a30f9e257c23881cc81f738c407d83a70a621862131c0c51df2267418683050616098a116c30d060a0c2c06280631df208b4131cc69021b043433e422d9342268c0d287ce839b027c07041a5814211bc0704151861a0c2c06280831df208fc4d083bd0ed904be1858083051211da046ccd103ae321a03dc07b011a04bc490409780f620cc04b892b02020234490827d1dd625640d2852b115904be15c88ad0136251a04bc07b011a248415a893f05720cfc4564087812e021c1f6408d811a22b403d812f127e0aac49983b300f604bc49f8f3f02a2256479e876e82a302343c188ac825f023480e88ac811b01ec0a887c11066064400f82b7056224fc49981a503f20a3c4ac89131256030404f8623034e04bc29c407b80f624fc4ae869d115a02341598920811b01ec49f895d0d3a22b40a881cd12b23cf4154808d126632f479f41cd92ba12cc174894680f7257432b895d00f605a434e88ad12420ab470b893280f7257434e88ad034a25641f88f3d0a9a20cc0738151003e378c13b82630526248449582ad1caa24cc1df84f100f6170a0d2ca3b1242069415c895c834b3d6c4a3415182a207f449f415182a206944ac4151859e20cc2a383bd02a209dc1438f3f1242024445682a91c6624cc30d86171b761814304822d12a5) (ReplayFast.packedGroup 6 0x1dc03380ed0316000405e85691bd211a4200825f05190086613827700f2117463d844f000a352412385d50b1e16542c985ff0b8a18ac0f2850508ce140415d8471029e0082043c005061a006203cc29900f20014043808b012e350412b8642812f35241bf8c26811701040438d1118f6022c0ee81d7177a3c246604023808235240118f971a8a0ddc6a0408b98f600146a480871a2208f40de85930c5611746fe402382b6008a043c0791e0e309c0028d4900f20a641bf8d410c860a447674079853633da036c6291bf9018641a82b51049006e1c38be50716320a00cc76d039a1cda00ac233070e08ba009c01b03460064002806104aa08dc27981f903a200541da830d0025005600d8551000a00642958e0f002a007c24484e100b2014c232832f062901860fc8061003600143f385511bc605b40b4852b1c1e006400a801f00da01ac266830309f61954204800b07b63ef423d843880db3b3c0b783c506cd018600d85511bc600b60b4801f09ea0a9200dc1fd052a07e400a80050032137c02c83e10fce0a4c39c801b0ab20cc401686c90e8201840328191017615b430e8e6d137225fc3aa896080c31f5c3ec87c5032a36fa00dc01f00360c842308015000a006426f805900f211d40bd827101920de2016c85310a220dc31a878a80370054002801909be0a4c14a873903f201643f3801f00c21564016809b003500b6206809901160cbc059802d02861bfa030c5510b0a01aa014cc5d0e1500660028019052a4074011c25101aa3d9a00cc0f50031006e36087cf12f2268c48d895f0eaa020a00cc52b01ed00560fc82ed002a006426b84df05260a5400d822b1ba600aa00dc0190526074417684d70a2a0a5430a830b03fa006c011874101f616f40ec85be804701ec412890f123e248c3df84710bde3b9a00dc29509be0bb430a82ff061607f400f86cd0d921b04796809b05d61d9410280ef067a2f743a78c9280330bb430a82ff002a0c2c2a881fd1bc605b4002823904ae0c1c0b784e103a205d408f8c71104900563038015052a03d200ac307086201142a881fd003e14ac6f1816902da001417f84e102de12240b885111d1e0d1c7cb81ab05e619841df82310a0e0a0c15886528027383c00280150a5a148c29785af1bc605b40098c711ffa1b22009c013012d005600a82a502d21c0a00ac01500f626043ec896310a605540e38300802b383c00980050e2605642a88de302da14ac7078307060631c41ad86c90d821d941a180ef065e1f74384806101c20722009c90f0f6a146448f4011802222f4408828111710046008881704f2204a008c28704fa2332002c4d109ae004c008801503fa007c6f18e0f02da00a400280191062217433b879b1132211413d8471036e188425984b11bd2226c318853d1bbe020c18d82308033001401484d1002a135c6f181691c1e14ac00f801100320a0c14488d112fe12cc27589db1d1e0ac44e0401989a2135c6f181691c1e14ac00f872b115612cc275895b1d1e0ac449840058032006c01484d1002a135c6f1816d02d2061c70780130a5607f400f8011099213541de802300da0c842758005092a126407b846d05463e341a885f7181a1c8c11281c880db0ef42dc8e8f00f201b41df875b1f1901b6141806d11aa1e9473988b280db3ba44ea82b1137d008e03d82830512234c4ee8155056213ac74789c28033006c01484d1002a135c6f181871c1e14ac0fe801f0022132426a8657095e17d412c8019074a0bc41f0846d08221e141de802300f60a240aa40239dc63e342fb86c9044a303200dc02909a2005426b8de302da05ac707801303fa007c00884d50046018c18280e90dc20274036801b0032021a036c0150026135c0fe84d10a56383c6f1818702d205b401184d5002200a4031830501d205ac370809d014a01b204ec01f0f3a217c13d885309661ff444e86bb0df62232011c02909a2005426b8de302d6383c009852b03fa00440e884c909aa008c06780e9013a207c42f827b10a612cc44e86bb05620ebc24f886a813b004c26b801503fa008c07480110a5600a42688de302da007c04e87870f1a09ec3c584b101063ba418d8794813b004c26b801503fa008c074801103a200a406784d11bc605ac00f84d506a206940708841107209ec41b84b30aba02741cf808681d301ec411878901c311c404f835101c1033e26a840501d1008e009801503fa00440e88023019e03a603d88230a321e22067c4d709aa1c4a052c3f1003e132426885431dd2109c30d8605014a1e343c4879704f60d24072878b06aa1e641ed84ea814b134428c8ee3108211b410a8da680db1e1c052881e8047135c00a8e0f002607f400f806d0036006404386ba8037134400a84d71bc605b40b481871c1e004c29581fd003e13242dc8e8f00f208c401185f50d760f8400d40238462007c01183e109f1027626b80151c1e004c0fe84d11bc605b426485b900f208c40b48e8f0a56007c07e82590016206c011407988ea369a036c02909a2005426b8de302d605a40c38e0f002614ac0fe801f0022074426484d507620ebc17f82f7092e0c841188e8f1d9e01e4036809d0cae17d41f0801b00f6214c13d885e813b08c414d809c80db32b467b8d0303b60124036409d99d20e04011407990ae20a4435878f0b5620ea014c4d1002a)))) (q (q (ReplayFast.packedGroup 6 0x7f40488095011a02540078eb5012200a40178035001e3ad400080951f0200a41118ecd018a0c3c0008eb501221a9c0628b070c721a0c35e8b8b0612117415b8806806b0ed400086a71f021cbc224400f805200bc048800f012a00dc3388ecd008e3ad47c180490606135475381d1006901267668047080e010a01bc0951d9a011c0f68036808f03141e285fc806f003c04880830156273471f403582423ad40008a35146627ec4b589cf14560afc1688471038e12ec2e98481020e32fa019c01f063500a604a8eb500020dcc34a800f826200a400786d0805307ec1224025800a00945dd8033171900967f28028802b001412d400f8982089c7b58b0704de0b8a003c00719ba005402b806b00b2137401282691d3a003c0f98fdd04d600741e783430b19009626e806b03a207540f9801d001e12fc2e5401589ba015c0e9805f1482364c6f681b300d601640e081130b220b4c00a801900d6016413683a505ee13d4012819d03421b22007c06b00b210740e083d106c5002603582230ace0052003c1c5006e0764023800909be01ac18e8049000e003c01a830500de012c78783e4809734f40358059038a1dac7768395009a17b2003c1c503b2137c02484510096001a037c2230ace100a003c31d00b21144028824300de0c141978c230032309419b8f0b1b3e001a037c31d00d601641f285950b2618bc3158f0b184a1da42358c06809b031435286ce80970c74035838b006a01341b3830519f234ec245804b0b1e05fc22e8cea809b01341828d3a809b115c02683950096163c2ab82f48097070c18e404997822dd43a34047806e002426f83870e660c22004c1c5001100de01b84df003500de63780368037006c0dc8c7e801312a402480088067075c5cc4009808e00dc0048393006501267a283670419011e254804704a6004c13f404784ae09d2019c323061a1a0a004c3230e160c345dd4001818a00cc5e98b9f08ba2e1c227801f010a023c0028bd5048600245d3800105ce0c1c17f80890e8a000c5e783ad178e24741cb8bcc800303140198bd500020e4c1bd8b7700de2f32019c091011e011c00080491f2e00cc5f380050de900ce04780490122021402381fb0186031c00f80d9079a00cc7cb800100ea02040ee800509be1a62019c01f000201d401980c5016e0c3c33f83cb05f20bec00280dd009618fc3518cd6809700046458c8d18c21672024c047000201d40fd804b0cfe001403b8c85191a0dfc0248be680ef02dc31f8ccf06f6335a025c303008e000401980050096322c646880318c5012e0628005008e000403a80c70186024404780b70096082c7c7815109be0df2037c091011e3e5a025cd5d06f6358a024c091011e030c063820a808f07ec04a804700922f9c04a8e40809302540238307009204746434049812a020a023c2e7000602dc03b80471b9606ec1b8844f0476135c693404785ce000c18380b7008e012c0248de700f201bc668407785ce000c05b80770c7e372c0238de71c822fca03ccd611e76335203bc44f1c8230e203ac2e7000a37d2013c0f7004e00da036c3bd10f5019e04180e70155016e37586e8807313040028eb880633f7c07b402f800a1f9a011c023000a0032011c607000100362f782088007000c00680008043031477c400d800a0c1c0448607088e06aa005c68917a5000e000830b00060004017800b0042001401c823f001a008c67281dd173d008e22581eb1b72163c2ff81e7004607746c38bc8804700dc1c58307008500365f38021060e0e2c643400b8016001464684df0046321a005c0030002001400584df196e003401881d90716335a018c38b17a9002e26f81f303d603fc17f84dd04e20d7427a8031000a03fc138800b09ba31a402d806700e20e2c680406798d2016c1b8802f1b72163c2ff806719da07846bc40678716177435f405b86e2300461c800f08ba0024604403184ce05847684021800a0082006cb7717ce07645f94003800600340028c711bce074402d8031007319bc69340318042095c37c844b00622ddc5cf8b8708ba00245d38745065100c601082570df200bc01887750e8a0ea2018c505089636e40ee85930f7a3392010cc8d17aa0774694400d80060004002800d128600c428280208063001437c80890062001417685148063004c09b899b02ee07fa011c38b17cd00863b08c8c801b00140e8859104ce1374009836b067204dc0124003861600066748d4718f601e40008d11046a01dc22e844f00da17fc0f480031b723b0c2c9400989162b6c1008e70800300245de8001002e038a004cc7b00f200c422780671a2207740df858f0bfe008422e81e508e216542e285b50b36000458582350bce002467b80d51a2231ec11a8031089e07740df85950b8a00146a480230a0a0af40a68d88801308d40f48075001a00240f288970362072c12e848d007207ba011cd1118f608d4018844f03ba06fc2ca85c51a92141415e814d0045019e63d8031000211742278067044609241268db919ee3524100858e80cf019c03bc0051a91019e0008017008231ec018845d0852090c2c782010b6e33da010cc7b006211740028d4918f614141218240800301e422e8c7b089e309c01a8087177a0084688823b01be07746dc858f0b2e16542c985ff0ae615942e0862b03d20794004800d0146) (q (ReplayFast.packedGroup 6 0x267c04d88c4813b009c04283ef010e1d4404d88ca810b021c04e80810136021204ec03108e23b8c0134087804e0fc4043803108e2063c0078ee6810f021c01781f90166009c01883f1029a027415b849b01ae029a04ec0b3012f0adc05b4087811e243c0438065106d021e018802707e2023c0538836806300c402ec013016500c601789bd010e009c04b80e101f20b3c15b805d1192054c42989b51d220ef430b8609006226bc0818ddb00f5025e04b80b3010e027404f81f912c50276013802f137a14fc4298087033204dc2b6861d06c1025e4298027077a1a1403d40278026009c13b8096804f247c05189b9001e000c013809d016621442a2806502720e24083409d9372028c007885103f225843aa829312fd025e059809710a1009e42880270a5602cc04bc0a3123e1a6c03280018002015a007c013012e027407e800f06a202cc15b802f1375027604b809b01f1025e0078013025202ca007c00f005e02da007c097001e02742a783c7030a021204ec097001e03e40708319013a03240bd8e44813b03e404b800f01c20c6404e80f901360ac407e409d862602f204bc13501460384273809d01820ef430d86170c0a182404b8031014a073c07280fd067e02a2018c3c50192060417b817b06aa00c41a14097826a028c04e80c10c46174c059839d012d04d6009878301660adc04041298f0600bc24d87830a8a0b3c1a7802f026a26ac465831f01ce1e0409482d6826b1e0c1a782b711820c7c4618103077216a444f413187ee401205cc2c309763da2000c063061a000405c412d82620082095c34501850276428809d06a2214a090c1eb0185041e0c982d10b9a15dc25b8e2e81f728740cf803681e7393406140eb9d4e030a06dc267025901c6114807081a3019406840b986de02e206bc855016e019449140cb809a024414184c100ed02e602b80b9000a0c340218d1907060c8c3488fd91a2d02e6185805781722edc02b8bad060e035c0218383177502e6147805785ce2e1406b8bbb175a015c1c68bb70f5a14cc164405781ae2eec06d8bac808f020c0238783020d011e083804704ee1a541e38038808f02ac02380b913ee24dc032819100ae04ac4fe4057808e015c4fc8103126e15ac2bb80e70b4902e607581070a9e0f1c6d7816d068e0bbc083804700ae27e449b854f078e36bc0b587830156040c032819101720ee407381250aea18041d180cb053a271202bc057020e0f0407980ab098e02e44f0829113be0fec1af40f381e6041a02bc10701060c7c4fb804703221a5407d8056820f27ec02389fd01fe04d40cc81071e9218742b680ba820f0ef4041405780ae00bc09040578106015c0238135201e27f202bc2df00ae0b0403d40eb88f2030a05cc0ab016603ac1e380f7010602e44fc83b900a204d45bd40b981723d4c1a08297040d02e618f80fb13fa27dc02380ab03160bbc09a858a816702e40598999020e0bbc19d85fb0ae20d3c0508144820f052c4cb8107076a212c1dc89731325052e3bc8107817202cc4cc8107117a052c4cb83f11e2905160a2884a82970f1c08380b9016626641a78f211001051e177858a820f212c059899901720d3c0508107132e150c1b0861d0ada0512083c42f131d02e64cc80b3020e0d444cb8991131e3a644ca831f13260f1c3c188d70352212c45e811b13363c84081813309ce0ee46eb8a9b017200fa083c991020e0c7c1e387831326212c79080f7077230da083c0c3020e265c4cc84791096263c16a8e4d1d4e264c4ca82ef02060eec7a4861b0c0a3a020a2ce791231050e03a88e906a223aa09fc0050a921432097c12f000d04de73b807a81af135c06b41118a6a044209ac57d008d04a614581288263037c80e8eac825f0d5c02540d99d4e0362096cf1104310066002830d0616006208ec0130185000600085ea816b000409a4053800202d200fc01f00a5046e000818c82270004380410f80020f22085c0010695041e00087ae815f007c05740ff80021dea07ec0010ec903ee00086c481f3000436040f1800208c2077c0010e4903b600086f281d300043bf40e380021ada070c0010d91037e00086a481bb007c27a40d980020efa049c0010125033e00f8436818f007c21940c580021e9a061c00103fd02f600087ca816f00043ed40b380021f32054c0010f91029600087d2814700043eb409d80021e2a04cc0010f75025e00087b4812b00043d0409180021ee2047c0010f89023600087ea811700043cf408980021fca043c0010fb1021600087ce810300043d1407980021f0a03bc0010fbd01d600087a880df00043c3405780021fea026c0010f21012e00087ec809300043f8404780021fa201bc0010fe9003e00087d4800f1fbc000c091012a0214000800f0522137c26b8089008e364c04781fd018a007c003852f006e032c0548144806f025400784df09ae022414880cb0672085c6c8867c800f0254007801f04e207f427a80ca8003030c04780c70832003c0fe8297010a007c1cd85a3012a3ad400084d7000e2c1c133822b0d960ce428982c50949001e00784df09ae030c04780c7083207f414b8085003e0e6c260803704ee031416582ff000d011e062830e806f025401b81fd129202ac49b82b30cae246a01bc1fd09fa0254338403584ee001a018c311062d00a60208030801f) (ReplayFast.packedGroup 6 0xfbc00e80110016001c0c180811e2a1b92008c007003a0ef40084007805e001c00a801d03da002c00c8f83006614a4213861d0ada00b401e88ed006e21ea01ec0190066002c00e81ed1f0614a4213861d0ada00b400a8007007a239c01b8874807b001c00a801d03da002c00c8f83006614a4213861d0ada00b401e88eb008e0c4401f8f1511c9011e273855b02c639e440b403f9f06109c4758e07068a22d201ec01d03da002c00c8f83006614a421386170c12394c1888007002a18742b6802d1bae00dc43c8e071e2a21cc438883d05ee279a01bc065014e01f409b4007803a07b400580191f0600cc29484270c2e18240168037000e01d47da82b9025e003c00880e913c2019c1418076802b00740f6800b00323e0c0198529084e185c304810b028600f41a88037002a001a01ec00b021600640a1801d03da3e0c0198529084e185c3048a1d002a2852019c01d001600cc01e80c28067030c019802d00ca00740f6800b016a00fa01ec10f0112011c726803c807f01744384033803a00cc01f80c3003207b4779805d11c900fe0618089003a002c0238e4d021e00f60858e19011900ce023801d006600dc28b861d0c66022400580c31c9a042c046846f090900ce005801d0066042c07980fe806700740f68ef30016024c215861d008e15b405f809f0066282472689688067007406181ed008e3bcc7268a0707e6029c438401d801600740178a1a803b002c50c802d003a00cc0858049140a028401e809310ee019473c858b0ad60bbc2bb8083056228344f186e11db23b740b98fa5053d00f60498049078a21dc50680651cf239a40414033803a05340058033005e1a5a019c00b009200b4019806510ed00ce005801d01260124016887701ce00cc4e381af0202048c2ba8de90b76099439d8966806700bc50d8033045a2832019c093010615d4300860900d20ac4509814913c5007600588e90033026c023400b801600bc50e8019142a139c0448047005a0d4c43c8065078e10bc7fc88eb02d604cc01f8a0f063e080c1728a0706aa02847da8613034e0ae44e4882d001d00660988046802b394c188812a8017011c0058e99063e021400c804b000e004427383b902060f1c2178ff90ac601d40b680e7039e00543068577024e09dc06586ac80330214023802f00320f1c2178ff9102e05a415c800f0f66146a00cc02d00160c7c0238e9900ca153c1e39005000a00640618479068a1774195826080330b3406f803d09c202ba00ac2b9001e12c4019400b878e002c0428047005a0054500900111ca02340a0887101a2280a00ac0150016011c80080850a7a11bc1a78075009605040038ff9017205ac15c8077001e0a7406240158016011c8008085002a01d4046804b08de00142f9800d0c6e0fdc2e38dd7000d0056023802d00060b9c0059001010a0054472801d061e0064002800d07ee3b7c10e82b906110076023802d00060b9c71d83050e920074002800d07ee0d943ab8cb6802b00b400182e7010a0054177808a802b11bc18780630be618dc2b780ba8017011c0a09001010a00bc01690051ff212fc10182e507c2046c0b4816b07620d541778087001600541a788e510e204cc7da86130b023f0200ac29f01d1002e01680470282400408d8ff902d612fc1d882ef010e080c1aa8085002a0b6c002800b00ea02347da846f095a183a005c08b10e20194005408b88de0cec27685f2810f001c5018875069e01942c54085808e00b4017803710f60644032854f078e10bc7fc818511da05ac50b808514220ee4081803f01060d5c28e8dc2810b00bc01b831f0dc2282407d8146806b00d401340738fc601cc23240838206039c1dc8124805b24dc04d802d005e1a4a016cedd005e00b4047882b00f6024449e83510a860d8430b86090c36181449d83e3077a229420480691ade0f1449c402d878e00b47fc408185ee03aa037c291001d019e03a8f6f00ed01767268046809b0944632800e8073094c11b800e804f08e412b800e802300bc045801100de004c15b804c8023026c041400f80ba009c04e80670ba215bc0408097001e021c0cb83c7035200440b280bf022e046461b40118022009c04e8067200a0f842a783c7030a020404b800f0ba2171c2e48545010a065c15f802f0072232c46280a302ce394404f80a1062222c41a288c08147058c2fc4039804e019c2a783c7030a00bc01c82b7136d00e6013809d200a0f842e8857f010e04cc7e04011804e0274033854f078e06142e885c70b9a18140438085059e09dc1408015007200444bd806912f9027604b8087010a0b3c017839d05ad019e04b8081001e021c04280670272246a04bc085119200bc15b89bc810f0214017849a810b1e0c0134081804e02143c18080810b004c059802f012d00c60028488804f021c04280b3005e009c05b82ab011e02f2013c09d004e00c400780850166066c81586230ba6182c043802f011e19341458108811f03747554087813a009c018800f010a02cc0cd902b0c46174c043802f09360e7444f4085810a021c04781f91161023e0fc809d010a00c4013808f106e38041de861d0ada243c01380310a86003c0328e7902ca14ac13b8e6a813b009c1f183ef010e027446588c5015613bc09f409d805e026c3a84085810e009c04283e107c6048404e8e0b09de))) (q (ReplayFast.packedGroup 5 0x1426b8255002e0004007800504aa0104069400b81d23b940064001800a006404d80050006002c00f822305220c2426b8255002a0014000844500221d4c0d68746803b135c00e401f801e001426b80f504550076002824300e10016001800b003a0474010801f023a00740f88005004e03542078d8880430074007800500423c1c08a40218002090c012401f81b60374312401d800a0024124800b006a137c00440158e1a0752008c001178607646634001800a01440ae8055009e00740318001059a0b4c186803b01360044007841904560c2c0864011803a018c21e80008017004c00587830021002e00f8007005e01ec06182d70d26008400a86651dca002a00ac02f05ae1a4c0618021003e0054003807b056e2284140873b1dca22a200fc011003e10bc04c401f800e00bc03c82b7012900460178015003e00444ad8759000d00460038011050e0a0400780070d26008449682b71141008610783a105390046003819300f63f242e8861f0022030403c401f805e007c39482630d65007e00a83bd000e007c00e82e0803f001c017807b06a201e407782b5027a1ecc007401d84ee002200ac013000e00bc41a871b00c20adc131880c802319d4700400d8dba0e42004c009002a00140144009803a004c0618007005e005400480050006007c1878ea70f060ed4008809b0e3a038c006866500ae1c9c1708052803f004c061801503e2103a00ec005009a00743c18013060600c47558005005e005406a80cd003e003c09d8704803f004c002830309c200740618015018e044a00ec3030062004c0618015000a006407b801d00be364c0208213036a01fc039401d81aa13840618041020a044a00cc005009900560028026801300140018305061a0054007802100110056002830d09c200c400a8465003e030c12b804d01aa1bda00ac015000a0c34270847f009e12440968112802b00141868003007201643b4806a8007001400a802f060e0bfc2448003023a3aac15082a51dba00740b481731ff21b846f98edd07ba1024015400380260bfc075830b002a004c18382ff003a000c00c80c28007000c0614019802a0c1c2448ae31d7212f4067807308820cac0888e410071000e003802f00060364078828b0086015c1de806501d9000e003802f05ce000c03d86b1023e008c00c8079129e256c332846f09d21b9c02d401d802a009c00a8013018602c40568045036a013200cc00300f6008c3f3894f1dca01e200ac30705fe135c18582dd01ea0bfc26b830706160b74007822b0e8a0bb4015401189be001402680d51b69002e39d894e800f00740038ff5003a00bc003806d003a) (q (ReplayFast.packedGroup 1 0x9dc0028003001a0ce400588de800701bc00a400189ae000c26f80010035003e11180f4801b1c4408e40058492003a000c001000a0062000c01d001e) (ReplayFast.packedGroup 0 0x240098001002e000c00780008007135c3f380070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20442 : (runProg 6 (evenMask 217) (s20442,get4 s20442 0) p20442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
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
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h30 h38 h42 h70 h76 h84 h86 h88 h94 h100 h104 h106 h116 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u82 := (R u88 (R u86 (R u70 Z1114 70) 86) 88)
  have u118 := (R u88 (R u86 (R u70 Z1118 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,Z5726,Z1235,Z1235⟩,⟨Z2388,(R (R Z7075 u85 85) u104 104),Z2388,Z2388⟩,Z3716⟩,⟨⟨(R u65 Z238 65),(R (R Z5024 u38 38) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1400,Z6120,Z1400,Z1400⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z7255 u82 82) u118 118),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,(R (R Z4054 u76 76) u84 84)⟩,⟨⟨(R u15 Z518 15),Z5178,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u100 Z1848 100),Z6492,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u30 Z3186 30),(R Z7613 u104 104),(R u30 Z3186 30),(R u30 Z3186 30)⟩,(R Z4334 u38 38)⟩,⟨⟨(R u79 Z754 79),(R Z5518 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u42 Z2147 42),(R (R Z6749 u82 82) u85 85),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3458,(R Z7844 u118 118),Z3458,Z3458⟩,(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4920 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1287,(R Z5791 u38 38),Z1287,Z1287⟩,⟨Z2454,Z7117,Z2454,Z2454⟩,Z3763⟩,⟨⟨(R u15 Z309 15),(R Z5060 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6155,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2956 113),(R (R Z7300 u85 85) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4118 u76 76)⟩,⟨⟨Z585,(R (R Z5232 u84 84) u120 120),Z585,Z585⟩,⟨Z1911,(R Z6575 u104 104),Z1911,Z1911⟩,⟨(R u63 Z3247 63),(R Z7667 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4428⟩,⟨⟨(R u79 Z788 79),(R Z5555 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2212,(R Z6789 u85 85),Z2212,Z2212⟩,Z3514,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4958 u76 76),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u30 Z1305 30),(R Z5832 u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u113 Z2535 113),Z7162,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3861⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z5107,(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6232 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7355 u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4172⟩,⟨⟨(R u79 Z656 79),(R Z5267 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2024 u104 104),(R Z6632 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3268 63),(R Z7748 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4520 u38 38)⟩,⟨⟨Z888,Z5594,Z888,Z888⟩,⟨(R u100 Z2273 100),Z6843,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3585,(R (R Z4781 u84 84) u120 120)⟩⟩,⟨⟨⟨Z139,(R Z4990 u76 76),Z139,Z139⟩,⟨Z1362,Z5984,Z1362,Z1362⟩,⟨(R u113 Z2738 113),(R (R Z7194 u82 82) u85 85),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3994⟩,⟨⟨Z455,Z5137,Z455,Z455⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6290,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z3120 124),Z7394,(R u124 Z3120 124),(R u124 Z3120 124)⟩,(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R u15 Z728 15),Z5427,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2128,Z6687,Z2128,Z2128⟩,⟨Z3327,(R (R Z7780 u104 104) u118 118),Z3327,Z3327⟩,(R (R Z4610 u38 38) u120 120)⟩,⟨⟨Z1037,Z5657,Z1037,Z1037⟩,⟨Z2348,(R Z7040 u82 82),Z2348,Z2348⟩,Z3642,(R Z4829 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4900,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1257,Z5731,Z1257,Z1257⟩,⟨(R Z2397 u106 106),(R Z7100 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3733⟩,⟨⟨(R u70 Z282 70),(R Z5030 u76 76),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1408,Z6132,Z1408,Z1408⟩,⟨(R u49 Z2920 49),(R (R Z7274 u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4066 u76 76)⟩,⟨⟨(R u15 Z531 15),(R Z5187 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1859 100),Z6540,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u30 Z3197 30),Z7623,(R u30 Z3197 30),(R u30 Z3197 30)⟩,Z4372⟩,⟨⟨(R u15 Z759 15),Z5528,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u42 Z2151 42),(R Z6759 u82 82),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3464,(R (R Z4734 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4925 u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1293 30),(R Z5802 u38 38),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2478,Z7131,Z2478,Z2478⟩,Z3810⟩,⟨⟨(R u79 Z331 79),(R Z5065 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u30 Z1503 30),Z6168,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u42 Z2982 42),Z7322,(R u42 Z2982 42),(R u42 Z2982 42)⟩,Z4132⟩,⟨⟨Z589,(R Z5243 u84 84),Z589,Z589⟩,⟨Z1923,Z6584,Z1923,Z1923⟩,⟨(R u127 Z3251 127),(R Z7672 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4458 u120 120)⟩,⟨⟨Z811,(R Z5563 u120 120),Z811,Z811⟩,⟨Z2230,Z6814,Z2230,Z2230⟩,Z3524,Z4757⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4967 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,Z5856,Z1317,Z1317⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z7169,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,Z3875⟩,⟨⟨Z406,(R Z5112 u120 120),Z406,Z406⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6246,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u124 (R u116 Z3099 116) 124),Z7361,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,(R Z4180 u120 120)⟩,⟨⟨(R u79 Z660 79),(R (R Z5284 u38 38) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2029,(R Z6640 u104 104),Z2029,Z2029⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7753 u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩,Z4532⟩,⟨⟨Z940,(R Z5605 u120 120),Z940,Z940⟩,⟨Z2316,(R Z6856 u104 104),Z2316,Z2316⟩,Z3614,Z4813⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4998 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1376,Z6007,Z1376,Z1376⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7220 u82 82) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z4002⟩,⟨⟨(R u42 Z475 42),Z5144,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6404,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z3140 63),(R (R Z7446 u85 85) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4238 u84 84)⟩,⟨⟨(R u79 Z742 79),Z5463,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2134 u106 106),Z6700,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3392,(R Z7818 u104 104),Z3392,Z3392⟩,Z4636⟩,⟨⟨(R Z1048 u22 22),(R Z5676 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2354 42),(R Z7047 u82 82),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3649,(R Z4850 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4907 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1264,Z5742,Z1264,Z1264⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7108,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3739⟩,⟨⟨(R u86 (R u70 Z287 70) 86),(R (R Z5044 u76 76) u120 120),(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨(R u124 Z1424 124),Z6140,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2935,(R Z7282 u82 82),Z2935,Z2935⟩,(R Z4080 u76 76)⟩,⟨⟨(R u79 Z556 79),(R Z5214 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1871,Z6548,Z1871,Z1871⟩,⟨(R Z3226 u94 94),(R Z7645 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩,Z4406⟩,⟨⟨(R u15 Z763 15),Z5534,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u42 Z2155 42),Z6767,(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3489,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4933 u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1297,(R Z5810 u38 38),Z1297,Z1297⟩,⟨Z2503,Z7136,Z2503,Z2503⟩,Z3826⟩,⟨⟨(R u79 Z343 79),Z5088,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u30 Z1510 30),(R Z6188 u82 82),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u124 Z2995 124),(R Z7330 u118 118),(R u124 Z2995 124),(R u124 Z2995 124)⟩,Z4140⟩,⟨⟨(R u15 Z621 15),(R Z5254 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u70 Z1968 70),Z6600,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u127 Z3255 127),(R Z7680 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4470⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5576,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2240,(R Z6822 u104 104),Z2240,Z2240⟩,Z3542,(R Z4765 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4975 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5870 u120 120),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2549 49),(R Z7178 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3885⟩,⟨⟨(R u65 Z434 65),Z5123,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1631 u24 24),Z6262,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z7378 u104 104),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩,(R Z4196 u84 84)⟩,⟨⟨(R Z693 u6 6),(R Z5299 u84 84),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z2050,Z6655,Z2050,Z2050⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7759,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩,Z4540⟩,⟨⟨(R (R Z965 u84 84) u115 115),(R (R Z5622 u38 38) u120 120),(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨Z2327,(R Z6865 u104 104),Z2327,Z2327⟩,Z3618,Z4818⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5004 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1390,Z6015,Z1390,Z1390⟩,⟨(R u63 Z2815 63),(R (R Z7231 u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4032⟩,⟨⟨Z502,(R Z5159 u38 38),Z502,Z502⟩,⟨(R Z1787 u36 36),Z6455,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z3154 127),(R Z7571 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4250 u84 84)⟩,⟨⟨(R u79 Z746 79),Z5495,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u42 Z2139 42),Z6735,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3399,(R (R Z7825 u104 104) u118 118),Z3399,Z3399⟩,(R Z4684 u120 120)⟩,⟨⟨(R u88 Z1161 88),Z5694,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2361 42),Z7058,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3665,Z4855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4912 u38 38) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1282,(R Z5747 u120 120),Z1282,Z1282⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7112,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3759⟩,⟨⟨(R u86 (R u70 Z292 70) 86),(R (R Z5051 u76 76) u120 120),(R u86 (R u70 Z292 70) 86),(R u86 (R u70 Z292 70) 86)⟩,⟨Z1447,Z6148,Z1447,Z1447⟩,⟨(R u113 Z2947 113),(R Z7294 u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4100 u76 76)⟩,⟨⟨Z574,(R Z5224 u84 84),Z574,Z574⟩,⟨Z1899,Z6556,Z1899,Z1899⟩,⟨(R u63 Z3232 63),Z7651,(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4420⟩,⟨⟨(R u15 Z767 15),(R Z5539 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2197,Z6778,Z2197,Z2197⟩,Z3496,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4953 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1301 30),Z5824,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u49 Z2515 49),(R (R Z7156 u104 104) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3832⟩,⟨⟨Z360,Z5102,Z360,Z360⟩,⟨(R u30 Z1519 30),(R Z6212 u82 82),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u63 Z3036 63),Z7338,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4154 u38 38)⟩,⟨⟨(R u79 Z645 79),(R Z5262 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1983,Z6616,Z1983,Z1983⟩,⟨(R u127 Z3261 127),(R Z7687 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4498⟩,⟨⟨Z879,(R Z5581 u120 120),Z879,Z879⟩,⟨(R u42 Z2246 42),(R Z6827 u118 118),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3559,(R Z4773 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4980 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,Z5960,Z1341,Z1341⟩,⟨Z2700,(R Z7184 u82 82),Z2700,Z2700⟩,Z3980⟩,⟨⟨(R u65 Z447 65),(R Z5129 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6276,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z3113 124),Z7387,(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R Z4206 u84 84)⟩,⟨⟨(R u70 Z712 70),(R (R Z5307 u84 84) u120 120),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z2109,Z6671,Z2109,Z2109⟩,⟨Z3320,(R Z7768 u118 118),Z3320,Z3320⟩,Z4552⟩,⟨⟨Z973,Z5643,Z973,Z973⟩,⟨Z2343,Z6870,Z2343,Z2343⟩,Z3633,(R Z4823 u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5009 u76 76) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1395,(R Z6104 u82 82),Z1395,Z1395⟩,⟨(R u127 Z2852 127),(R Z7237 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4040 u120 120)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5167,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u100 Z1798 100),Z6475,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z3165 127),Z7592,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4320⟩,⟨⟨(R u79 Z750 79),(R Z5512 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u42 Z2143 42),Z6742,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3437,(R (R Z7832 u104 104) u118 118),Z3437,Z3437⟩,(R Z4698 u120 120)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z5719 u38 38),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2377,Z7064,Z2377,Z2377⟩,Z3684,(R Z4872 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4890,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1236,Z5727,Z1236,Z1236⟩,⟨Z2389,(R Z7081 u85 85),Z2389,Z2389⟩,Z3718⟩,⟨⟨(R u70 Z275 70),(R (R Z5025 u38 38) u76 76),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1402,Z6123,Z1402,Z1402⟩,⟨(R Z2883 u24 24),(R Z7256 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R (R Z4056 u76 76) u84 84)⟩,⟨⟨(R u15 Z519 15),Z5179,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6535,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z3194,(R (R Z7616 u104 104) u118 118),Z3194,Z3194⟩,(R Z4360 u120 120)⟩,⟨⟨(R u79 Z755 79),Z5520,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u42 Z2148 42),(R Z6751 u82 82),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3460,Z7845,Z3460,Z3460⟩,Z4718⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4922 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1288,(R Z5792 u38 38),Z1288,Z1288⟩,⟨Z2465,Z7128,Z2465,Z2465⟩,Z3764⟩,⟨⟨(R u15 Z314 15),(R Z5061 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1496 u94 94),Z6165,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2958 113),(R Z7301 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4122 u84 84)⟩,⟨⟨Z586,(R Z5234 u84 84),Z586,Z586⟩,⟨Z1917,(R Z6576 u104 104),Z1917,Z1917⟩,⟨(R u127 Z3248 127),(R Z7668 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4434 u38 38)⟩,⟨⟨(R u79 Z792 79),(R (R Z5556 u38 38) u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2214,Z6806,Z2214,Z2214⟩,Z3517,Z4754⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4960 u76 76),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u30 Z1306 30),Z5834,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u113 Z2536 113),Z7163,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3866⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z5109,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6234 u85 85),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z3056 127),Z7356,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4174⟩,⟨⟨(R u79 Z657 79),(R (R Z5277 u38 38) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2025 u104 104),(R Z6635 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3272 63),(R Z7749 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4522⟩,⟨⟨(R Z889 u22 22),(R Z5595 u120 120),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u124 Z2274 124),(R Z6846 u118 118),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3601,(R Z4783 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4991 u76 76),Z141,Z141⟩,⟨Z1363,Z5991,Z1363,Z1363⟩,⟨(R u113 Z2743 113),(R (R (R Z7195 u82 82) u85 85) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3996⟩,⟨⟨Z459,(R Z5139 u38 38),Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6291,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3124,(R Z7422 u85 85),Z3124,Z3124⟩,(R Z4232 u84 84)⟩,⟨⟨(R u15 Z732 15),(R Z5428 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2130 u106 106),Z6688,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3352,(R Z7781 u104 104),Z3352,Z3352⟩,(R (R Z4612 u38 38) u120 120)⟩,⟨⟨Z1038,Z5659,Z1038,Z1038⟩,⟨(R u42 Z2349 42),(R Z7041 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3644,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4902 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1259,Z5738,Z1259,Z1259⟩,⟨(R Z2399 u106 106),Z7101,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3735⟩,⟨⟨(R u86 (R u70 Z283 70) 86),(R Z5032 u76 76),(R u86 (R u70 Z283 70) 86),(R u86 (R u70 Z283 70) 86)⟩,⟨Z1411,Z6135,Z1411,Z1411⟩,⟨(R u49 Z2921 49),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4068 u76 76)⟩,⟨⟨(R u79 Z550 79),Z5189,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6541 u104 104),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z3198,Z7626,Z3198,Z3198⟩,Z4374⟩,⟨⟨(R u15 Z760 15),(R Z5529 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2152 42),(R (R Z6762 u82 82) u118 118),(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3465,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4926 u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1294 30),(R Z5803 u38 38),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2479,Z7132,Z2479,Z2479⟩,Z3813⟩,⟨⟨(R u79 Z335 79),(R Z5069 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u30 Z1504 30),(R Z6170 u82 82),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u42 Z2984 42),Z7324,(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z4134⟩,⟨⟨Z590,(R (R Z5244 u84 84) u120 120),Z590,Z590⟩,⟨Z1955,Z6587,Z1955,Z1955⟩,⟨(R u127 Z3252 127),Z7673,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4460 u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5565,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2236,Z6817,Z2236,Z2236⟩,Z3536,(R Z4759 u38 38)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4968 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1324,(R Z5857 u120 120),Z1324,Z1324⟩,⟨(R u49 Z2546 49),(R Z7172 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3881⟩,⟨⟨(R u1 Z414 1),Z5114,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6254,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u124 Z3101 124),Z7371,(R u124 Z3101 124),(R u124 Z3101 124)⟩,Z4186⟩,⟨⟨Z669,(R Z5288 u84 84),Z669,Z669⟩,⟨Z2038,(R (R Z6647 u104 104) u118 118),Z2038,Z2038⟩,⟨(R u127 Z3293 127),Z7754,(R u127 Z3293 127),(R u127 Z3293 127)⟩,Z4534⟩,⟨⟨Z941,Z5607,Z941,Z941⟩,⟨Z2318,Z6859,Z2318,Z2318⟩,Z3615,Z4814⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4999 u76 76) u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1382,Z6008,Z1382,Z1382⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7222 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z4006⟩,⟨⟨(R u42 Z478 42),(R Z5145 u120 120),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u100 Z1751 100),Z6411,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u127 Z3151 127),(R Z7448 u85 85),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4240 u84 84)⟩,⟨⟨(R u79 Z743 79),(R Z5477 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2135,(R Z6711 u118 118),Z2135,Z2135⟩,⟨Z3394,(R Z7819 u104 104),Z3394,Z3394⟩,(R Z4638 u120 120)⟩,⟨⟨Z1129,(R Z5679 u38 38),Z1129,Z1129⟩,⟨(R u42 Z2355 42),(R Z7048 u82 82),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3651,Z4851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4908 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1265,Z5743,Z1265,Z1265⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7109,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3741⟩,⟨⟨(R u70 Z288 70),(R Z5046 u76 76),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u124 Z1427 124),(R Z6143 u104 104),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2940 113),(R Z7283 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4086 u38 38) u76 76)⟩,⟨⟨(R u79 Z557 79),(R (R Z5219 u84 84) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1892 u38 38),Z6551,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7646,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,Z4408⟩,⟨⟨(R u15 Z764 15),Z5536,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u42 Z2156 42),(R Z6772 u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3491,(R (R Z4742 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4934 u76 76) u84 84) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1298,(R (R Z5811 u38 38) u120 120),Z1298,Z1298⟩,⟨(R Z2504 u104 104),Z7144,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3829⟩,⟨⟨(R u79 Z344 79),Z5089,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u30 Z1512 30),(R Z6196 u82 82),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u124 Z3004 124),Z7331,(R u124 Z3004 124),(R u124 Z3004 124)⟩,Z4142⟩,⟨⟨(R u15 Z622 15),(R (R Z5255 u84 84) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6603 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z3256 127),Z7681,(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4472⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5577,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2241,Z6823,Z2241,Z2241⟩,Z3543,Z4767⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4976 u76 76) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1338 u82 82),Z5883,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2550 49),(R Z7180 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3886⟩,⟨⟨(R u65 Z437 65),(R Z5124 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u88 Z1649 88),(R Z6266 u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u124 Z3110 124),(R Z7379 u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R Z4198 u84 84)⟩,⟨⟨(R u70 Z702 70),(R (R Z5300 u84 84) u120 120),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6656,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3300 127),(R Z7761 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩,(R Z4542 u120 120)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z5628,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2328,(R (R Z6867 u104 104) u118 118),Z2328,Z2328⟩,Z3619,Z4820⟩⟩,⟨⟨⟨Z194,(R Z5006 u76 76),Z194,Z194⟩,⟨Z1392,Z6016,Z1392,Z1392⟩,⟨(R u63 Z2826 63),(R Z7233 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4034⟩,⟨⟨(R Z506 u76 76),(R Z5161 u38 38),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1788 u36 36),Z6456,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z3162 127),Z7573,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4252 u84 84)⟩,⟨⟨(R u79 Z747 79),Z5499,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u42 Z2140 42),Z6736,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3418,(R Z7826 u104 104),Z3418,Z3418⟩,Z4690⟩,⟨⟨(R u88 Z1162 88),Z5704,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2364,(R Z7061 u104 104),Z2364,Z2364⟩,Z3668,(R Z4856 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4916 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1283,Z5749,Z1283,Z1283⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7113,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3760⟩,⟨⟨(R u86 (R u70 Z293 70) 86),(R Z5053 u76 76),(R u86 (R u70 Z293 70) 86),(R u86 (R u70 Z293 70) 86)⟩,⟨(R u30 Z1452 30),Z6149,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2952 113),(R Z7295 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4108 u76 76)⟩,⟨⟨Z579,(R (R Z5226 u38 38) u84 84),Z579,Z579⟩,⟨Z1900,(R Z6564 u118 118),Z1900,Z1900⟩,⟨(R u63 Z3233 63),Z7655,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4422⟩,⟨⟨(R u15 Z768 15),Z5541,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2198,(R Z6781 u85 85),Z2198,Z2198⟩,Z3498,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4954 u76 76),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1302,(R Z5825 u120 120),Z1302,Z1302⟩,⟨(R u49 Z2518 49),(R Z7157 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3837⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z5103,(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨(R u30 (R Z1522 u22 22) 30),(R Z6216 u82 82),(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u63 Z3037 63),Z7339,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4158⟩,⟨⟨(R u79 Z646 79),(R Z5263 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2002,Z6627,Z2002,Z2002⟩,⟨(R u127 Z3263 127),Z7736,(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4502 u120 120)⟩,⟨⟨(R Z885 u22 22),Z5583,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2249,Z6828,Z2249,Z2249⟩,Z3572,(R (R Z4775 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4982 u38 38) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R Z5964 u82 82),Z1343,Z1343⟩,⟨(R u49 Z2706 49),(R (R Z7186 u82 82) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R Z3982 u84 84)⟩,⟨⟨(R u65 Z449 65),Z5130,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6278,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 (R u116 Z3114 116) 124),Z7388,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,(R Z4208 u84 84)⟩,⟨⟨(R u70 Z715 70),(R Z5309 u84 84),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z2121,Z6672,Z2121,Z2121⟩,⟨Z3324,Z7770,Z3324,Z3324⟩,(R Z4590 u38 38)⟩,⟨⟨Z978,Z5649,Z978,Z978⟩,⟨Z2344,Z6873,Z2344,Z2344⟩,Z3635,Z4825⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5011 u76 76),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1396,Z6106,Z1396,Z1396⟩,⟨(R (R Z2855 u115 115) u120 120),(R (R Z7250 u82 82) u104 104),(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,Z4046⟩,⟨⟨(R Z510 u106 106),Z5168,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u100 Z1800 100),Z6476,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z3166 127),Z7596,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4322⟩,⟨⟨(R u79 Z751 79),Z5515,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u42 Z2144 42),Z6743,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3439,Z7833,Z3439,Z3439⟩,(R Z4700 u120 120)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5721 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2382,(R Z7066 u118 118),Z2382,Z2382⟩,Z3688,(R (R Z4873 u38 38) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4891 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1241,Z5728,Z1241,Z1241⟩,⟨Z2390,Z7095,Z2390,Z2390⟩,Z3719⟩,⟨⟨(R u86 (R u70 Z276 70) 86),(R (R (R Z5026 u38 38) u76 76) u120 120),(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨Z1405,Z6124,Z1405,Z1405⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z7272 u82 82) u104 104),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u15 Z524 15),Z5183,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6536,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u30 Z3195 30),(R Z7617 u104 104),(R u30 Z3195 30),(R u30 Z3195 30)⟩,Z4366⟩,⟨⟨(R u79 Z757 79),Z5521,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2149 42),(R Z6752 u82 82),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3462,(R Z7848 u118 118),Z3462,Z3462⟩,(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4923 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1289 30),(R (R Z5793 u38 38) u120 120),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2476,Z7129,Z2476,Z2476⟩,Z3765⟩,⟨⟨(R u15 Z320 15),(R Z5062 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1497 u85 85) u94 94),Z6166,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2961,(R Z7303 u85 85),Z2961,Z2961⟩,(R Z4124 u84 84)⟩,⟨⟨Z587,(R Z5236 u84 84),Z587,Z587⟩,⟨Z1919,Z6579,Z1919,Z1919⟩,⟨(R u127 Z3249 127),(R Z7669 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4448⟩,⟨⟨(R u79 Z793 79),(R Z5558 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2217,Z6808,Z2217,Z2217⟩,Z3521,Z4755⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4962 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1307 30),(R Z5836 u120 120),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u113 Z2537 113),(R Z7165 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3868⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z5110,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6242,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z3057 127),Z7357,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4176⟩,⟨⟨(R u79 Z658 79),(R (R Z5281 u38 38) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2027 u104 104),(R Z6636 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3273 63),(R Z7750 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4524⟩,⟨⟨Z917,(R Z5599 u38 38),Z917,Z917⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6847,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3602,Z4799⟩⟩,⟨⟨⟨Z158,(R (R Z4993 u38 38) u76 76),Z158,Z158⟩,⟨Z1366,Z5992,Z1366,Z1366⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7215 u82 82),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3998⟩,⟨⟨Z471,Z5140,Z471,Z471⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6292,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z3125 63),(R (R Z7427 u85 85) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4234 u84 84)⟩,⟨⟨(R u15 Z735 15),Z5430,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2131 u106 106),(R Z6696 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3357,Z7787,Z3357,Z3357⟩,(R Z4618 u38 38)⟩,⟨⟨(R Z1045 u22 22),(R Z5660 u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2351,(R Z7043 u82 82),Z2351,Z2351⟩,Z3645,Z4845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4904 u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1260,Z5739,Z1260,Z1260⟩,⟨(R Z2400 u106 106),Z7102,(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3737⟩,⟨⟨(R u70 Z284 70),(R (R Z5033 u76 76) u120 120),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R Z1418 u60 60),Z6136,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u49 Z2930 49),(R (R Z7277 u82 82) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4074 u76 76)⟩,⟨⟨(R u79 Z551 79),(R Z5191 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z6543 u104 104),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z3224 u118 118),Z7629,(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4400⟩,⟨⟨(R u15 Z761 15),Z5531,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2153 42),(R Z6763 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3467,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1295 30),(R Z5806 u38 38),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R Z2501 u104 104),Z7133,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3817⟩,⟨⟨(R u79 Z340 79),(R (R Z5070 u84 84) u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u30 Z1506 30),(R Z6172 u82 82),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2987 u60 60),(R Z7325 u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩,Z4136⟩,⟨⟨Z591,(R Z5246 u84 84),Z591,Z591⟩,⟨(R u70 Z1957 70),Z6588,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u127 Z3253 127),Z7677,(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4466⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5573,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2237,Z6819,Z2237,Z2237⟩,Z3539,Z4760⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4970 u38 38) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,Z5859,Z1330,Z1330⟩,⟨(R u49 Z2547 49),(R (R Z7173 u82 82) u85 85),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3882⟩,⟨⟨(R u1 Z415 1),Z5116,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6255,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z7375 u118 118),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,Z4188⟩,⟨⟨Z671,(R (R Z5289 u84 84) u120 120),Z671,Z671⟩,⟨Z2039,(R Z6651 u104 104),Z2039,Z2039⟩,⟨(R u127 Z3294 127),Z7755,(R u127 Z3294 127),(R u127 Z3294 127)⟩,Z4536⟩,⟨⟨Z960,(R Z5619 u38 38),Z960,Z960⟩,⟨Z2319,(R Z6863 u104 104),Z2319,Z2319⟩,Z3616,Z4815⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5001 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1388,Z6011,Z1388,Z1388⟩,⟨Z2806,(R Z7226 u82 82),Z2806,Z2806⟩,Z4008⟩,⟨⟨Z480,Z5147,Z480,Z480⟩,⟨(R (R Z1763 u106 106) u114 114),Z6446,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u127 Z3152 127),(R (R Z7473 u85 85) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨(R u79 Z744 79),(R (R Z5478 u38 38) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u42 Z2137 42),(R Z6712 u118 118),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3395,(R Z7822 u104 104),Z3395,Z3395⟩,Z4678⟩,⟨⟨(R Z1153 u24 24),Z5683,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2358,(R Z7052 u82 82),Z2358,Z2358⟩,Z3661,Z4853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4909 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1267,(R Z5744 u120 120),Z1267,Z1267⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7110,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3756⟩,⟨⟨(R u86 (R u70 Z289 70) 86),(R Z5047 u76 76),(R u86 (R u70 Z289 70) 86),(R u86 (R u70 Z289 70) 86)⟩,⟨(R u124 Z1433 124),(R Z6144 u104 104),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2943 113),(R Z7286 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4092 u76 76)⟩,⟨⟨(R Z562 u76 76),(R Z5222 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1893 u38 38),Z6552,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7647,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩,(R Z4410 u120 120)⟩,⟨⟨(R u15 Z765 15),Z5537,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2189,Z6774,Z2189,Z2189⟩,Z3493,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4936 u76 76) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1299 30),(R Z5813 u38 38),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2505 u104 104),Z7151,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3830⟩,⟨⟨(R u79 Z346 79),Z5091,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u30 Z1513 30),(R Z6200 u82 82),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z3016 u106 106) u114 114),Z7333,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,Z4146⟩,⟨⟨(R u15 Z630 15),(R Z5257 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1977,Z6611,Z1977,Z1977⟩,⟨(R u127 Z3257 127),(R Z7683 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4478 u38 38)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5578 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2242,Z6824,Z2242,Z2242⟩,Z3553,(R Z4770 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4978 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5938,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2551 49),(R (R Z7181 u82 82) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z440 65),Z5126,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1655 u94 94),Z6270,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u124 (R u116 Z3111 116) 124),(R (R Z7381 u104 104) u118 118),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,(R Z4200 u84 84)⟩,⟨⟨(R u70 Z706 70),(R Z5303 u84 84),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z2083,Z6659,Z2083,Z2083⟩,⟨Z3317,Z7762,Z3317,Z3317⟩,(R Z4544 u120 120)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z5631,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2339,(R Z6868 u104 104),Z2339,Z2339⟩,Z3620,Z4821⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5007 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1393,Z6027,Z1393,Z1393⟩,⟨(R u127 Z2846 127),(R Z7234 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4036⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5162 u38 38) u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1789 u36 36),Z6472,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z3163 127),Z7577,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4314⟩,⟨⟨(R u79 Z748 79),Z5509,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u42 Z2141 42),Z6738,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3432,(R (R Z7828 u104 104) u118 118),Z3432,Z3432⟩,Z4694⟩,⟨⟨(R u88 Z1165 88),(R Z5706 u120 120),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u42 Z2367 42),Z7062,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3670,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4917 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1285,(R Z5751 u120 120),Z1285,Z1285⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7114,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3761⟩,⟨⟨(R u70 Z295 70),(R (R Z5055 u76 76) u120 120),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u30 Z1455 30),Z6151,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 Z2953 113),(R Z7297 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨Z580,(R Z5229 u84 84),Z580,Z580⟩,⟨Z1901,Z6567,Z1901,Z1901⟩,⟨(R u63 Z3237 63),(R Z7660 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4424⟩,⟨⟨(R u79 Z786 79),(R Z5551 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2209,(R Z6783 u85 85),Z2209,Z2209⟩,Z3505,(R (R Z4748 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4955 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1303,Z5828,Z1303,Z1303⟩,⟨(R u49 Z2524 49),Z7158,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3847⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z5104,(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R Z6220 u82 82),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7341 u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4168⟩,⟨⟨(R u79 Z647 79),(R Z5264 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2015,Z6628,Z2015,Z2015⟩,⟨(R u63 Z3266 63),Z7740,(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4510⟩,⟨⟨(R Z886 u22 22),(R Z5585 u120 120),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u42 Z2255 42),(R Z6841 u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3575,(R Z4776 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4987 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,Z5966,Z1345,Z1345⟩,⟨(R u49 Z2707 49),(R Z7187 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z3984 u84 84)⟩,⟨⟨(R u65 Z450 65),Z5134,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 (R u116 Z3115 116) 124),Z7391,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,(R Z4210 u84 84)⟩,⟨⟨(R Z720 u94 94),(R (R Z5311 u84 84) u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2122,Z6675,Z2122,Z2122⟩,⟨Z3325,(R Z7776 u104 104),Z3325,Z3325⟩,(R Z4592 u38 38)⟩,⟨⟨Z984,(R Z5651 u120 120),Z984,Z984⟩,⟨Z2345,Z6874,Z2345,Z2345⟩,Z3639,Z4826⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5021 u38 38) u76 76),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1397,Z6108,Z1397,Z1397⟩,⟨Z2862,(R Z7251 u82 82),Z2862,Z2862⟩,(R Z4050 u76 76)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5169 u120 120),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1817 u115 115),Z6480,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z3177,Z7604,Z3177,Z3177⟩,Z4324⟩,⟨⟨(R u79 Z752 79),Z5516,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u42 Z2145 42),Z6744,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3452,Z7836,Z3452,Z3452⟩,Z4706⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5722 u38 38) u120 120),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2383,Z7067,Z2383,Z2383⟩,Z3690,Z4877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4894,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1256,(R Z5729 u120 120),Z1256,Z1256⟩,⟨(R Z2396 u106 106),Z7097,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3729⟩,⟨⟨(R u86 (R u70 Z281 70) 86),(R (R Z5028 u38 38) u76 76),(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1406,Z6131,Z1406,Z1406⟩,⟨Z2912,(R (R Z7273 u82 82) u104 104),Z2912,Z2912⟩,(R Z4064 u76 76)⟩,⟨⟨(R u15 Z529 15),Z5186,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6539,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u30 Z3196 30),Z7622,(R u30 Z3196 30),(R u30 Z3196 30)⟩,Z4370⟩,⟨⟨Z758,(R Z5523 u38 38),Z758,Z758⟩,⟨(R u42 Z2150 42),(R (R Z6757 u82 82) u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3463,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4924 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1290,(R Z5795 u38 38),Z1290,Z1290⟩,⟨Z2477,(R Z7130 u104 104),Z2477,Z2477⟩,Z3773⟩,⟨⟨(R u79 Z328 79),(R (R Z5064 u38 38) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u30 Z1501 30),Z6167,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2965,(R (R Z7305 u85 85) u118 118),Z2965,Z2965⟩,Z4130⟩,⟨⟨Z588,(R (R Z5238 u38 38) u84 84),Z588,Z588⟩,⟨Z1922,Z6583,Z1922,Z1922⟩,⟨(R u127 Z3250 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4456⟩,⟨⟨(R u79 Z794 79),Z5562,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2229,(R Z6811 u104 104),Z2229,Z2229⟩,Z3522,Z4756⟩⟩,⟨⟨⟨Z88,(R Z4966 u76 76),Z88,Z88⟩,⟨Z1308,Z5853,Z1308,Z1308⟩,⟨(R u113 Z2538 113),Z7166,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3874⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z5111,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6243,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z3063 127),(R Z7360 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4178 u120 120)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5282 u38 38) u84 84) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2028 u104 104),(R Z6639 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3274 63),(R (R Z7752 u104 104) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4530⟩,⟨⟨Z922,Z5604,Z922,Z922⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z6849 u104 104),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3613,(R Z4804 u38 38)⟩⟩,⟨⟨⟨Z162,(R Z4996 u76 76),Z162,Z162⟩,⟨Z1369,(R Z6003 u104 104),Z1369,Z1369⟩,⟨(R Z2775 u22 22),(R Z7217 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z4000⟩,⟨⟨(R u42 Z472 42),Z5143,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1712,(R Z6336 u85 85),Z1712,Z1712⟩,⟨(R u63 Z3127 63),(R Z7429 u85 85),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4236 u84 84)⟩,⟨⟨(R u15 Z741 15),Z5460,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2133 u106 106),Z6699,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3359,Z7808,Z3359,Z3359⟩,Z4634⟩,⟨⟨(R Z1046 u22 22),Z5662,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2352,(R (R Z7046 u82 82) u104 104),Z2352,Z2352⟩,Z3647,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4906 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1262,(R Z5740 u120 120),Z1262,Z1262⟩,⟨Z2401,Z7106,Z2401,Z2401⟩,Z3738⟩,⟨⟨(R u86 (R u70 Z285 70) 86),(R Z5043 u76 76),(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨Z1421,Z6139,Z1421,Z1421⟩,⟨(R u49 Z2932 49),(R Z7278 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4078 u76 76)⟩,⟨⟨(R u79 Z555 79),(R Z5208 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6547,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7632 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,Z4404⟩,⟨⟨(R u15 Z762 15),(R Z5533 u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2154 42),(R Z6764 u85 85),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3488,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4931 u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1296,(R Z5807 u38 38),Z1296,Z1296⟩,⟨(R Z2502 u104 104),(R Z7135 u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3823⟩,⟨⟨(R u79 Z341 79),(R Z5072 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u30 Z1507 30),(R Z6184 u82 82),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u124 Z2992 124),Z7328,(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z4138⟩,⟨⟨Z618,(R Z5247 u84 84),Z618,Z618⟩,⟨(R u70 Z1959 70),Z6599,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u127 Z3254 127),Z7678,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4468⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5574 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2238,Z6821,Z2238,Z2238⟩,Z3540,Z4764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4973 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5865,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2548 49),(R Z7175 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3883⟩,⟨⟨(R u1 Z426 1),(R Z5118 u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1606,Z6258,Z1606,Z1606⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7377 u104 104),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R Z4194 u84 84)⟩,⟨⟨(R u30 Z683 30),(R Z5291 u84 84),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z2040,(R Z6652 u104 104),Z2040,Z2040⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7758,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩,Z4538⟩,⟨⟨(R Z964 u84 84),(R Z5621 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2326,(R Z6864 u104 104),Z2326,Z2326⟩,Z3617,(R Z4817 u38 38)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5003 u38 38) u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1389,Z6012,Z1389,Z1389⟩,⟨(R u63 Z2814 63),(R Z7228 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4014 u38 38)⟩,⟨⟨Z491,(R Z5157 u38 38),Z491,Z491⟩,⟨Z1765,Z6448,Z1765,Z1765⟩,⟨(R u127 Z3153 127),(R Z7479 u85 85),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4244 u84 84) u120 120)⟩,⟨⟨(R u79 Z745 79),Z5484,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u42 Z2138 42),(R Z6731 u82 82),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3397,(R Z7823 u104 104),Z3397,Z3397⟩,Z4680⟩,⟨⟨(R Z1154 u24 24),Z5686,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2360 42),Z7056,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3663,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4910 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1268,Z5746,Z1268,Z1268⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7111 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3758⟩,⟨⟨(R u86 (R u70 Z290 70) 86),(R Z5050 u76 76),(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6147,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2946 113),(R (R Z7292 u82 82) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4098 u76 76)⟩,⟨⟨Z567,(R Z5223 u84 84),Z567,Z567⟩,⟨(R Z1894 u38 38),Z6555,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3229 u94 94) u118 118),Z7648,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩,(R Z4412 u120 120)⟩,⟨⟨(R u15 Z766 15),Z5538,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2191,(R Z6777 u118 118),Z2191,Z2191⟩,Z3495,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4952 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1300 30),(R (R Z5815 u38 38) u120 120),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u49 Z2511 49),(R Z7153 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3831⟩,⟨⟨Z353,(R Z5093 u38 38),Z353,Z353⟩,⟨(R u30 Z1516 30),(R (R Z6208 u82 82) u104 104),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u63 Z3031 63),(R Z7336 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4148⟩,⟨⟨(R u15 Z634 15),(R (R Z5259 u38 38) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1978,Z6615,Z1978,Z1978⟩,⟨(R u127 Z3258 127),Z7684,(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4482⟩,⟨⟨Z878,Z5580,Z878,Z878⟩,⟨(R u42 Z2243 42),Z6825,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3557,(R Z4772 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4979 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5959,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2610 49),(R Z7183 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3978⟩,⟨⟨(R u65 Z441 65),Z5127,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6274,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z7382 u104 104),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩,(R Z4204 u84 84)⟩,⟨⟨(R u70 Z708 70),(R (R Z5304 u84 84) u120 120),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u42 Z2084 42),(R Z6668 u118 118),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3318,Z7765,Z3318,Z3318⟩,Z4550⟩,⟨⟨Z972,Z5639,Z972,Z972⟩,⟨Z2342,Z6869,Z2342,Z2342⟩,Z3632,Z4822⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5008 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1394,Z6028,Z1394,Z1394⟩,⟨(R u127 Z2847 127),(R (R Z7236 u82 82) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4038 u120 120)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5164 u38 38),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u100 Z1796 100),Z6474,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z3164 127),(R Z7590 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4318⟩,⟨⟨(R u79 Z749 79),Z5510,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u42 Z2142 42),(R Z6741 u104 104),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3434,(R Z7829 u104 104),Z3434,Z3434⟩,Z4696⟩,⟨⟨(R Z1181 u85 85),(R Z5717 u38 38),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2376,Z7063,Z2376,Z2376⟩,Z3680,(R Z4868 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4918 u76 76) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1286,(R Z5790 u38 38),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7116 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3762⟩,⟨⟨(R u15 Z308 15),(R Z5059 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6152,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2955 113),(R Z7299 u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4112 u76 76) u120 120)⟩,⟨⟨Z581,(R Z5231 u84 84),Z581,Z581⟩,⟨Z1905,Z6568,Z1905,Z1905⟩,⟨(R u63 Z3241 63),Z7662,(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4426⟩,⟨⟨(R u79 Z787 79),(R Z5554 u38 38),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2211,(R (R Z6786 u85 85) u104 104),Z2211,Z2211⟩,Z3508,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4957 u38 38) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,Z5831,Z1304,Z1304⟩,⟨(R u113 Z2534 113),Z7159,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3854⟩,⟨⟨(R Z378 u24 24),(R Z5106 u38 38),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7342,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4170⟩,⟨⟨(R u79 Z648 79),(R (R Z5265 u84 84) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2022,(R Z6631 u104 104),Z2022,Z2022⟩,⟨(R u63 Z3267 63),Z7747,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4518 u38 38)⟩,⟨⟨(R Z887 u22 22),Z5590,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z2267 u36 36) u60 60),Z6842,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3577,(R Z4780 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4988 u76 76) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,Z5967,Z1349,Z1349⟩,⟨(R u49 Z2719 49),(R (R Z7190 u82 82) u85 85),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3990⟩,⟨⟨(R u65 Z452 65),(R Z5135 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6286 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z7393 u118 118),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,(R Z4212 u84 84)⟩,⟨⟨(R u15 Z727 15),(R Z5422 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2125,Z6676,Z2125,Z2125⟩,⟨Z3326,(R Z7777 u104 104),Z3326,Z3326⟩,(R Z4606 u38 38)⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R Z5654 u38 38),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2347,Z6877,Z2347,Z2347⟩,Z3641,Z4827⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5023 u38 38) u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1399,(R Z6112 u85 85),Z1399,Z1399⟩,⟨Z2873,(R Z7252 u82 82),Z2873,Z2873⟩,(R Z4052 u76 76)⟩,⟨⟨Z512,Z5171,Z512,Z512⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6491,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z3182,Z7611,Z3182,Z3182⟩,Z4328⟩,⟨⟨(R u79 Z753 79),Z5517,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u42 Z2146 42),Z6747,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3456,Z7839,Z3456,Z3456⟩,(R Z4710 u120 120)⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5724 u38 38),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2384,(R Z7070 u85 85),Z2384,Z2384⟩,Z3703,Z4879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20442 ok20442)
