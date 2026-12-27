import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s21411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1062947375842844722) (lf 57349) (lf 57349)) (node (lf 9076653868811560468630) (lf 909808494495481876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8255266859) (lf 3260771)) (node (node (lf 85771370446980) (lf 129755190755416) (lf 85771370446980) (lf 85771370446980)) (node (lf 1035945575865442438) (lf 7231970454783723536440) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16577880247) (lf 7379517370382741323804)) (node (node (lf 10330573028832560988168) (lf 1098981670956531720) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 133055269986450) (lf 909835982286176326) (lf 133055269986450) (lf 133055269986450)) (lf 9335178535360133824700) (lf 136354475212896)) (node (node (lf 19596607492) (lf 7453367388276404027404) (lf 19596607492) (lf 19596607492)) (lf 17248821469) (lf 3326251) (lf 1044940126306500620))) (node (node (node (lf 73733) (lf 103360469073980) (lf 73733) (lf 73733)) (node (lf 103916399648923) (lf 8707691956389057855526) (lf 103916399648923) (lf 103916399648923)) (lf 16980484331) (lf 3277173)) (node (node (lf 5570453523) (lf 882782497342062600) (lf 5570453523) (lf 5570453523)) (node (lf 1663051) (lf 8560181064089500958776) (lf 1663051) (lf 1663051)) (lf 141303956283625) (lf 102266795671606)) (node (node (lf 12550643867) (lf 1062960569982205960) (lf 12550643867) (lf 12550643867)) (node (lf 66526426882073) (lf 1062960569982320714) (lf 66526426882073) (lf 66526426882073)) (lf 17249050849) (lf 105014769303560)) (node (node (lf 1342130966965346314) (lf 8560235083095773691916) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 133056612319460) (lf 3522881) (lf 909832138022010900))) (node (node (node (lf 11208351879) (lf 1098986069003329604) (lf 11208351879) (lf 11208351879)) (node (lf 138551150198940) (lf 8560172049193664806954) (lf 138551150198940) (lf 138551150198940)) (lf 16577896691) (lf 85772107743256)) (node (node (lf 1243008891726479364) (lf 1062930883167813640) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7315628107) (lf 882808886963765308) (lf 7315628107) (lf 7315628107)) (lf 16980599003) (lf 123159127523406)) (node (node (lf 103914654638229) (lf 6567707499954620760076) (lf 103914654638229) (lf 103914654638229)) (lf 120410684874907) (lf 3375377) (lf 12818513928)) (node (node (lf 2474022) (lf 7231925398996240449556) (lf 2474022) (lf 2474022)) (lf 15906676933) (lf 3260747) (lf 882796792805621798))) (node (node (node (lf 10403029131) (lf 990902975072010314) (lf 10403029131) (lf 10403029131)) (node (lf 56630687883271) (lf 8560181060790966075442) (lf 56630687883271) (lf 56630687883271)) (lf 139104933028083) (lf 7896107267041817853976)) (node (node (lf 10268893319) (lf 891813885987192840) (lf 10268893319) (lf 10268893319)) (node (lf 15101190345) (lf 8560181070686570725444) (lf 15101190345) (lf 15101190345)) (lf 139105067180253) (lf 136352864600136)) (node (node (lf 1319055) (lf 8560090967907697573900) (lf 1319055) (lf 1319055)) (lf 139103322218653) (lf 3473695) (lf 801717705861644300)) (node (node (lf 1089973376620322962) (lf 7453331363877431509012) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 9076870068535266164902) (lf 3342681) (lf 93464864423978)))) (node (node (node (node (lf 155659) (lf 909828286174543928) (lf 155659) (lf 155659)) (node (lf 66524279136281) (lf 945837291514511380) (lf 66524279136281) (lf 66524279136281)) (lf 15906726091) (lf 3211625)) (node (node (lf 18253709320) (lf 1044956066809110620) (lf 18253709320) (lf 18253709320)) (node (lf 40136939708425) (lf 8560136028093227171896) (lf 40136939708425) (lf 40136939708425)) (lf 9150697582724241866934) (lf 109961632350236)) (node (node (lf 87971199107220) (lf 990899676335603720) (lf 87971199107220) (lf 87971199107220)) (node (lf 103367511432038939215151126) (lf 8560235114981610897478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105595) (lf 9298167937122211463254)) (node (node (lf 1324114369164140550) (lf 8707745985290935238668) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 876645) (lf 3522863) (lf 1098983321835044876))) (node (node (node (lf 4630618117) (lf 891820484734795844) (lf 4630618117) (lf 4630618117)) (node (lf 9224227824150620029082) (lf 891803991590617126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040911055) (lf 3449251)) (node (node (lf 12013707411) (lf 76971719622664) (lf 12013707411) (lf 12013707411)) (node (lf 12175328519692063694858) (lf 8560199078488010473528) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1153058410315284712) (lf 123157516910646)) (node (node (lf 14698373275) (lf 1098993765584617480) (lf 14698373275) (lf 14698373275)) (node (lf 66526426767385) (lf 9003056054142271029322) (lf 66526426767385) (lf 66526426767385)) (lf 3187075) (lf 105015708942344)) (node (node (lf 128655344099466) (lf 1098955282677694476) (lf 128655344099466) (lf 128655344099466)) (lf 7047258181) (lf 3260741) (lf 105013293285396))) (node (node (node (lf 13356032135) (lf 945864779774967878) (lf 13356032135) (lf 13356032135)) (node (lf 21475328056) (lf 9002839868166017318962) (lf 21475328056) (lf 21475328056)) (lf 16577880275) (lf 100065759117336)) (node (node (lf 702645114753925252) (lf 1098969576328445960) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 6241689613) (lf 8560181066288524214332) (lf 6241689613) (lf 6241689613)) (lf 16846250171) (lf 2031736)) (node (node (lf 121506572181645) (lf 7305577262904345001996) (lf 121506572181645) (lf 121506572181645)) (lf 1810525) (lf 3391763) (lf 127556167467016)) (node (node (lf 63225878437907) (lf 801722103438393364) (lf 63225878437907) (lf 63225878437907)) (lf 7047274567) (lf 3539279) (lf 990896932522786854))) (node (node (node (lf 13624270987) (lf 1098989372571549770) (lf 13624270987) (lf 13624270987)) (node (lf 12027736550504451858438) (lf 9002920932959310135346) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 138555110105330) (lf 113259898847256)) (node (node (lf 14429642899) (lf 990893079265738760) (lf 14429642899) (lf 14429642899)) (node (lf 1835214) (lf 8560199085085080240196) (lf 1835214) (lf 1835214)) (lf 141304224719069) (lf 8265123239698251857992)) (node (node (lf 1564827) (lf 7305739392490930634764) (lf 1564827) (lf 1564827)) (lf 138553499295900) (lf 3195173) (lf 882810539720867852)) (node (node (lf 65424633258023) (lf 8560136008302017871892) (lf 65424633258023) (lf 65424633258023)) (lf 136904835915977) (lf 3178845) (lf 1098983323848310826)))) (node (node (node (node (lf 1204357) (lf 1044940129259290680) (lf 1204357) (lf 1204357)) (node (lf 16711622809) (lf 8560280123490093989908) (lf 16711622809) (lf 16711622809)) (lf 16846250187) (lf 3285391)) (node (node (lf 1204243) (lf 1062977062656868447) (lf 1204243) (lf 1204243)) (node (lf 57730333745221) (lf 7453367412465659838520) (lf 57730333745221) (lf 57730333745221)) (lf 66528306077753) (lf 8265069172313467502620)) (node (node (lf 101165808427156) (lf 945864778902454280) (lf 101165808427156) (lf 101165808427156)) (node (lf 999917328870719638) (lf 8560280150977884684358) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056439) (lf 12818571352)) (node (node (lf 1515687) (lf 8707754992490189996044) (lf 1515687) (lf 1515687)) (lf 942187) (lf 3424567) (lf 860280997248581652))) (node (node (node (lf 10000375941) (lf 945863680263340100) (lf 10000375941) (lf 10000375941)) (node (lf 4094124061) (lf 1044926379995103270) (lf 4094124061) (lf 4094124061)) (lf 3014760) (lf 3391869)) (node (node (lf 12013756563) (lf 1098955282677071880) (lf 12013756563) (lf 12013756563)) (node (lf 128657491869899) (lf 1044936275599753272) (lf 128657491869899) (lf 128657491869899)) (lf 1153058410315186360) (lf 1523770)) (node (node (lf 51131384569869) (lf 134148203937800) (lf 51131384569869) (lf 51131384569869)) (node (lf 1794139) (lf 8707908153360427843666) (lf 1794139) (lf 1794139)) (lf 3285391) (lf 107764957872136)) (node (node (lf 12684976269) (lf 9003056020057410568204) (lf 12684976269) (lf 12684976269)) (lf 893029) (lf 3211591) (lf 1044916484390510612))) (node (node (node (lf 9740205143286557491204) (lf 1044943978019749958) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1459221259681832964) (lf 7748515314347014651954) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 16309182643) (lf 117657945423896)) (node (node (lf 85771907383428) (lf 909824986230177800) (lf 85771907383428) (lf 85771907383428)) (node (lf 183624750719050) (lf 1044938474623008828) (lf 183624750719050) (lf 183624750719050)) (lf 68727329366109) (lf 136351925076026)) (node (node (lf 8117288054694580748428) (lf 8707529812508821061644) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68725718605853) (lf 3326229) (lf 134153237331976)) (node (node (lf 1378164162030886930) (lf 6936804515414115024916) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 16040927463) (lf 3277139) (lf 860290894329774122))) (node (node (node (lf 7453250302387237781643) (lf 1044950575089516626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 113812943986823) (lf 9002956961756329164850) (lf 113812943986823) (lf 113812943986823)) (lf 8121147479) (lf 138548666662936)) (node (node (lf 1253401) (lf 882808885621522440) (lf 1253401) (lf 1253401)) (node (lf 1522279352254513235) (lf 990899676335767620) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 139104664527069) (lf 136353267253326)) (node (node (lf 8191210140627507527822) (lf 8560117989505461846028) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 778319) (lf 3162407) (lf 909832137485139980)) (node (node (lf 135802102669479) (lf 8560172037099036901396) (lf 135802102669479) (lf 135802102669479)) (lf 16712016101) (lf 3318163) (lf 1004410480989077554)))) (node (node (node (node (lf 80273610948740) (lf 882808887433527356) (lf 80273610948740) (lf 80273610948740)) (node (lf 67624059232307) (lf 7231925408891845099558) (lf 67624059232307) (lf 67624059232307)) (lf 1941613) (lf 3482023)) (node (node (lf 5570207763) (lf 1099008059235991647) (lf 5570207763) (lf 5570207763)) (node (lf 13490512069) (lf 8707746009480191049784) (lf 13490512069) (lf 13490512069)) (lf 13872496543862660726840) (lf 136349911810076)) (node (node (lf 3959644179) (lf 1098987168514752520) (lf 3959644179) (lf 3959644179)) (node (lf 66526963769431) (lf 9003074066341757288518) (lf 66526963769431) (lf 66526963769431)) (lf 2023615) (lf 105013292728328)) (node (node (lf 15570763942) (lf 8560199054298754662412) (lf 15570763942) (lf 15570763942)) (lf 1990885) (lf 3375425) (lf 882810540257738772))) (node (node (node (lf 2617319431) (lf 1044942872669577284) (lf 2617319431) (lf 2617319431)) (node (lf 12685107357) (lf 9002812842170206535722) (lf 12685107357) (lf 12685107357)) (lf 7852679251) (lf 3441023)) (node (node (lf 10182728842672787832836) (lf 846758097832804360) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1053962173398212746) (lf 8707854095871248138296) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 8255332411) (lf 123158724870216)) (node (node (lf 103914386186389) (lf 1062977062656868360) (lf 103914386186389) (lf 103914386186389)) (node (lf 138003542139091) (lf 1099005860212703320) (lf 138003542139091) (lf 138003542139091)) (lf 3350935) (lf 111063492804616)) (node (node (lf 1941693) (lf 9002758786880050085908) (lf 1941693) (lf 1941693)) (lf 15906709733) (lf 3342663) (lf 1098959680724262932))) (node (node (node (lf 5033271307) (lf 1098987168514957382) (lf 5033271307) (lf 5033271307)) (node (lf 125357748953220) (lf 9002893911361545863218) (lf 125357748953220) (lf 125357748953220)) (lf 1675407239156768882) (lf 138548666662936)) (node (node (lf 5838675991) (lf 1044932977064558600) (lf 5838675991) (lf 5838675991)) (node (lf 16040714439) (lf 9003056046445689634876) (lf 16040714439) (lf 16040714439)) (lf 14020088513050138345532) (lf 8265069196502723313736)) (node (node (lf 8117414157133615890572) (lf 747674509863337996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12839492374438441861148) (lf 3490077) (lf 860278797688422412)) (node (node (lf 102266796662930) (lf 8560117993903508357140) (lf 102266796662930) (lf 102266796662930)) (lf 16040911015) (lf 3178841) (lf 909832139498405930))) (node (node (node (lf 1946263563) (lf 120959097602136) (lf 1946263563) (lf 1946263563)) (node (lf 1035945575865450695) (lf 8560280139982768406578) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16712130791) (lf 113260167282716)) (node (node (lf 48929945329673) (lf 103359999082504) (lf 48929945329673) (lf 48929945329673)) (node (lf 12470512453668972421138) (lf 8707854102468317904964) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 9445872513900345131228) (lf 119861129461846)) (node (node (lf 2392068) (lf 7453331359479384997900) (lf 2392068) (lf 2392068)) (lf 1827023) (lf 3162411) (lf 105012756414476)) (node (node (lf 7010591510958326464662) (lf 891794095985967124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1925227) (lf 3514795) (lf 945860937054306354))))) (node (node (node (node (node (lf 90117) (lf 1098983324385181746) (lf 90117) (lf 90117)) (node (lf 1515577) (lf 8560199058696801173524) (lf 1515577) (lf 1515577)) (lf 7181262891) (lf 3309923)) (node (node (lf 13892706443) (lf 129749620613208) (lf 13892706443) (lf 13892706443)) (node (lf 1646665) (lf 7453331383668640809016) (lf 1646665) (lf 1646665)) (lf 16577781975) (lf 9150404801462079504412)) (node (node (lf 101715094462613) (lf 891820483057057800) (lf 101715094462613) (lf 101715094462613)) (node (lf 133055538421906) (lf 8560199086184591867974) (lf 133055538421906) (lf 133055538421906)) (lf 9445872510601273245884) (lf 138553498501216)) (node (node (lf 1368103) (lf 882782498684698636) (lf 1368103) (lf 1368103)) (lf 15101304993) (lf 3359023) (lf 1044912086343999500))) (node (node (node (lf 4630585349) (lf 1044940129527726140) (lf 4630585349) (lf 4630585349)) (node (lf 138001394393267) (lf 7453367402570055188518) (lf 138001394393267) (lf 138001394393267)) (lf 16980484325) (lf 3309941)) (node (node (lf 82814444134824463330082835) (lf 891789696731021320) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 6107553867) (lf 8707755016679445807160) (lf 6107553867) (lf 6107553867)) (lf 141303956283577) (lf 109963377180726)) (node (node (lf 14698127515) (lf 1098989367538040840) (lf 14698127515) (lf 14698127515)) (node (lf 66526963769417) (lf 8560280153176907939914) (lf 66526963769417) (lf 66526963769417)) (lf 17249018081) (lf 93464864047112)) (node (node (lf 12550758539) (lf 990868890010189836) (lf 12550758539) (lf 12550758539)) (lf 1876069) (lf 3547567) (lf 909808494965243924))) (node (node (node (lf 13355835527) (lf 909835989198389318) (lf 13355835527) (lf 13355835527)) (node (lf 1564859) (lf 1044928579018358826) (lf 1564859) (lf 1564859)) (lf 16846332147) (lf 6715317487938654404632)) (node (node (lf 1243008891927830532) (lf 1098959680723648520) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 6241738765) (lf 8560172059089269456956) (lf 6241738765) (lf 6241738765)) (lf 16980598971) (lf 1753174)) (node (node (lf 121506840682645) (lf 6789068428839538032652) (lf 121506840682645) (lf 121506840682645)) (lf 9224371956933029675162) (lf 3457297) (lf 6376062984)) (node (node (lf 1466419) (lf 7305712375291212873748) (lf 1466419) (lf 1466419)) (lf 16443547845) (lf 3342667) (lf 891817740720455718))) (node (node (node (lf 11476770955) (lf 1044946171204460618) (lf 11476770955) (lf 11476770955)) (node (lf 12027736550504854519879) (lf 9002902918560800620594) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 139104933028069) (lf 8043681219631762702360)) (node (node (lf 12282175639) (lf 909828284765110280) (lf 12282175639) (lf 12282175639)) (node (lf 15034073288) (lf 8707755023276515573828) (lf 15034073288) (lf 15034073288)) (lf 139105067180221) (lf 138551887888456)) (node (node (lf 1564833) (lf 9002812825677532119052) (lf 1564833) (lf 1564833)) (lf 138553499295962) (lf 3490079) (lf 860288693293219852)) (node (node (lf 1499191) (lf 7748479269057321205780) (lf 1499191) (lf 1499191)) (lf 1908841) (lf 3359067) (lf 1044940128319766570)))) (node (node (node (node (lf 1161938600137375748) (lf 945860937456959544) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8120639513) (lf 1044916484390453268) (lf 8120639513) (lf 8120639513)) (lf 15906726059) (lf 3260777)) (node (node (lf 2228236) (lf 1062970471157170268) (lf 2228236) (lf 2228236)) (node (lf 57730333745223) (lf 8707709980683172020280) (lf 57730333745223) (lf 57730333745223)) (lf 2039929) (lf 7896107269240841109532)) (node (node (lf 828750302635278484) (lf 1044942872669356040) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 118211661586583) (lf 1044943972181147718) (lf 118211661586583) (lf 118211661586583)) (lf 2105591) (lf 9298167939321234718810)) (node (node (lf 12282290311) (lf 9002893890470824935436) (lf 12282290311) (lf 12282290311)) (lf 942181) (lf 3162419) (lf 1098955282677751820))) (node (node (node (lf 172037) (lf 909834889686761540) (lf 172037) (lf 172037)) (node (lf 9224227824150619963546) (lf 8560199068592405823526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 131407344877774) (lf 3506553)) (node (node (lf 14161191059) (lf 990868890009567240) (lf 14161191059) (lf 14161191059)) (node (lf 129207314800843) (lf 8707773031077955321912) (lf 129207314800843) (lf 129207314800843)) (lf 9445854497302812360888) (lf 136351656640566)) (node (node (lf 1286173) (lf 120952453791752) (lf 1286173) (lf 1286173)) (node (lf 12691900407449987498056) (lf 9003074068540780544074) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3195139) (lf 101161445556232)) (node (node (lf 1548459) (lf 8560280119092047478796) (lf 1548459) (lf 1548459)) (lf 860261) (lf 3293509) (lf 81370236518420))) (node (node (node (lf 891803995751956615) (lf 108864469663814) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 2621500) (lf 8560136024794692288562) (lf 2621500) (lf 2621500)) (lf 16577880243) (lf 102264782405656)) (node (node (lf 702645114753925252) (lf 846774590507466760) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7315431437) (lf 8560199080687033729084) (lf 7315431437) (lf 7315431437)) (lf 16846119099) (lf 2064508)) (node (node (lf 121508719730837) (lf 7453151215494289850380) (lf 121508719730837) (lf 121508719730837)) (lf 68725987057755) (lf 3178773) (lf 127550328922120)) (node (node (lf 1378133375436873746) (lf 8117369114535909539860) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 7047274535) (lf 3162451) (lf 1044940128051331110))) (node (node (node (lf 11476885643) (lf 1098989367538212938) (lf 11476885643) (lf 11476885643)) (node (lf 12027736550504854511622) (lf 945853784188928050) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 136355885498596) (lf 117657945423896)) (node (node (lf 12282159239) (lf 1044936275599491080) (lf 12282159239) (lf 12282159239)) (node (lf 1835208) (lf 8707773037675025088580) (lf 1835208) (lf 1835208)) (lf 141304224719037) (lf 117661569302606)) (node (node (lf 1237135) (lf 7453313345080875483148) (lf 1237135) (lf 1237135)) (lf 794719) (lf 3260709) (lf 882782499154460684)) (node (node (lf 11437512781245968695318) (lf 8707709960891962720276) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 16712016103) (lf 3277149) (lf 860290894866645042)))) (node (node (node (node (lf 1138823) (lf 1062954527768805432) (lf 1138823) (lf 1138823)) (node (lf 136351858475160) (lf 8707908119275567382548) (lf 136351858475160) (lf 136351858475160)) (lf 16846250155) (lf 3375473)) (node (node (lf 1543675923) (lf 1099005865245966440) (lf 1543675923) (lf 1543675923)) (node (lf 48933166948361) (lf 882806687940509752) (lf 48933166948361) (lf 48933166948361)) (lf 66528305946681) (lf 9298086840443081441308)) (node (node (lf 1269787) (lf 108857557303304) (lf 1269787) (lf 1269787)) (node (lf 1108007568553951382) (lf 9003002008747719229510) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056431) (lf 127556167467103)) (node (node (lf 1908903) (lf 9002902897670079692812) (lf 1908903) (lf 1908903)) (lf 1594336947366314084) (lf 3178813) (lf 860285395295158292))) (node (node (node (lf 13221601413) (lf 107758515585092) (lf 13221601413) (lf 13221601413)) (node (lf 8389107771) (lf 1098969576328855590) (lf 8389107771) (lf 8389107771)) (lf 1990771) (lf 3416479)) (node (node (lf 14161240211) (lf 765693303332175880) (lf 14161240211) (lf 14161240211)) (node (lf 119860593516682) (lf 1062950674377670712) (lf 119860593516682) (lf 119860593516682)) (lf 1153058410180968632) (lf 138550948364346)) (node (node (lf 10478164980977407000588) (lf 1044956066809085960) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 51133398278219) (lf 1044956066809086040) (lf 51133398278219) (lf 51133398278219)) (lf 3293443) (lf 107758515421192)) (node (node (lf 15906349227) (lf 9003074034455920082956) (lf 15906349227) (lf 15906349227)) (lf 7852564549) (lf 3227975) (lf 1062954525352886292))) (node (node (node (lf 1138699) (lf 1044943972181205062) (lf 1138699) (lf 1138699)) (node (lf 125907571875973) (lf 882803389405626418) (lf 125907571875973) (lf 125907571875973)) (lf 2007157) (lf 119856968712216)) (node (node (lf 85772108734596) (lf 945853783786012680) (lf 85772108734596) (lf 85772108734596)) (node (lf 13893198023) (lf 1098981670956761148) (lf 13893198023) (lf 13893198023)) (lf 68727329366077) (lf 113263120072776)) (node (node (lf 8117414157133615939732) (lf 9002677717688710758412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389402717) (lf 3490073) (lf 134148203995144)) (node (node (lf 102816619585683) (lf 7231952420594004721684) (lf 102816619585683) (lf 102816619585683)) (lf 16577798375) (lf 3293523) (lf 882810541734133802))) (node (node (node (lf 1155085) (lf 1044950569250971730) (lf 1155085) (lf 1155085)) (node (lf 118210990497927) (lf 990889780731117618) (lf 118210990497927) (lf 118210990497927)) (lf 8121147447) (lf 100066027552796)) (node (node (lf 48929945346069) (lf 891816085010481160) (lf 48929945346069) (lf 48929945346069)) (node (lf 1522266157846519826) (lf 1044942872669519940) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 139104664527037) (lf 138552290541646)) (node (node (lf 10805813401) (lf 8707691942095406694412) (lf 10805813401) (lf 10805813401)) (lf 1843423) (lf 3211559) (lf 909804096918732812)) (node (node (lf 100617327796375) (lf 8707745989688981749780) (lf 100617327796375) (lf 100617327796375)) (lf 15638241481) (lf 3375457) (lf 891817741525762098)))) (node (node (node (node (lf 1089541) (lf 909832140706365500) (lf 1089541) (lf 1089541)) (node (lf 33539064422427) (lf 9002812839971183280166) (lf 33539064422427) (lf 33539064422427)) (lf 8389501035) (lf 3506545)) (node (node (lf 3422740499) (lf 666609712007053320) (lf 3422740499) (lf 3422740499)) (node (lf 15638012103) (lf 9002893914660080746552) (lf 15638012103) (lf 15638012103)) (lf 136905775554793) (lf 138548935098396)) (node (node (lf 6107389979) (lf 111056580591624) (lf 6107389979) (lf 6107389979)) (node (lf 53332287348761) (lf 8560235117180634153034) (lf 53332287348761) (lf 53332287348761)) (lf 1958079) (lf 81370235961352)) (node (node (lf 1400875) (lf 8707773006888699510796) (lf 1400875) (lf 1400875)) (lf 1925351) (lf 3408193) (lf 882786897200971796))) (node (node (node (lf 4764803079) (lf 1062957277017636932) (lf 4764803079) (lf 4764803079)) (node (lf 16980091067) (lf 7231952432688632627242) (lf 16980091067) (lf 16980091067)) (lf 7852679219) (lf 3473791)) (node (node (lf 10182728842672787832836) (lf 909808493555515400) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 6241738821) (lf 8707908139066776682552) (lf 6241738821) (lf 6241738821)) (lf 8255135803) (lf 138551887888456)) (node (node (lf 121506572230805) (lf 1099005860212703240) (lf 121506572230805) (lf 121506572230805)) (node (lf 138003542139083) (lf 8707908158857985982556) (lf 138003542139083) (lf 138003542139083)) (lf 3211529) (lf 111057050353672)) (node (node (lf 1941645) (lf 6567806583544469602324) (lf 1941645) (lf 1941645)) (lf 16443580645) (lf 3162443) (lf 860288695038050342))) (node (node (node (lf 2885902347) (lf 945866978798223434) (lf 2885902347) (lf 2885902347)) (node (lf 125357748953220) (lf 7453376416366379712562) (lf 125357748953220) (lf 125357748953220)) (lf 1675405039932162148) (lf 102264782405656)) (node (node (lf 3691175955) (lf 1098976173398310920) (lf 3691175955) (lf 3691175955)) (node (lf 13893165199) (lf 7453376426261984362564) (lf 13893165199) (lf 13893165199)) (lf 139105067245805) (lf 117661166649416)) (node (node (lf 157236471218198) (lf 8560036924712169029644) (lf 157236471218198) (lf 157236471218198)) (lf 139103322218715) (lf 3359007) (lf 860280996711710732)) (node (node (lf 133053390700723) (lf 9002839851673342902292) (lf 133053390700723) (lf 133053390700723)) (lf 16577781959) (lf 3211609) (lf 909820589593149482))) (node (node (node (lf 237581) (lf 120952655151192) (lf 237581) (lf 237581)) (node (lf 963883583378350214) (lf 9003001997752602951730) (lf 963883583378350214) (lf 963883583378350214)) (lf 16712130775) (lf 1277980)) (node (node (lf 48932092846101) (lf 990895278289027080) (lf 48932092846101) (lf 48932092846101)) (node (lf 120410953375891) (lf 8707908145663846449220) (lf 120410953375891) (lf 120410953375891)) (lf 9445872513900345131196) (lf 123159664394326)) (node (node (lf 2392164) (lf 8560136003903971360780) (lf 2392164) (lf 2392164)) (lf 1585320401457348696) (lf 3244331) (lf 76972190007308)) (node (node (lf 9076653869361651925158) (lf 8117459186528457113620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8255283307) (lf 3162467) (lf 105015306551346))))) (node (node (node (node (node (lf 155653) (lf 1098976173398679602) (lf 155653) (lf 155653)) (node (lf 3825655833) (lf 8707773011286746021908) (lf 3825655833) (lf 3825655833)) (lf 16040960235) (lf 3342691)) (node (node (lf 13892706439) (lf 134153237332056) (lf 13892706439) (lf 13892706439)) (node (lf 48933166964805) (lf 846777890921480248) (lf 48933166964805) (lf 48933166964805)) (lf 16577781943) (lf 102265050841116)) (node (node (lf 101715631349909) (lf 909834881834975240) (lf 101715631349909) (lf 101715631349909)) (node (lf 1761367) (lf 9002920943954426413126) (lf 1761367) (lf 1761367)) (lf 1007711) (lf 138555109113976)) (node (node (lf 3691307015) (lf 8117450174931155845132) (lf 3691307015) (lf 3691307015)) (lf 1153045214564941984) (lf 3457327) (lf 1062954524816015372))) (node (node (node (lf 1409392645) (lf 1062954528037240892) (lf 1409392645) (lf 1409392645)) (node (lf 7010609527555859234970) (lf 8560172046994641551398) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 138554371817700) (lf 3342709)) (node (node (lf 10134659219) (lf 909804095508938760) (lf 10134659219) (lf 10134659219)) (node (lf 7181393995) (lf 909828285704781880) (lf 7181393995) (lf 7181393995)) (lf 136905641238713) (lf 1490998)) (node (node (lf 12550627475) (lf 115454627168264) (lf 12550627475) (lf 12550627475)) (node (lf 53332287234073) (lf 8707854105766852788298) (lf 53332287234073) (lf 53332287234073)) (lf 141304157634784) (lf 105015306240008)) (node (node (lf 15772115115) (lf 1044912086343942156) (lf 15772115115) (lf 15772115115)) (lf 7315726437) (lf 3178821) (lf 945860935041040404))) (node (node (node (lf 11208417415) (lf 909835982755938374) (lf 11208417415) (lf 11208417415)) (node (lf 1564855) (lf 7231952437086679138354) (lf 1564855) (lf 1564855)) (lf 16443662547) (lf 85772107743256)) (node (node (lf 86321931657363) (lf 91265370996744) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315480589) (lf 8707746011679214305340) (lf 7315480589) (lf 7315480589)) (lf 16846315739) (lf 1785946)) (node (node (lf 121506840682637) (lf 6936642381429482881036) (lf 121506840682637) (lf 121506840682637)) (lf 9224371956933029609626) (lf 3490065) (lf 120959097602056)) (node (node (lf 32439284424723) (lf 7453286327881157722132) (lf 32439284424723) (lf 32439284424723)) (lf 1099008067021611204) (lf 3359055) (lf 945860936248999974))) (node (node (node (lf 13624254603) (lf 1062960575552520266) (lf 13624254603) (lf 13624254603)) (node (lf 12027664488512367419398) (lf 909824987169898546) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 1135043461982863588) (lf 8265042148516679974936)) (node (node (lf 14429659287) (lf 945857082320945160) (lf 14429659287) (lf 14429659287)) (node (lf 15034073288) (lf 909834882774548548) (lf 15034073288) (lf 15034073288)) (lf 139105067049149) (lf 8043744296414825070664)) (node (node (lf 1269911) (lf 6936804511016068513804) (lf 1269911) (lf 1269911)) (lf 123160135155868) (lf 3522847) (lf 860290892316508172)) (node (node (lf 31339772796967) (lf 846758099712180244) (lf 31339772796967) (lf 31339772796967)) (lf 8121032777) (lf 3391835) (lf 1044928579018416170)))) (node (node (node (node (lf 1106053) (lf 105015709204536) (lf 1106053) (lf 1106053)) (node (lf 12416639129) (lf 1062930883168370708) (lf 12416639129) (lf 12416639129)) (lf 16040943819) (lf 3309929)) (node (node (lf 2228232) (lf 1062970465587028060) (lf 2228232) (lf 2228232)) (node (lf 48933166964745) (lf 9002857885863061717048) (lf 48933166964745) (lf 48933166964745)) (lf 66528440295513) (lf 7896134290838605381660)) (node (node (lf 101165338640532) (lf 1062957271447273480) (lf 101165338640532) (lf 101165338640532)) (node (lf 135804116066455) (lf 1062958370959065158) (lf 135804116066455) (lf 135804116066455)) (lf 2105583) (lf 105012756471820)) (node (node (lf 15503646887) (lf 891789697939456012) (lf 15503646887) (lf 15503646887)) (lf 876647) (lf 3227955) (lf 860278798225293332))) (node (node (node (lf 4630683653) (lf 909834883244310596) (lf 4630683653) (lf 4630683653)) (node (lf 9224227823600260169882) (lf 945847187119161382) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 24696946792) (lf 3187075)) (node (node (lf 12013723795) (lf 1044912086343319560) (lf 12013723795) (lf 12013723795)) (node (lf 120410416439435) (lf 945857082723811384) (lf 120410416439435) (lf 120410416439435)) (lf 1153058410315284664) (lf 138550679928886)) (node (node (lf 33537050976269) (lf 127550328864776) (lf 33537050976269) (lf 33537050976269)) (node (lf 12691792317210438467608) (lf 1044950569250914386) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3219847) (lf 105015977410568)) (node (node (lf 1400973) (lf 8707854071681992327180) (lf 1400973) (lf 1400973)) (lf 7852630117) (lf 3342661) (lf 990873288258060308))) (node (node (node (lf 1677795335) (lf 108858027212870) (lf 1677795335) (lf 1677795335)) (node (lf 2621496) (lf 7305793456577180106802) (lf 2621496) (lf 2621496)) (lf 16846315731) (lf 109961363914776)) (node (node (lf 85772108734610) (lf 882803388063301640) (lf 85772108734610) (lf 85772108734610)) (node (lf 7315628045) (lf 8707773033276978577468) (lf 7315628045) (lf 7315628045)) (lf 9298289549712696230074) (lf 138550679928886)) (node (node (lf 121508719730829) (lf 666609716570521612) (lf 121508719730829) (lf 121508719730829)) (lf 8389369947) (lf 3277077) (lf 129755190755336)) (node (node (lf 1378164162030911539) (lf 8560090972305744085012) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 7986798631) (lf 3195219) (lf 1098983323579875366))) (node (node (node (lf 13624369291) (lf 115461539430482) (lf 13624369291) (lf 13624369291)) (node (lf 118211393167559) (lf 8117513246216660074546) (lf 118211393167559) (lf 118211393167559)) (lf 138554908754148) (lf 123155503644696)) (node (node (lf 14429642887) (lf 1062950674377408520) (lf 14429642887) (lf 14429642887)) (node (lf 1728595) (lf 9002920942854914785348) (lf 1728595) (lf 1728595)) (lf 141304224653533) (lf 119860592590926)) (node (node (lf 1564823) (lf 828739303156154380) (lf 1564823) (lf 1564823)) (lf 778331) (lf 3309861) (lf 891817738975625228)) (node (node (lf 101717107957927) (lf 9002857866071852417044) (lf 101717107957927) (lf 101717107957927)) (lf 15638257865) (lf 3293533) (lf 882810542271004722)))) (node (node (node (node (lf 1204359) (lf 1098983324787834936) (lf 1204359) (lf 1204359)) (node (lf 1531963) (lf 9003056024455457079316) (lf 1531963) (lf 1531963)) (lf 15772246187) (lf 3408241)) (node (node (lf 1812111379) (lf 1099005860212703327) (lf 1812111379) (lf 1812111379)) (node (lf 57729259970569) (lf 8117450199120411656248) (lf 57729259970569) (lf 57729259970569)) (lf 66527500640313) (lf 119857237147676)) (node (node (lf 3959660571) (lf 1044943972181000200) (lf 3959660571) (lf 3959660571)) (node (lf 1108007568553853078) (lf 8707908146763358076998) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056383) (lf 105012755791880)) (node (node (lf 15637880999) (lf 909804096448970764) (lf 15637880999) (lf 15637880999)) (lf 1892581) (lf 3277117) (lf 801722103908155412))) (node (node (node (lf 13221666949) (lf 990899676537126980) (lf 13221666949) (lf 13221666949)) (node (lf 8389107741) (lf 7231925411090868355114) (lf 8389107741) (lf 8389107741)) (lf 7986913395) (lf 3359103)) (node (node (lf 14161436819) (lf 801722100888010760) (lf 14161436819) (lf 14161436819)) (node (lf 128656686538890) (lf 1098979471933505592) (lf 128656686538890) (lf 128656686538890)) (lf 2056315) (lf 1638472)) (node (node (lf 10478164998020038606860) (lf 1062970465587003400) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 104576584825608357357895706) (lf 1062970465587003480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3318163) (lf 108864469516296)) (node (node (lf 15906201741) (lf 6936723450620822208532) (lf 15906201741) (lf 15906201741)) (lf 958565) (lf 3260743) (lf 1062930883168428052))) (node (node (node (lf 1812045835) (lf 1062958370959122502) (lf 1812045835) (lf 1812045835)) (node (lf 15302459589) (lf 8117450195821876772914) (lf 15302459589) (lf 15302459589)) (lf 13724936103172250681444) (lf 123155503644696)) (node (node (lf 1237015) (lf 97862440861704) (lf 1237015) (lf 1237015)) (node (lf 16040714443) (lf 8560280145480326545468) (lf 16040714443) (lf 16040714443)) (lf 68727329235005) (lf 7896134315027861192776)) (node (node (lf 8117414157133615939724) (lf 6789149493632830849036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 6510321693) (lf 3522841) (lf 860268902083624972)) (node (node (lf 133603213631667) (lf 7305739396888977145876) (lf 133603213631667) (lf 133603213631667)) (lf 15638257863) (lf 3342675) (lf 882798991828877354))) (node (node (node (lf 1946263563) (lf 1062964968028889170) (lf 1946263563) (lf 1946263563)) (node (lf 127008023109831) (lf 1044932977064869938) (lf 127008023109831) (lf 127008023109831)) (lf 7986896951) (lf 102265050841116)) (node (node (lf 31337759301641) (lf 909830483788398600) (lf 31337759301641) (lf 31337759301641)) (node (lf 1522279351986053138) (lf 1062957271447437380) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 139104664395965) (lf 8043744299713359953998)) (node (node (lf 15100813469) (lf 9002839847275296391180) (lf 15100813469) (lf 15100813469)) (lf 1827035) (lf 3227943) (lf 945860934504169484)) (node (node (lf 135801968418983) (lf 9002893894868871446548) (lf 135801968418983) (lf 135801968418983)) (lf 16712016073) (lf 3473761) (lf 909832140035276850)))) (node (node (node (node (lf 872488965) (lf 909830485197799484) (lf 872488965) (lf 872488965)) (node (lf 67623924883483) (lf 7231952430489609371686) (lf 67623924883483) (lf 67623924883483)) (lf 893035) (lf 3539313)) (node (node (lf 5570224147) (lf 828739301008310280) (lf 5570224147) (lf 5570224147)) (node (lf 15638012101) (lf 891813887195267128) (lf 15638012101) (lf 15638012101)) (lf 136905775554745) (lf 8043744272225569259548)) (node (node (lf 10537361555) (lf 990902974870536200) (lf 10537361555) (lf 10537361555)) (node (lf 66526426882121) (lf 990902974870650954) (lf 66526426882121) (lf 66526426882121)) (lf 9445859000902036996286) (lf 105014500835336)) (node (node (lf 3959775243) (lf 9002920912068589207564) (lf 3959775243) (lf 3959775243)) (lf 1990887) (lf 3473729) (lf 891817739512496148))) (node (node (node (lf 2617434119) (lf 1062957271447494724) (lf 2617434119) (lf 2617434119)) (node (lf 139100906021021) (lf 828755795830571050) (lf 139100906021021) (lf 139100906021021)) (lf 7986896947) (lf 3506559)) (node (node (lf 1243008891927830546) (lf 81369766199304) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 7315480645) (lf 7305793462074738245692) (lf 7315480645) (lf 7315480645)) (lf 16980599027) (lf 1687630)) (node (node (lf 121506572230797) (lf 1099008059235991560) (lf 121506572230797) (lf 121506572230797)) (node (lf 121510733373595) (lf 9003056064037875679324) (lf 121510733373595) (lf 121510733373595)) (lf 3293449) (lf 115461539381256)) (node (node (lf 129754989936780) (lf 765693306419363860) (lf 129754989936780) (lf 129754989936780)) (lf 15638241477) (lf 3195211) (lf 860290894061338662))) (node (node (node (lf 5033517067) (lf 111063492919370) (lf 5033517067) (lf 5033517067)) (node (lf 15302434948) (lf 891810588660383794) (lf 15302434948) (lf 15302434948)) (lf 1675407238955417700) (lf 7600959361861928157208)) (node (node (lf 5838659603) (lf 846777889042399240) (lf 5838659603) (lf 5838659603)) (node (lf 131405532717255) (lf 891820484265033796) (lf 131405532717255) (lf 131405532717255)) (lf 139105067245789) (lf 119860189937736)) (node (node (lf 1319067) (lf 9002758782482003574796) (lf 1319067) (lf 1319067)) (lf 123709890977949) (lf 3408159) (lf 765688908842614796)) (node (node (lf 133053122240658) (lf 7231970434992514236436) (lf 133053122240658) (lf 133053122240658)) (lf 16577781927) (lf 3277145) (lf 945860936517435434))) (node (node (node (lf 10537246859) (lf 127556167467096) (lf 10537246859) (lf 10537246859)) (node (lf 1035941177416278150) (lf 9003056040948131495986) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16712130743) (lf 123155772080156)) (node (node (lf 48932092846089) (lf 1044938474622779400) (lf 48932092846089) (lf 48932092846089)) (node (lf 133055538446547) (lf 9003056050843736145988) (lf 133055538446547) (lf 133055538446547)) (lf 9445872513900345000124) (lf 136353804124246)) (node (node (lf 19596607492) (lf 8707709956493916209164) (lf 19596607492) (lf 19596607492)) (lf 193520556818524) (lf 3260715) (lf 990896930777956364)) (node (node (lf 9076653869361651925142) (lf 8560181044298291658772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315742795) (lf 3195235) (lf 1044940128856637490))))) (node (node (node (node (node (lf 155655) (lf 882810542673657912) (lf 155655) (lf 155655)) (node (lf 8120639543) (lf 9002920916466635718676) (lf 8120639543) (lf 8120639543)) (lf 16846266603) (lf 3178857)) (node (node (lf 113259295359110) (lf 1044956072647655516) (lf 113259295359110) (lf 113259295359110)) (node (lf 57729259987013) (lf 8117414170323392626744) (lf 57729259987013) (lf 57729259987013)) (lf 16577650871) (lf 7600959364060951412764)) (node (node (lf 828750302635278484) (lf 107758045659144) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 48934106587207) (lf 945864779305205830) (lf 48934106587207) (lf 48934106587207)) (lf 210014909153374) (lf 8265123247394833252438)) (node (node (lf 6912663591) (lf 8560172032700990390284) (lf 6912663591) (lf 6912663591)) (lf 843877) (lf 3506479) (lf 1062926485121916940))) (node (node (node (lf 106501) (lf 891820491177246788) (lf 106501) (lf 106501)) (node (lf 9224227824150620029098) (lf 8707745999584586399782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040943823) (lf 3252619)) (node (node (lf 10403094675) (lf 945832893064773640) (lf 10403094675) (lf 10403094675)) (node (lf 6107521035) (lf 8117477220718175928376) (lf 6107521035) (lf 6107521035)) (lf 141303956185273) (lf 119858981978166)) (node (node (lf 14698111115) (lf 1044950569250865160) (lf 14698111115) (lf 14698111115)) (node (lf 66526963769369) (lf 8707908148962381332554) (lf 66526963769369) (lf 66526963769369)) (lf 3162371) (lf 97862910623752)) (node (node (lf 15771984011) (lf 1062926485121859596) (lf 15771984011) (lf 15771984011)) (lf 7852597349) (lf 3195205) (lf 945837291984273428))) (node (node (node (lf 13355901063) (lf 945864786217418822) (lf 13355901063) (lf 13355901063)) (node (lf 21475328056) (lf 828760193877082162) (lf 21475328056) (lf 21475328056)) (lf 16443662515) (lf 9150287705672744402968)) (node (node (lf 86321931657349) (lf 1062940778772611080) (lf 86321931657349) (lf 86321931657349)) (node (lf 7315628101) (lf 891816086218522684) (lf 7315628101) (lf 7315628101)) (lf 16846250203) (lf 1835104)) (node (node (lf 103914386137229) (lf 7231790286609372577804) (lf 103914386137229) (lf 103914386137229)) (lf 9224371956382669815962) (lf 3522833) (lf 120952655151112)) (node (node (lf 63225878470707) (lf 7748434233061047418900) (lf 63225878470707) (lf 63225878470707)) (lf 1892455) (lf 3490127) (lf 105014501244966))) (node (node (node (lf 11476787339) (lf 1062960569982378058) (lf 11476787339) (lf 11476787339)) (node (lf 12027736546106405347334) (lf 8560199075189475590194) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1135043461982863588) (lf 9150485864056349065240)) (node (node (lf 12282159251) (lf 101160975794184) (lf 12282159251) (lf 12282159251)) (node (lf 1687752) (lf 8117477227315245695044) (lf 1687752) (lf 1687752)) (lf 141304224719085) (lf 8265105225299742343240)) (node (node (lf 1269903) (lf 7231952416195958210572) (lf 1269903) (lf 1269903)) (lf 138553297944732) (lf 3178789) (lf 846753702135431180)) (node (node (lf 30239992635415) (lf 8117414150532183326740) (lf 30239992635415) (lf 30239992635415)) (lf 13282196222757368004680) (lf 3539291) (lf 1062954526829281322)))) (node (node (node (node (lf 1138821) (lf 122607895248952) (lf 1138821) (lf 1138821)) (node (lf 136901614297241) (lf 1098959680724205588) (lf 136901614297241) (lf 136901614297241)) (lf 16040943787) (lf 3342697)) (node (node (lf 18253709320) (lf 1062977068226936936) (lf 18253709320) (lf 18253709320)) (node (lf 57729259986953) (lf 7305793459875714990136) (lf 57729259986953) (lf 57729259986953)) (lf 66528306077785) (lf 8043708243428550230044)) (node (node (lf 101165808427158) (lf 909835981346619400) (lf 101165808427158) (lf 101165808427158)) (node (lf 1108007568553951430) (lf 1098987168514900038) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105535) (lf 107764958093380)) (node (node (lf 126456052375686) (lf 8560181039900245147660) (lf 126456052375686) (lf 126456052375686)) (lf 942183) (lf 3277107) (lf 747678908379611156))) (node (node (node (lf 565253) (lf 945863686705791044) (lf 565253) (lf 565253)) (node (lf 1548349) (lf 990883183661350950) (lf 1548349) (lf 1548349)) (lf 3014764) (lf 3219847)) (node (node (lf 14161207443) (lf 1062926485121237000) (lf 14161207443) (lf 14161207443)) (node (lf 129206509461643) (lf 990893079266000952) (lf 129206509461643) (lf 129206509461643)) (lf 1121531563521933496) (lf 109963645616186)) (node (node (lf 51129237020685) (lf 129749620555784) (lf 51129237020685) (lf 51129237020685)) (node (lf 12691900407449987498008) (lf 8560280157574954451026) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3260675) (lf 103360468844552)) (node (node (lf 1941675) (lf 8707908114877520871436) (lf 1941675) (lf 1941675)) (lf 7315693637) (lf 3162439) (lf 1044940126843371540))) (node (node (node (lf 4899151881) (lf 990900776048754758) (lf 4899151881) (lf 4899151881)) (node (lf 1613893) (lf 7453367409167124955186) (lf 1613893) (lf 1613893)) (lf 16846315699) (lf 1245208)) (node (node (lf 83572884127876) (lf 891810587452260360) (lf 83572884127876) (lf 83572884127876)) (node (lf 1695823) (lf 8560235109484052758588) (lf 1695823) (lf 1695823)) (lf 2072701) (lf 7896107285733515526202)) (node (node (lf 6936696433977169445004) (lf 8559955859918876213260) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 6241869853) (lf 3293461) (lf 129749620613128)) (node (node (lf 1378164161762451474) (lf 9002812830075578630164) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 6912794663) (lf 3227987) (lf 860285396771553322))) (node (node (node (lf 13624500363) (lf 115455096979538) (lf 13624500363) (lf 13624500363)) (node (lf 127007486189767) (lf 8560235103986494619698) (lf 127007486189767) (lf 127007486189767)) (lf 138555110105316) (lf 136349643374616)) (node (node (lf 14429905047) (lf 1098979471933243400) (lf 14429905047) (lf 14429905047)) (node (lf 63227757748243) (lf 8560235113882099269700) (lf 63227757748243) (lf 63227757748243)) (lf 141304224522429) (lf 123159127523406)) (node (node (lf 1564815) (lf 8117396131735627300876) (lf 1564815) (lf 1564815)) (lf 778327) (lf 3326245) (lf 891789698409218060)) (node (node (lf 135802102669491) (lf 7453367392674450538516) (lf 135802102669491) (lf 135802102669491)) (lf 136904835899593) (lf 3342685) (lf 882803389875388466)))) (node (node (node (node (lf 1204363) (lf 882810542942093372) (lf 1204363) (lf 1204363)) (node (lf 33539064487979) (lf 9003074038853966594068) (lf 33539064487979) (lf 33539064487979)) (lf 9224444023324234301610) (lf 3457393)) (node (node (lf 3422724115) (lf 1099008064269221996) (lf 3422724115) (lf 3422724115)) (node (lf 57730333745161) (lf 8560172056890246201400) (lf 57730333745161) (lf 57730333745161)) (lf 13872496543863466033208) (lf 123155772080156)) (node (node (lf 6107144219) (lf 1062958370958917640) (lf 6107144219) (lf 6107144219)) (node (lf 9076798001593970114710) (lf 9003056051943247773766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023663) (lf 76972189384712)) (node (node (lf 1908921) (lf 8117477196528920117260) (lf 1908921) (lf 1908921)) (lf 1925349) (lf 3350935) (lf 828743701672427540))) (node (node (node (lf 1105927) (lf 1044942878508122180) (lf 1105927) (lf 1105927)) (node (lf 1423205656064114716) (lf 801734198066298922) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 8255348851) (lf 3383707)) (node (node (lf 1220629) (lf 828743699054886920) (lf 1220629) (lf 1220629)) (node (lf 128657491845258) (lf 8560280143281303289912) (lf 128657491845258) (lf 128657491845258)) (lf 8389615707) (lf 119860189937736)) (node (node (lf 86322065875085) (lf 1098999263142838280) (lf 86322065875085) (lf 86322065875085)) (node (lf 121510733439179) (lf 1062977062656868440) (lf 121510733439179) (lf 121510733439179)) (lf 3326211) (lf 108858027065352)) (node (node (lf 1548429) (lf 747678907909849108) (lf 1548429) (lf 1548429)) (lf 827461) (lf 3293511) (lf 1098983322371915796))) (node (node (node (lf 2885787659) (lf 1098987173548294214) (lf 2885787659) (lf 2885787659)) (node (lf 13423386756) (lf 8560172053591711318066) (lf 13423386756) (lf 13423386756)) (lf 13724936103172250681444) (lf 136349643374616)) (node (node (lf 3691192343) (lf 990889780730806280) (lf 3691192343) (lf 3691192343)) (node (lf 13893197967) (lf 8707908141265799938108) (lf 13893197967) (lf 13893197967)) (lf 14020088513050675347548) (lf 8043708267617806041160)) (node (node (lf 8117414155484147122316) (lf 7231871351402665394188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8389369885) (lf 3375389) (lf 666609717040283660)) (node (node (lf 133603213598867) (lf 828743701202665492) (lf 133603213598867) (lf 133603213598867)) (lf 16040911047) (lf 3490135) (lf 891817740988891178))) (node (node (node (lf 106507) (lf 1098993770618060882) (lf 106507) (lf 106507)) (node (lf 118211393151111) (lf 1098976173398622258) (lf 118211393151111) (lf 118211393151111)) (lf 16712130803) (lf 109961632350236)) (node (node (lf 31337759285257) (lf 945859281344233480) (lf 31337759285257) (lf 31337759285257)) (node (lf 1522279352254488594) (lf 8560280149878373056580) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 139104127525053) (lf 9298140911126400680014)) (node (node (lf 15100813465) (lf 7231970430594467725324) (lf 15100813465) (lf 15100813465)) (lf 1827031) (lf 3326247) (lf 945832893937762316)) (node (node (lf 135801968320663) (lf 7453376399873705295892) (lf 135801968320663) (lf 135801968320663)) (lf 1117020816129425608) (lf 3490145) (lf 909824987639660594)))) (node (node (node (node (lf 1409359877) (lf 105015977639996) (lf 1409359877) (lf 1409359877)) (node (lf 103916399648939) (lf 828753596807315494) (lf 103916399648939) (lf 103916399648939)) (lf 1024109) (lf 3178869)) (node (node (lf 5570256915) (lf 846753699786227720) (lf 5570256915) (lf 5570256915)) (node (lf 127556839325892) (lf 8117459206319666413624) (lf 127556839325892) (lf 127556839325892)) (lf 136905775456441) (lf 8265105201110486532124)) (node (node (lf 10537361547) (lf 1044946171204288520) (lf 10537361547) (lf 10537361547)) (node (lf 48934106505241) (lf 1044946171204403274) (lf 48934106505241) (lf 48934106505241)) (lf 17249050873) (lf 91265840758792)) (node (node (lf 7181131819) (lf 945832893468000268) (lf 7181131819) (lf 7181131819)) (lf 1990891) (lf 3506497) (lf 891794096455729172))) (node (node (node (lf 4765048839) (lf 1098986074036666436) (lf 4765048839) (lf 4765048839)) (node (lf 16980091037) (lf 8560136020396645777450) (lf 16980091037) (lf 16980091037)) (lf 7718199347) (lf 3539327)) (node (node (lf 1243006692703223812) (lf 1044916484389896200) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 5033730061) (lf 7453367414664683094076) (lf 5033730061) (lf 5033730061)) (lf 16980599019) (lf 119860592590926)) (node (node (lf 88521223348365) (lf 6272559594774731063308) (lf 88521223348365) (lf 88521223348365)) (node (lf 138003407855819) (lf 9003074085033454960744) (lf 138003407855819) (lf 138003407855819)) (lf 3326217) (lf 115455096930312)) (node (node (lf 2474026) (lf 9002776801278559600660) (lf 2474026) (lf 2474026)) (lf 16443613413) (lf 3244363) (lf 882810541465698342))) (node (node (node (lf 9597722763) (lf 111057050468426) (lf 9597722763) (lf 9597722763)) (node (lf 1630279) (lf 8117459203021131530290) (lf 1630279) (lf 1630279)) (lf 1675407239156768868) (lf 109961363914776)) (node (node (lf 10268893331) (lf 882806686598234120) (lf 10268893331) (lf 10268893331)) (node (lf 8781650092016033906830) (lf 8117459212916736180292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139105067245757) (lf 123158724870216)) (node (node (lf 1319063) (lf 801717705391882252) (lf 1319063) (lf 1319063)) (lf 139103053766813) (lf 3440927) (lf 860285394758287372)) (node (node (lf 133053390676114) (lf 7305757411287486660628) (lf 133053390676114) (lf 133053390676114)) (lf 15503777959) (lf 3293529) (lf 105014769680426))) (node (node (node (lf 10537246853) (lf 127550328922200) (lf 10537246853) (lf 10537246853)) (node (lf 1035945575462789254) (lf 9003074055346641010738) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577880279) (lf 138548935098396)) (node (node (lf 10330573028832560988180) (lf 1062952873400696840) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 119861130453138) (lf 9003074065242245660740) (lf 119861130453138) (lf 119861130453138)) (lf 9445872513899808129212) (lf 123159932829786)) (node (node (lf 19596607492) (lf 7305793435686459179020) (lf 19596607492) (lf 19596607492)) (lf 193520556818520) (lf 3309867) (lf 990868890211549196)) (node (node (lf 9076653869361651826838) (lf 9002902902068126203924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315742763) (lf 3228003) (lf 1062954527366152242))))))
set_option maxRecDepth 524288 in
private def p21411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7e1bc82de83f709140fd41ff848a07fa100c245040108b6121822c844f090c11342258486089218bc377062d0c561bb831486270ddc18941f9848a07e20fec24503f90c3e1bb830e86230ddc188438586e60e121a3c375068d0d0e1ba8342868b0dd41a2420f841e30125c6c37717192e7e1228b9e983300cc5b44c17806a2d9a60ac3bb08cd304e0a580cc8abb15740ad4c11805a0942314c39d08cd175e2fc85d68b2318a42c84c0f8242053a606c54f0c45302e0bb810e824f049c0694c0980920a7a603c04907be0a02602c24508fa038c0fe4c038986089a1bfc36b06fd300612280e303f1267615e82cb13392ffe285851109f12ff622880b506012fee20a83a097f30dcc0bb8521070908a61218228820f05740b2810697ef05dc1c245818b2e16025fac0ab06050f761ee83d90a391b4634c82310da12fce055830097e3130c1144bef879200ec1f380510c1a14f62f8853c96ff10c42c1cb7f0b0508ae121822a97db090c261822a97d704840aa4add86c20baa4d6c0570341261614f82d9050126064c08af3051e2b724c0c29505122c2a4a1c98101fa03e44a1498192da03dc4a646ab8d5626044c282bd135926063558981057626224cdc295132f0ea4128498185821aaa15cc2d505711aae4cd8997058e2602324c6490caf081410586aa8c93195c103864897d3144428484b097cf03941894af985860afc57c45ff82ba059408445f580ba06822d5c5f10b5515fe0ae8165021d15ee04c802b171e15d65c480be8a9f17c42a7455189ea11a22a1c5ad099b165c2a844b5858e0b24457447587360e74266411386d608542f985f50c6e18642ad85830c6a150c30b81bf0382022c046842f0862066c1e5803900ae00741ff83a5034215fc2bd85f10c4e14cc2ff857500160e4c0c480db08ea056c2838113096a08aa30ac6310c6618521bec36b06f9140e03e8503008200625f2c3ad17c700840c044a797aa147c28e449f893e129c28e4be181f202fa2c5c62d0b152f7e1da83b115fd04461d0846108490436086815f02212f7629a85a697b701941594bd98c6e160a5ebc0e5021d2f5625f84bd07412f4e03282b497a313041af84fe979f045c19a4bc580ca0ada5dfc35f177b08fc2804bb98b3e17de2fc85f6975b0dd412184cb0a39096601a82589747114405a81dc82b311041d0847908d5055e0ab815d02b116be04b80c082ff0eac0bf4579879e00fc134453b8ad214d6317853a8a532efc2948ab1077a2a4c1dc8ab30ada14d42d582bd154a2eb4473852915620ef4549802f072e2ef41448ba28a9b00c40a380d08a630afc5dc452991ce00842d78aa507460e645e283c115660ff40be85670ad614a429885790a9a0b041628aaf12da06b40db8a3d150a01740d08217042a291c5e7812b0292275c5c881df016a2ab25e7c8e7004216bc5528bc507822acc1d1817d07fa0b144b681ad147a159c294857900ba06840db8a85042e291c10a80330732020400b81de979b04ac1b34bcb82562f261988bc7899e0d9a5e2c8e715260a5401083a3177e2f0e2b68bc18a6a16ac1284bbf91ce00845d04ba78b4a0942259c2cf05cd12be259850b095d2e8e54e82d3056916be5d188e707460e5c15a817d0ace14a42d78ba705a60a3c54e4bbd874609425d1c8e7074601944b6801d17462a4c14a825111ce01944b6801d07462eba5d1c8e700ca25b400e806f147a005c0098ba3156a0e8c1ca83c115660ffc0be85670a5217ec1668aaf177a2ab421c839307922a7414c8b98977b0e645cd4bbb96f616925dcc1bb12d92ede268845c976b009c0c04bb382e6042a5d8c4d308b92e8e1e18a93005e0e8c5d1817c975f16ac29a856d02f92eb615e82cb154a01944b64bab82922ea60188080974f0b3c1698a9d07922e9601d8266974715b429a85ab07862a4c01783bb15620e8c128829511cd2e861d1817c973f121c07781fc973b159c0be4b9b866e0c0a5ccc2d304f916ee2dd862d0acd2e5e01483b702f92e561cc825c9727113c26581de972302640604b8f876a06025c6c48701de0c4a5c5c43901320bda5c4c56b170f18442a64b858936128428e4b83806609622a9c5530bf218aa069c4c106850336069801101992d2620a806f0569029e2648226814b029c05281708aef005c5a24503826e04fc03e8171014a15da280c5010a12140a2bbc081003204dc09f8b488a7314e42bb45b78be216da5c0c507086218d45bfc6370c252df631685ba96f714a42d74b798c5a15e25bbc08116eb005c0684b73878209725b8c0e502e1174629885d096df0004304c3c904cd14b6296860896db0f9c1c784548b1f14c42c745b18a5a16c25b5c5bf0c4e173a2b9c62f0ae52da61de829d04b12d9e1e1825c96cb02a406845718c5a15c22c6c58d0c4e15ea5b1c0ab01a12d862fa8b5f8c32150a075c0e901da0062073c0eb01ce006206fc0e101be00625aec067035111be05481dc88d311bc1cc846896b702a45acc44703b92d5e0af816502a92d565aa8a95057e2a9a5aac2c305922a425a9c17316a3038c0874b4f823e048c15b4b4d969a2aac1658a90969b0b1415f8a98957f0b2c55f4913850e0a54148891283ab0e740ea818e969701045a4c04502e12d1e019825c968b00c40684b43804200ac013889a96832d044d382c916692d0616582c71345) (ReplayFast.packedGroup 6 0x15b23c0c243048a07840b685190f021fd402c8cd719aa210c42887d70fe60eac201817d062a159c1808565087e211a66ac243048a07840b685190e421d24392840307560c540be83010ace335439e4cd7848609140f0816d0a321ebc3c887930756100c18a817d0602159c3d28cd5887e1592421c2830076090c12281e110862dec29382690132025c3fcc30506021fe2421c56719051fd63d088430fb21ce43fa80570076025c2998c828f031e043aa876d0ebe1dc438a875b012e00ec02e817f0a6714cc2b64cd3848a33461ef8049031d205640a8cd1110a124443e4cd1892a124c4494815901a20442478814999f00ac07b87bc999b10245e24ccb80260202664c56f0301331e2b7817a998b03f40284cc3877a0dea660c021076e0a4c65d4cbf85a62d2265ec3ab005e0a4465dcbc3030132e61e48262996f0eac1488250996b0cdc5e24cb383c232c60088017010132be247845a96e7090c2058b73195b003c0d44cab87862d1a22bc56b0c22115a654c29d04a9329e2228464994b0ef412a4ca384860914650c0b508a207822c6c4090849000e0018005034216340e845898b12181264fc207040a02fc606845a9713111c0ed47cb84621aca3ddc3ff13591c763dd81970e391f1e08482128f7f0a4c128471d8f960eac38e87bf005e05fc2b685ab04a20a443e347cd82922d123e1c4f108d11d6622284f108d91c7638e875905061f2c1d587bb048a00840bf856d0ad214f429687c30916084c07887cc8f870a0c1f383c90f851f36028803b0f870a643e147c9829e04b433fc675046619fa3e2c48f0d911ef605f8b8902fd1e3624582128eb31eec1228759042609542878519078612a23acc7cb0f7603c4108871d004205fc2b6854f193e1f341e1846908d6096c222803500661f143c68759013202e4096812f0f7a13d43e44c9f8f960844364848f0f8d327614783c9007609a264dc02b017e32665c481808f77323c3dd4c97805e31ca64ac3d504fd324e24986c8991f05b40b1810e8f77323c3dd4c918156033a647c7c70e3a03f43274c8d8a1e1464258464d8d4608143264c8b8302116c644c6110ad5321e2228bf4990b08cc3574c3f889e30fa641c02b02f104d603d8134990305dc07283850a160c5263fc40b084931f601083b50a77014429d818098f704a4265834298f3148c2564c77983a093263ac175070931ce1db825096830c8437d4323864619ba592c0ef062d125e238849695cf04740a740b38d5617e457382cb164902be05980af02e12c8659089a7057e2bd226ccb4115e10c9619286e086470c8c32f434d896e0d3426c4c71848604840b84c49824208aa25dc23d1891046e25d811a98df04845f84c6d888e11aa635c1bf17b216641264c6980f6312a633c54501152d865b0808a8abf157c0454c65877e119a631c03903112e4e2888b9303f9318605481d898bf03bc18a4c5d81ca0c5262dc015019117262ad85c898b3039431c4c5780662dca62ac3db04fd314e091835d02a931461cb839f08d52be657c82d0989f0eec2354c4d849604d42ac859e9897107c31d4b5f888a2fca2afcb5f0abd31260908bec988f142c28884fe988b06a40de4c438a42130c27f4c4188fe147261fc44b0a3930f61f38c3b8a5a15a22fbc59f0bee0dfa61cc4c9045530de260835b09fd30d62938b9c95f32be40454b71833606fa310c37716e1136612584d90c42166a619c0c7018a00625dbcbb7085d30c60198256811f013c192808f16c20dfa617c0e703fd30b626583469857038c0fe4c29849630740454c2784960cd65e7842e8237046c19a4c2582c205ac0844c2381c607fa610c3c104a9307e09183448bcf0f7c13f45558aaa179a60ec5450b3d2fbe1258bb906f92f8630b8430979f168430e4bb796da0dfa5d3c37d16db17dc30d408d8a8e023257cc5c50a81266e2e885a88c7f05ac08745618b56158231ec5330ac118ee045842f0a8f151c30e463984da0c5231bc0b508a2077a31ac00d002a0342089c2430225140e01885028c670ecc5d34111877e0442318c3a716d918be1478bee8c5b007c5f04627875a2eda30cc3b5176117e61628af88be3008c4cd45c786da2f3a2d7c02b171d168e01685ae866b0db419a42d186e20b422adc5a30ab516862d185a08b13168c2c445558b4615522a3c5a30a8d056e2fc815a8ab317e42ac45978bf2171a2a2c5f90a89002e2cb800a8adf165c2b7453f8b2e14fa299c5f10a6517b62f885ec8bbf17c42ef45d38be2174a30bc6190c2d161630c8584814718cc05146218c6618c22f2c6330bc917f631b85fc8a6f18dc29b45e38c6e178a2e2c6370b89184630886208bd718442f545dd8c2217722cac6110b2916fe31385be8bb718bc2ed45658c5a1592293c62d0a4d172e31685ca8a0f18ec28346058c7e141a301c63d0a0d180631c85068bfb18d428343938c020e4a2fdc5fd072515962fd83928ac718141c945618c060e4a0adc56302b5157e2b0815a8ab715940ad45498abe056a29bc55b02b5028e2a480a2801714dc00545338a66002a297c52f001514ae295800a8a4f149c0054c1b875a06021bdc03504b90c261b7830886eb0dac1bd412786ea049a601c2431805034e1ba80d297ef0dcc5fb4be786ee2f9a5f8c24317e117d620185f4980b0ec45da4b9580662e52053c243014d)) (q (ReplayFast.packedGroup 6 0x30d23c8cc99018118ce05086328f130edc017817c8eeb13d41204633887e0bda047c101011e1fac40b8765005e0edc0c085670eea209415e881b0f9e18ca3bac02f076e1fac0c08567108618ce0e387d08ac713c41df846c838f1c7412182450d4a1ac40e38632811f058c0b4808f029e158a0c3c71d0486061a2b1c67b0462090c3584187830e06142b1852707f2014c0d4408f8202023c3cc81010fda025c015870f0e3a090c12281ad0fa6085c35081e7030a320c2b3852700b6157a389c0f900a1054e00481d0811f090c04787930d62085c389408f876e00bc121816302d21ac41188233030219ec365856d02a60d842a785ab0d8e030c04782508eb30efc3ac47138f221f3c42187a1057a1eca2c9c58b0b251c361698065066e0aca233c39708cd195e12182450d4208c4339449985a60b9a0e1c29b07ed04060e18101076e0ed4425410182021c543ee865709321fa43c444998fba1c5408086570eaa328c3ba80990e1a00bc21c8181093215b42b5854f0c2221a232bcca31762195c438880b01321c4c0178181093215b42a780bf01ee1d22405c7e91125195e32b848b1016225c0178243048a06042b3856d0b96153c2d580bf018209440958cb103c221dc219844705ea0c7c442480b805e090c12281810ada15ac2a7861108b610cc65981e08caf00bc6518245032e06042b6854f19d604ac5c880c30cae202a675c243048a32c40ec4ccd873a0e641fb4bb18e3233043d44897812233aa434c0bf0416116a41fc3b907ed1fa6121824517111f7638a87690fba1e6224cc181087202642b3856d0ad6172c2a7861105ea0bdc5c880bf08b60c8423880d9022e12640ad862a8fbb06ec41d87dd036e205a3eec02b194620bc1218245030215b42b5854f0c221e9444b883e8f4b10e45d84715848609146304633830e067c2b245c7999218922aac4b70e390a9601c80508203090c1228c6119f204041528754896f060c0cc42a5848609141528b890f6d0a9665187a5005e1c741e58243048a10e40ec81db002e0e7c0d48791054a18cc2b283ff03761eca152c2910f51040667c802f0e3a0f2c651817f0ace15b42b5854f0b56184438a85f104a20a4443685cb013210e45c880bf0aca0bd417b845b08ba036415284b7069e171c248855502011c56017817f0ada16ac3ee85f10e291f76017817f0ada153c43481ad1946090c12287dd0fd2225e04c84470182225c0f04869805e05fc2b6854f10d221dc659c0910182225e0958cb090d315b42a7871d0796090c1228099018204ac6598433088e159c2e5856505ee0ffc2018331112e33344344cf9994620bc3b4871d0796090c12281d918c2076c04880170f3210cc1cf802b035205fc3e985670b96159417b83ff08060cc441d8ccd1055210e121840b108533de2b7817e99eb0a3c6724cf3892a0f9a5f1c3b117c533c63ad87cf0ee133be01580210e3133b6222830098fb03f463e4721842e1f4a38ec71d03261c82675c09910ef090c1228ca303c2111c43b4ce9829202023f9c05700b21f4c3e7882a8e431c843f98ce787560edc41b45498b2215223f9c71d0e421fca66fc39b0849331e663860e975f0efc5d74cd389e210922a9c243048a02a40f040ff81b2125c2a980fe991310bc2c181c0975f11941cf842490a30efc2788464904f0b3c17447f399a62ebc4288827005e1fcc39a4baf99be2ebc6444ce580760142671c4910d91338601580f70a75337e41b873107920914010828f007606042b685690a7a14b402883e701e2337624586490426201a233c39f08cd336602b853299af03c43c64cbb801a00540674c89805e06042b685ab04a20a243a44baf805e0a1c65d4af9802a063a425c243048a20fc5c487ec9087018c0d448039992158a3fcc39b031d1f6616582bd0fb11fce5d785f08fb30a3c01d856716f62be430447cf84861cf620a806f03511c8638e8cd30486091439e839507460e5c1cc83bd07860f040c78037002600540d481e10e42336414187cf10ae224c40188970fd20f2401083ff02fa159c5bd856504d210fc182830110ed1f3e1418243048a07840d487d90fe61ff43e787ff079200841ff817d0ace2dec2b2826908721fe23ecc243048a07840b685190fb20c54180884b1086123c644484b887621444388021060e02840c087e78fae0bd23ecc84b10fa10ec141824303520f2466d8b7b0aca335c30487e7059e0ff415a87d899b7159c4234cd78792335a66cc71d0e7a09141ca818f001a095a66bcb7b0aca182420183ff059e0ad443247218ea21d3439a87490e421c941ff83c9087615942b3817a99ab0ffc2b24c89851a0f241f3860f187b15bc423c02102fd210e42887f310ae008421d848f08b632240bf47f587360ad239ec73d0e391ef62e885b48f030eac61e817e8edb0e9c247862e8e83025c3de40798ace15b4293854f00f2030239eccd302da090c0b182450a32097412a800d001e004400d80350066063c1cd839d078e0fb40d48781056a0adc1678331062a0424180873d0ef21d543ba876d0e2a03e4183866a8e7b14640b683150602090c12281e10fea1cf43d787190f221e4c3d283ab0076015c0508c348e7b0c0439e872100ee210a39ec28300ae05e442185670e821cf45bd830704c51fd6428879d0fe6211c1d58097087e05f417b87d78ba6) (q (ReplayFast.packedGroup 6 0x2e8601588bc97230a1c6084b878db60c6c36f46978132326a1a5c34b0d2d2db600082509683206c2db856c967f051c0664b35805602fa592c031019d284e29f85b89403008401c853a8ca319445a086548ca30c64193865093f70e9466a445b8872116a4fcc017019127de22385628b9313d423643798b920b421b9c37306f20ba24e7c32107cd26a61d58bb492bb111c4a4c0a903bd250601f83cf04cd22f621c88bd172124fe37883210dd514be2e8852e92630f041bd48c9888e077a460c0a9019d22f6606845c8bb7111c23645a7865a176c2d348b39166093245dcb6d086122ce5f0859c912f02ac17f469b88120ac21b0c52106c231d21a5c69b06961a5243bc4cb025208aa421c38704a1179e02485e68fcf0a441d48cf28ba70e9c65745738a9e174c05f832105e9152e1ea827c8727030417b85cb0a9504be01a812f118610e41298255006a0ed400d81810ad6184414e845b117e123c45e412f8726006c3f38573076a10e404c812f0af616bc2b3856b0b96184417a845b064224aa2b9c01b171e0ed421c809910850e4e2b9893b0726026412982550506006c007829912320f2443b856702fd21de4988919060e2dec2e5826305e60b3c151886912451e46096879090d3102415a457384a632a21c9c25304aa0a7400d85730725209620f84548ae710e404c83b50ae624e460285670ada15ac2e5854f0c220bdc5c8862708ba0cc40958bc7126515ce1da8439013215cc412893502fe210e2b3856d0ad6172c2a7861105ee2e445e5845c904b04bc3f3cb91170e15ac2d747dd882a0ada2b9c3b510490e4e1298255127a24ec1d280990506006c008800f0532246449883c9060e10741318579059e23241c98c050aea159c07d85cb11de0bd421f860911b50e4e219839f05ea0ad42e8892307fa0e4a20ec5b906a315bc6024253806600d41e183c104a60ef4026409f87220aa202ac09f00aa149a199c36302460da210fc36306d201e60918346809b0e641cb83a3072a006c008800f001a0bb43ee804d066601e44a8895308722e842b3856b16f22dec2e586110c3225141a8894b07fa15941e4894904fe0c1420e8941043e24fc2fa8b8d042a078210fc3990022087c5c681e086a30adc15a8331059e0bc440d830504fe252203cc3a300f20d4450b441d887202843f3884686a310e40be856b0c22116c2478a0c80f30e641cb83a3072a0d440be856716f601e41628a07056a0b4c167881b13fd01e60be8567087201e4162841d05da27dc13f8b8d03b901e621c817d0ace172c5bd82b7056a0cc416782f705e2001c182827f00f215cc14b89f88ae70b3403d89fb0d120d74175435187462e742e5839706a2273c31982c506620adc503435187460e5c1a8441d879210742b24351887205f42b5861108b6123c4e485cb0c660b1419882b714010cce1cc83971182230c44d8439180a159c2b58b790b96184430c88b9066622d43198331056e0b1445d433383be085410f87bb116501361cb83a3072a006c007800d009a0d4421c8099108622bc2b982f505ee0c14198827f056e228c45283c907fa0ccc1c988ab0c222e1c22e8b91099e2f32421c573104a10e404c82f5060a09fc48b8307125d209621c8099180a159c2b6856b0b96153c30882f7172211746578627066204ac267836712550d4621c8099072e0e8c1a881810ace15b42b585cb0a9e184417b862d17221174198812b025e133c15b8367166a0b1458e481b87920a3c5d24351887202640c085670ada15ac2e5854f0c220bdc3168b9108ba0cc409584cf06a20d9c4d1480b8796318a2b9ccf70ba901361cc83a30036004402688b10ae6258c3a080f913511fae1e4828f07cd15ce04c8ccf12ea07740f181ed12ba0f2c01c81890ae605f2026c0990746006c3f5804d12791fae00d8099180a15b42a7807b01810136026817c8c1307b40ee4079851e1822026c56d0a9e02fc02680788fbb0e641cb839500360044007800d0fd61f7459c80990746006c21c8b37101616bc17b856d0ad60cc42a7861117221174313812b099e0d9c599480b999217523f5ca13142a22fc4a787eb060a09fc4fe830714151fae50587eb04fe1b6c14689fc8fd710e41768b8d180a159c2e582f5014207744e647dd8fba09fc182881b0fd624e44058b3e903726c4456880b81f2202a3f5c099103603e43f5481b813215d62ba8c049017026421c82f50baa133405f47dd8fba2c5c48a80f90af51f7604c83070fba0a343f5c93b08720bd43ebc7d70b5d1f7618382ed0db60c44072865f01f224e449d88ad058a1f742b685ae8fbb0c1c18783110a2e05ac07287dd056a197c50180f9123d1f762e985b7059e0b7c1328263056e001c1c7833105f11f462438b248f430e5c1ca82d304fa1d5600982b48b1f009c01088a0836702840e887550301000e001838b02f6159c5bc858b0365000e0e680030b1e15ac0bc457d8056085c04b81a10afa2de42c7856703a20e2c0c0419d833a1d7a2b9c5730ad1102e2058cd28eb711140e5c33717e906ce0e681cb072200240d0419d805e0edc0c08567038e1d6c67882bd035e1e12047c08f033a06ca3aac58b0acd06ce0db8768833b023c0db875502021d7c0ce875b19e206cc3c9c2bd0f09067604b819c8a6f14dc2cc419d8e3a090c12286a50d6206741db802f030a) (ReplayFast.packedGroup 6 0x1c3c3f6803d100e1e640e4809b102e06ac0db81b90fa61da441d819f076230142b385650796065c41b409b8fda02844178245038a1454121850f045e085c11986570fa61ab439e81af183e321c27d403d83ca05e42b385710b1600f40e780070232026c0c4815b0ab60f342cf86050432092a01ec38f097210f40c485070bfa181401e85990b0a156c125821b037d1e6604787f30fda1e6404b85338a661c723c6c57b01e21e3422647ed848609143f6884b1942040463081db105e009c3cc84330af603c466e844c8a6714cc39847218e42205a6dacd3109f536ce02b85269b630c1c64e45c7876a171c6904daf8066020261dc3ab108e30ec3f54dad82ee04226d5c47b061d36a61ea82789b4f01a415a4da581ca368e0b98108868b13146c583449b3f13141d082ab0689110e2218445196530b60948c2d17fa367a6d0c1291b3f132c1144d9d877e10926cdc3c304a9362e1df8d8a862f05ac18b4d9982ce0d1a616c1291859365e1b6836b0dfd365667b885a898b131426383a08f7b1ef41324d838766360a4fcc00f13f1364e20f883c9b230dc41b586ee9b1f32e439b4d7d9afa36026c6c56f0bc1362e20483a088070dc41b6805d08060aa26c4c47b0951361e43a8cf70f690e361c683e69b0b266c1284d8384a2266c6c0c36d06de10e41784d7f86de0dac07c832d1aea35f62e585d89af717742da4d7981f20cb265cc37106de32e26bbc5dd065935d61b6836f01320bca6b9cb7b193935c601d826480b72de402d81a10232149a6b7cc3d0b7135b62308463085135ae122847d0a391f7603787dc9ad301246b44b4b9696063a6b4c3df04f9322e61f81da889b0ed46454449889a112428e480f8886110428e44c9978a132420a822a901b203c40681709acf11e423b83a09a63108469842ad855a0b7a6b2c51f09f1358e40a86c89ac311ec18a4d5f80660ef412d4d5d87b614726adc47307ed349e1cb839f1a4d35662ff81509aaf0f0412d4d558a460e12693c4bf1a4d354e1068b528b0707042c1866c8b0f0b442c381c08b130dc42c481c098ef31dc0454d51888a0bf26a7c39d07ed353601a82569a9710441584d49832208026a3c3f107d62f522c3c5970b0d030e1db8696817b030c00280bc8a6700e429981789a5f026404b8a5099ff0b545a44ba1876a2e823d2c3ad0f490f6620783d899ef05246974981841226023dfc0230f7d307e2608c1e9907121c67f4c6f881a33da45dc23d18dd0de61b883788ae702642b9437f91760dfa578c2d9190510ae57889a3057e2c7218dc65106361c021e8c3d1085535161368c5e974f2e9c2174335866a09321ecc3d90855350e1eb82d9085535064518287115934fe09388688c7b00fc31e4d3d8f122f0e1db802f178534ee1d583b1076e2bea69cc4390876234a69bc43b08b934be0188d289a4310e422e464781be043a228c4511a5d0c7e1d88180863b0c7418f46438c86191a17fc0af05fd190e10586428cdb0f94218431f8cbe0c7c37043258a2e0f5c68a8d2086470c8c192866c8bef17dc1264bb98512263a37ec37f1772092a18dc6fd063619ba5e8c3cb0f012f3e2168683979e092a323c683040a191a575c23f17a11aae0b2816b00e2037a2fcc40d05aa0ac2059c6ab016617e416682c915d534d601f818895072a0454582bd150534ce20284249a63108c1d04d2f816a0c0a680c35b09f109de01f8d00809709dc025432581e20c8c19283290dbd34b6138804a999700346654d0d8a26145c6864643840e190a695c2bb0592266255dcabb12e20b2c54b4d298156032a693c46b09f127ce15f89f29a4b007400f894c99c30ec4670431f86421b6a18ec31d063e0ca437e431d863a19ba691c40f035134861eb827894530f2c5144985930a0f5c14f4d1f87722b1268ec40d0569346e030805f02e10c961928700979b0a544544acd873a0e7c21545938b2608da562c3d107ed10a62148bcc92fb2b344be8ac49a332acc54982cb12d9345e01880ca9a2b0c4c18780ed04f9344e07583149a23021c0b84d0f859a260a686c34702ca0c5a60fc35f183d342e07782009303035c0f545358a6a14aa483c981120d34261e487809a0f2d344b98967057a25aa682c939123e0b144564d03886e1592680c3cf04d533fe07781fe99fb24e457d82891629273e4e785788bcb2c9c4d782bf15f5088605882208b3717942cd4cfb95c624bc48b828512192b8e67d8ae3051a2bd267dc28905262c3218ec31d0cd5244e094822c920f24b44898906844308840ef4323864a0c8a67cc2c505a125e6147829515c525de4bc82bd12ed25f615f897c95ff2bfc59582bf136533de16a8bd299e710ec04b81d0836710fc0d94575804e15d207fc32101fd0ae620682b8833b04040ce4791804e1e423a0c02b0e8132661e88c9899e300ac0c04b9187522e423f3c3cb0fcd0c9619383248b1f00bc2c74c5382ea314a675c17717ad1efe1d987be99ab0cdc15b4cd3814a034262fc48718bd11ce1e883d30a3907ae23981ea999f005c0088145010132ce0918342995f011c13d4c9b82ca057c0a84c99880a0ee41d04c8387ae09f261ac04302e1000e38e88110fc61ff410b81e5000506760ce8768981b30fc0ef4be1882a01bc1af82b6979b109c1d04bcb96c20df25e3c06d067a0ada5d8c50d0a2613e25d2c51f0951)))) (q (q (ReplayFast.packedGroup 6 0x2744e28a6711a2299460b8a690177123c61d409d853a14dc026809d139a22d4051c9c90146106c4e340a38a6e00ec00e804d059a272c3ca82ed066e1f744dd805707fe336c6b7852700b6327406e80a30ab9027614e82830a6e097c16282cd182e00d404e8a7b11ae29e453983ad080229b4055825d0732181204ec035182e0a74141853706f60e8c1cb83990396115405d88d914ea29f421c83070076009c1628c050ace2dec2e5805504ca0bd404e837888ab0a741418537058a0f24318845514ee23542a4843900de336c4fd8a3688ab100446d841b9ade36c2200c3070792123c21c8401000e09a42da85b10c2217ec20d84548c63234c61d8a71091e29aa29bc04d058a18ec14185370532233c4e18a5d182e298c24788470ad615a4308852d083e18c231dc5fd0af635344e145fd9a9a27122bdc7a105a6096c006800f0fea09f229bc29d05322982200c439075a0c1c24782f50b96187c41240bb96d229ba03ac0f90132009401d828d060e10041c782690b72133400580750175100607c8099004a0c1c17a84010ba90bde03d80bc809b0134008825d077a0e5c12b80170a6e0b1417b85498bfa29d217bc04d0a6e024407c8574809b0bdc02682830a6e0a7414c854914ea29bc2adc0f9013215d22a4c0250a9229ac33a8a5c8a9303e42a44401899a01ec05d404d8a6e02dc20c8073194a09546cd8257009a29ac53780f90af50bde20082f70a6e0b1416683010ce62e6c18280f90ab63294533857b852e15222adc29d0532156c533440185ee14dc1668a730af629b418083050c7616bc2b586110802061453c457b81f215ec31d8a7b060e366c14c8a5e8ceb211c04c803b0ace01dc293467394ca2e6c539460586020c142ad8b9b0c09156e2ad8a5a8c7729ec6cd829d053229e4302ca5f0ab735bc64e42f78a6e0e7c1cc825d04aa003c17b82c50ab617f614c8a5d14ca0ad46b78565859e206a2adc29d14e90bde1cc825d001e09541cf84330a6e0b14166855b05060a7414c8a7914ce298466a82b5056e00ec53782cf0662026418387bd05ed156e29b80f9073209541418549804a211c2b6854f0a7a01ec0288007017514de16282cd09720a0c46b88d1053a0a6446c88cf11aa0f2429b83c316ce003c008850711a60264183854908660e7c17a82b50b9a0b3c2d882628a930b3446b83b1058a234428388d301321e442e488ca8a6f0ec446d8c05091e15ac308841f08bd141e2228b9a8973095412b839711ae2344007825319aa234a200c02b091e174c14b838f0f0109260bb80e3041a043a044cc1d0111071e06b8549130106d603d863a83672dfc0df4187872e0e7c23640db830e207c20081b3007a036c0c2c3bd1951036e25c88810ab60b3443c85690a5a0ec40c3881f036600f438e816d0486143c0b182450a3221f41e580db0482052c0c285510f8e358a0c2c48b09520f9c1e1828304a9036e28387df00ae009c25c8881036a156c0c3881f038e0b3443c871d0ace1c441228519047e13d45d286730d920614103852700b6092406d85368ab712e460288808a0f061c0d5881e8973061c2834401836e1de20e3c24307fe0ff43ef873d10b906d60da807b0ef106d60c381b7103d061e0d9803d02c605a411781c70f52061c20081b5025a32ac3bc44019956053a0dac1b5045e1454287816308020e1427f867d08322eda200c1b5030e08bc0d9803d048632ac2788779110206f439e82c510b906d60c381c70f5208bc0d9803d0486058c0b48cab0801061e0e387a904860914442802b076a156c0c085670ad615bc30881b51102134c3d286b30d5a21b465187fb012e10ec10b8186836b156c0da84b88ab708bc0d9803d0a2a143c27d83c1168e1454117850f09f6133c0e387a9110a06cc01e824302c605a43bc814f025a19d45d0886d19461fec5b982170fbd12e60e387a9045e090c0b1816908031f243bc41c7836600f460b81c6830f061c3ef41c7910a08bc0d9803d0a2a143c498888109f6134c36541b58366315c01e41b3880222040dc81c709721fec01783b70802220440f81b50aca156c0c085670b162de402b8217034206cc2fa839110da21740e88445066e16160488302836b161425c87fb103e100444081c7077e00bc1db8779036a1f7c10b81b310da1114236458589721fec40f81c7005e0edc2008881049e133c27885650ef2023c0da81810fbe15ac10b8595036608dc436812b01562d122b2c2c910f1071e0e388848ab706bc3ef4533877210920e3c4011102071c0dd8778838f12e43fd802f076e2e3c2b382bf10ba1f3c0e387de8a0f06e440f44b9994621b43f48885087200bc1db816d048605bc0b18169048a31840ec87a901221a9464f878d1019100620082cb057a0b1c3bc885d10f210f6018806519d11006165824f011d0f361cf830287270dcc407437786ee31020f0cc3f03c108661cc842483d302643c8838b0725079e1ca839d08d9073e23e84b08393102415b41c587d60fc41d0419f87360e5c1fb409b88fa07f201ec71d0e1e090c12287ed007a1a840f281e903ce0614403819719ce1cc40bd8021049a31ac2b3859f0b32056c2fe840100b500f63f6809b0ed2009c01e409b835a06dc390403d8fda090c01e82170fa61cf40d781ad105620ec1628768807b00f440b81b70ed21fcc299403d8e3a) (q (ReplayFast.packedGroup 6 0x21f648e89050592229243ccd67095921b61b983ef04f91b0e2918d888ce30524066465b8ce208cc32d43198d8e0c64361486987da0e82432c43913f521761ce846a909700846398bdd054b0084152483b801a316a2edc3bb0bb508261048ce4845b08b41204837804e1132417c3b51a6d20ae01c8712817f02fc0748310904b107c217481f88f612b2028c8470042159c2b685690ae214f4296880b03c60142339c3550ce501461f38cd700a1205e06f8108901f0eec23643ef808e30d21f4c3ef07d20e82406c07b18cd201e09484cb18f62ff4114480395960b0456a410782e6041c0a743dd86e60f723fdc08500311fd603f807d01d502fe1878c5f08fe0772000c001000e02fa3f9c4c109f519b628b850d095515261a98548811b013c046866c8fe308fc0ab47ed806a3242389c01f0e250f5e1eb8d5c80930b141658a22804b012401247df804e2e3a3e9c0651b5d15ee14c857a8f970214696432784160c9c2fb47c98a4230da3e3c59f048d1ef620c87788f7703946b047a988620f8c0cc47a586aa2fba3d0c06517511e6628b850d095108b60d5822c8f2334e446d843f125118f61e7863c83d31b2c11a867a825b04b40f4478d876609423bcc07303791da60c181c08e6311f40ff472196aa25ba388caf7130e0b0c574470f95fe267457682c5131519fe118824a8a6b14d4028456187522e441e485608ceb172c30f8d208ce701ec5e5463b88fa31e2318c47d03f51856090822485f30dbc1b682f88a6f0ec41fe88028a5714dc295460f9642183c57282c5130510ae215861515ca0b0c4c1460f857a183a30ac2bb05922652307c2cb132918165dd82508c03144428484ac8bfb0f3c69a45fb895616de28884fa8b230394188458582ee35522c0caf712120a3c56f455d919218dc05880d28a93107c5d3453982e631c229bc2350cfd14ae3e5867e89af13b4270851c89730b4c434448d8472303a216c2cb057e2192202c405080e14721efcd1b1a210de628f84b08677111418142ef8a2e143425842e3888a362a079c07d13f1024e07980931669054e10b81530341094e2788d9c843b18dc5cf41eb84ae094c12a41c781ca046623d831281af135c30a842c809b121c685400b86a2183c02682cb119a0074005828314a630142b6853d01ae295c14d81970231035e165804d14a6002c1628a4f07c60a7c65f82d3146a035c10181991812009460340d7980a159c5bc87bb0ada14f42b883b1009a0b2c466801d00160a0c3f78a45032228641e5803918c60f9c02880d703d612340e38591043a180208cca4d148a028e07e8ce480af00e4662402587be06445cf818e80170b2c02682cd14aa002c1c182ea8017013416582c5149e0094034806d002600f43f882cd14aa05c40058a4d05a62bc401f827d061a0e6c158833b0a3a0e04171400b809a0b2c2958a19119a0b14527802500da01a401e87f102e20354529806f146a005c05182cd14aa097c02b848f14b2141c52883070015015e01c801d07fe0e943f5860716f6016c1bc881a807f0b4c657400b8596013414b8039003a015c1d287ef149a32742dc8b7b0b0214e429f800b0c0e1eec4058ce50232071c3f5402585ce0b2c02682c5149e0b3452a80a30a56286425c8a3500ae0f2c16782d3149a00fc177833719aa0e7c5fa89c1004a14dc2dc8585001514de135830505f90bbe02682cb0a5628641628a4f05a6293401f82cf059a295405184b9146a015c1e58a51004e30142b38b7b0a4e27ec177826a897312e420a8bc701b914ae02682cb058a293c1338a4d0306028c4668c050ada16dc16285871035028e165804d14ae028c0c98a188973104419d82b684cf0b4c6b440a3809a0b2c1628a4f01460b5c17340a3809a0b2c1668a55058a293c0518a35082a1f745e3833b01bb1cf40d5822881470b2c02682cd14aa028c4e0802501ba293417382cf00ae0b1452784b9007e0f3c29585b104ce23341468a5289730b5469783371a5e024401e87f105d60e0422ac4490605106e6bb85b481bb01341658a57007a1fc41668a55058a293c169854b0026011c159833d02e20e0c17240a38596013452b82c5149e028c50c841b08aa037452682d30a96004c159441d80d20b5c15940dd809a0b2c20d8a19059a0b2c0268a55007a1fc452982c5149e0e0422a85f901ba294418382e7007e0f3c167841c88ab013416582cd14aa294c1628a4f066e0d7452882e705a6293418380cd01e2233400e828d0af2284c672441b859601341668a55058a293c50c841b066e294417282cf05a629341e7803f08aa107620e826a88ab0c1c529441b859601341668a55058a293c3ee8363146a0ffc20d845509d20b8c52c82cf05a60eb452683cf007e12e45288ccd039512e652684390971115620d804d05960b1452787dd146a0ffc1668a5506ca052c1b185f9007a1fc406e8a5108aa147426e8d4b14b20b3c16983ad087229341e7803f0973294c2fd83070b6209aa22ac4190a220f4c27d83bb07ed106e16682cb009a29541b2814b06c6106428f841b0a22126c27d441b859601341628a4f059a29543f8803d0bf20d8c28f8d470a39037622481ca81470b2c026819314ad027619d8d4a809b02746a6804d013a028c65289cc8147027416282cd09720b14026809d0bfa14dc6a680a2813b14dc02682c5053a) (ReplayFast.packedGroup 6 0xb6c1698a4c9a371b2468ac64f064e1b1a685c4191a15344620c82030669342e0da867a98c33184237844f189133f633d834f0d8933a60b98cdc99bf142c66f4ce595ee26ac15f8b2299bf144428b837698d331a42284cdd82ae2fac4a44c6990ee18da35dc67718d21aea044c07b0111336e28885170a320dda4e6c409139919ce33986c699af0f5c1d04cd3857e0b2c5934bb398662eca1efc145027a0f7a25ac4b5121a0b3445047558eaa041a1a3c4c5068d18f621f863c890b0aac24246a98d92081c3544cc58d92081c3524cbf85560d92527cbd509f5262e1b9817110da020c00c4943890a308a2cdc59b02351d5603f807d149d1a8e033898a8b031b2410386a284f7245c4a182cd0596160213cc27904f60e6c3aa4983930632fc4568291114132fe1498297130d32be5608aab91ce2aac54949f388f227ca653cbc50455327e16b817098cf10345e2404b81da012a57fc2cb12112ae602f8afe95570a2454e404b810a012a43ec87d11392a66370820b0cbd2a46034817092e7319c4b982c905962ae24b9c973058e25ba533cc4910ee352a32ac6c904161952115ca6715220b1c1154a6795322ae415d8aaa8f9f1f3c5334c2f9962345a54ac07f00fa30ba548ca9505822a42645c8d10101319e54c8a95059a259a5e6c44905f92b066338bcd11bd27ee4fd8ac0810f021c0524903852e240a642cabf053d31ce18682de98e30f5416f4a3586f6043218cc3190d9127ce23d827e882712140fd43e987d2103e20784131101117e2d4848f1469116622f838b08b125d64f9897498cb128424d8c6498cf0a4c14288e098cb129c1c9880e98c7222c0ef447588ea09fa62dc4cb03563682371cc850d7508d637182350d11307e2028532981f1084607447588ea0f5a604c16518112d5628c850f0951244e28b8912911702b444549ef814a033a4b5c5230a4211a20e7c523039d254628c850f09551c865aa8721183e0aec4b5494b9296254416282cb13dd315e20682b098ab107c3814b9b99aa0e7c5cd4c41881a0ada61fc51f095529ae5668392881b10345354b87970e197a0c3c1871b3930de10586c8986b0e5466f48138ec60b2c4094c1f96aa259a550cc1f152e0a145504a618846298260fc28b05222a3a4a3c02f128d307628f84fc982334f454b848f1535303e2118ad2928f009c0158946981b144428484a897971f746d0873c81d30c5418780e90a0d2b4e28f8ad288cb11946538bca84330e7c10c4c0982be053a051c28d014518fe0b0863e88030a2c2004543805a150a263c427098d2fee19b8397056e005c1cc830287bb060c1ee4401874e1002096c02b0259075e0b98d58824b04940eb41fd81ce07f25eecc3312f12f361468a8e979711fc1874bb99a7a2a4a553c655040a1aa2115c2bd154d075e0eb822a911702c40b8422981b608a401e477d8efa0b1c16487848efb222c165877c90fb237c16588ec8e5b0b0c43e422985261cb20ebc1a503ae08a2490c0eb0625229649088a5057a22ba490c2cb057e2482035c06b03512e1623d837886ef0ddc28e4ad39ace2b4c26d851c80db01b41594b7f8726313a5b9c51309fd2da647e828b11e50f7638e83dc844f08ac0928a19044d2d4601888ca957f011c07282808c530e54314497792ee0b1455f47f386ca1fcc1b44a8b951625941658a80940b12140fe489b913628125a5c0351aad2c86242820095ff019416f4af98a2e14342564aed8a3205b418a49138a22244a572ca9911da0a245514ad39ace12a2489c4170909132e2658912958f11e40c74a8d8726319210ecc07043a2e3253dc37304fd12261c9846b072a1222272c4e50982352c0594a7987ba233a539caf903b913be27284ee9287250c6a08295177129c628f88cc928725fc4c3828f114102fe5d180be86ef0ddc24183a089470e6c251489b9286226c07d88a894df1f7405944ef89de1472502c943113927ce4b6848f12e125464f98a049297251c4a882bd129529b61eb827c890b121424083a094d7104428e4a6786ee2fea251c39f0911127624e84a30a39299614b828b11450c36023830c94bf237454082931509124652f849115b2124c568449189221254569497982e6053a48bccfd12f22434143891694c3359c2554983934a2f344c14a5f951a2a242478a84916b060c38e88b503ea10141d04a5d8a2214242554a5b828a04f40b841d783ae0e8252acd67094d294e273839294a30b7c1744a4f81be2eca526c071003128de6bd832a946b17741954a2388f6345250cc8b503b9284e256847703b90c361868c5493f723e41448ac6939b01b415b49cb877216324e4c24501c605c24e3c17716a1131e15584c71b320b7a4e2c52106b60e124e1c2d3180d168e1d98c108a87168c2a1878c9383005c06749bb9196267609b8170931701ac0b84981856a0acc2088342923b11ec25848d99a9e11921f7c3b102f50dce1b983ee87af0dcc1eb48d786e6322a1efc37307bd10161b9840488ab0dcc22a453986e614e226bc37309ad07861b981e085ff0dcc17f48d586e63032469c3731ab523461b98d1a88930dcc22448cf86e62d2a466c3731ad5232e1b98cd288e70dcc23948b586e630fa442c37318e102be1b980ae8a070dcc281449f86e6127a253c373094d22061b98b84814b0dcc052451d86e614720b8c37302e1))) (q (ReplayFast.packedGroup 6 0x5ac0bd856716f607fc4a0802b161e22f458341ff9416283450789bd10ca28220b5c8c5146628b44db80211179049611f8501028a052403e807f102d019e11f8413024a14040338145029201f403f8085102e050e1b08d1a80cf08fc209812500ce021628f83eb07e2293a033c23f0826049428081bd17c2144c1b0806702c20ba43808adc80cf08fc20981bd0286019c1b081250a022f84174808502d6330c2db8add191a2edc3074143847e104c092850115ba08fc20981250a0206f45f0851306c21e92092c23f190a104c092854716ae1fc462383f5032e064c0ff8b5b117631446074125847e104c2a381bd190a0fd41dd835f08d6314422388bb0fba32b464283bb0a8e08fc1f68bd508260d845b383f5077611ac2208c5107da06f40cb8193024a1dc46638143019e2f5c18c860e998f041c3248d06991b18e4174454780e60f8c045854708613216450851f082608fc1dd83eb17aa2b7427f4c7388c20712209c23f06c2104c17545b78a1616da608c07f04b9303e0ab81bd00d606a40b989c0845719241154c0986ae0b9a025c04b05cd2fb66a4821297bf05ac6394b55848a2d541094a8d89e22a325dbcc3306352e9e67d8711051a0a4c56d82c512fd2e5e5c181d68b8b0a8c2a082d18b8a0b422cbc20b11650cd619a859f0a8a165c67c808a96e70d8406647938536152a3b8c1fb088e0e820d0c3ff03411a0e3418430885b10b43c9877088af0ed422b49a7876a0edc54d44d9934e136257ac50d16e5244664a8910934f269c6878af4934f0b2416389a694ab0ee452a883e96d30f5414d8b98945302bc28348d78a3a07bc46b453b804214ea1e7c3cf14522c2a59dc275062928c61498285122924265d48bab18e904ce03d81328e5b1cb4484491994620a2c14b891894632c5c146893a92970e541cc8a729227183c38880f912950f3e1e483cf14611216242891295f704e46a04ae7883e1b2a289c50d0a2613ea548c19702192a0629084fa94cf12bc1bc846c94c3203c26e8880914b0f5c13f48a1999a313a388c8a511411c1639e80b28d9b339469587108d5713c435542078d9a081c3824a19876e2f7a4fcc3c304b121761ca885c939b183c6838c930e1d01b619e806c92fb334c1628ae892ef25dc4be49bb9376261c4d782c7135526ee4dd8afb05922cea4ddc2cd05962bda488c5e7033124361458297122204bc451490596d20a5c1468ac89143243448282c5114102fe62f80be92cb15bc5cb41d983b2286246cc40519ad0d5e0dc8412824b005c09281a886970d5c1a546418c821b2245aca8105922592385c42114a9104e68884128a7313c40c3405187560142209c413078206bc20c88d903f21f0c5d7842109ce305c086846b04ba0e74223800d0a72063c69b45398e1628140af8385063614e419a4543955e25b41648a92839327e469480d30391104e46c88b5077e2ebc21089bb0326150c2238413198a351a4ddc8b511b22ebc0cc84e709b610841df81830e3a05646ad491d8756331c1f348d987ea0bbc6468c0f030e22d60fc80cb87ea12ba043c9f9010e032a355c42109da29821abc35506ad19665a48a6689cb148c48e44898a161222271c4e309c9194601889ba8c3b0eec46c4345877e0d12089c11306f9168623f8bf48a870ee44344539976e1952058c1dd03b602c45f64503939a2a440e44271929211bc071853883f334446cc8c351a1607e4138875512621d5406381af0376302c64289cb0d550d4e0c1871d0a0509c60dd8d0b03f236643aa817304e215fc0aa4271837606bc06280c702e604ec1b1893104322f5c1808d2d077209c2193c7fb05d107e66a385431b32342c0dd81af0d92086420c832702ea322421781830c3a16841a98b5719ba07e21a9c13b06a6082c32d824a86a730e42998198864f1b24328865506a60c9c32c45439a1606ec6048d99043210642a18175091a2b9c0ef833503f319240fc81831911150e68581bb02ae0d2436482830832150c1e083b90ca2304429445439a1606ec0b08d990b1a34cc6b18d0b1b3234cc2c681bb02ae0d240b08c350256106429286c90a8619465d386548a870a0c17487a505be06641368cd1116a194452389d7156a150c5494d999a22366266dc50b19b5366668583611a16106468d8b53198a0cd2138c57f04e11e96174870185360b7a368c6d10d321e943804d8999622d12138c271053d35ee0ee812503b50a0614f82e10501190e03d8642990b05dc1708c85021d34de14e81988e1734dc5cf4641841619021abc3570e1501c608f80709ac7358c1754d438532350c1744d6385322942664c0271991076612181d888af115c0bd470b869e1c2a5b0c4db09ce234a3e5cd6301be1f2a1bacb6106e901ae0aa8beb00d535de1c0840508492f761998bdd06d135ae10c8c35077e362c69982de9ad301f403f8d6382e630cc40b46af8d5e08c433b4d618bce2e34668416182ce05840a74d5d85b60a7a6adcd3f053d350e16f87fb81061fea69fc4051a861472445c42905cd078644581e08d3734fc34d4d59807a036c14982910e91327e5e38c9e9aab336c1894d4f9a7204226a5c2831a5d351e20c83349a83040c0b84d39828604ec0b84d3798d22e3269ac197053d270600789c089af0f4c26b4d2f9a7a00f2696cc350b1a0d1a526c3b508ae0602138c2e904e2) (q (ReplayFast.packedGroup 6 0x155a11bc211095d086e01a8b6284130fcc43441d583aa0e840c681dc83a70c4c18883db04f905ae1d880f9140102be65a8337073e10741818ccf015d015e461805702d5062e61e85ac80af062c507805713ea064c0cb88c31372276c07e884a8317283c02b89f50526230a0b5c05713ea096c50a405780ae0a7465280579186285402b8183004a322207ac28f01fd009650a802512a609a44ed8a0f01fa082425d40e7892a03f43174025942a009426b826913b50096423856b0b2a159c5bc805704d20e640db89ed035a26fc0dd8a17006601cc3dc89db0a1e02040b5812b004a252c0c580e700322ecc0e9865b01ea107c11b821b0abd00960128615042e107c359450f80a6005c0d08215042e077c01244d797060a6450780fd097509a60c8805681ff00ec010853b02fa30ec2b380ff1ae5062607e853a80af26e40c4805712a6096c0ad89f484b70a5469e40579372062402b8a1704120b2c4fa42098af60b145034189879600e4010817f0ace15c40c4856d0a7a2dec4ff84bb051e30ec134820901fd015e4dc83ab141e00840be856d0a7a015c4fa83df09ad015e010817d0ada14f412d805709af34444ed43c1878232a212dc3c10f6e0a0c14b828d04b628544ff800d07aa3254578883f08f6129c60f852305d51156204833719aa17e400b830308aa0e64276858c862f2c1c492828f165901e6686807905be144418b40458772347c1fb84d7186901060c1871d199601040228a5a814f029c265814b06cd12965628c7107ed09ce6238af5094d08a60e3827282df143c0db851b094a14540dd8a8102de090c697852b0451143e28d850f02c605241c2454781561f3228dc16f007a0dd4175416f8ac20a6457680db0a8e1c740c1851b02de00c42bb8d6306360ba43e980650f9515de2878163070a24240a485768ac300c412b45478a8e12942878519032e12a22a3c71d030630640cc44a58a8e15842eb84a51141175e2a389f91ab234ba2e3c14916ed158664780f3175603cc2a3850f05d631d45d44547982e352a289c18d128513261df8b608977230c19189fe891b17fc4bc442f82e610bc108848d021512ae6d1848d81c205cc6b4848c885f08442178b5304720892217c173018e068c323422582423184112440f96b6284a1e8c40f18ca0b641e844179aaa05b41bb43ed85de2b4a1ecc50b03de0762184c1c514b90bee66f830e854b007c2e3402586120f644b1802514c6056e14c8c30804b009450d83d912c6306453e83cb02b629fc1d882fb0ad214b42b6853d0ace2dec12f8a771232236c4e782a487b3056c0058a7e82b70c2446d81bb12c630844028299053a298c0ad8a7c861329641ec8a7d0612009450d88db005e0bec2b6853d14ee0f7e149805687b30bec2b685ab0be2236a17dc2fb12c6009c0bc42fb85f629f460c878914b10c260cb8a4885f7211c46d414380761c4a012c8db032629f440280250286056e423856716f6008401d8c3b06463274238832101b2015430d800b085d01562eb815b00aa0c22012c191032629f44b181bb14fe06b451c83ff108e159c010880514920094531803b0646016c07a855e804b0bec0c980250bce301c1708a77095e0c6a191c3ab051e0bf601d853a85f703c40c98a7d11b60084423856d0a7a33d40a1ca63004a179c1ab8a7f004a050a0fec47d187d050e2f389c3053229a415e8a58824b18dc026409b8136104c09281fd1a32104c04d814303fa0bec0338ab1024a2a4c55980db047e01f416382bd155e2a941af84e9027a05140a48d51083a31bc15982b705a60e4c2648c6313ae2ab41fc8a9d148e10fc2b042fb80ce14a45c282fb024a346217dc07f00fa09ce628846b02b2111449041fd8286026c209812500ce08fc1b081fd00fe01f417e87f5170a09cc19182fb0a32296c6ae82e885f70d846464273988e344c490827305f631446534273803209cc17542fd86c20ba417e851702860d84209831b08c607f42888d670136049403383d9035a105a1ecc2d315420df45c342fd80ce0d841bc831a83fb026c209812512e6026c2098125047e0bf4683414380ce08fc20985b7187e050a08dcbc50379026e2098067047e026c324851f0bf6026c11f864908c2118c0fe839b097e35ec45d851f082613fc1a48aeb06c2046a1bec2d3053d046e553837d0be6178c5ec811b05420f6208dc3df02361a84102864a87bf1a9c102865287b30ba42148b71082d07f604d864900ce118c0ac837881370f3c033823f0a3e11f42558463013613745ea818d08fa2a545ab87308137019c28f847d095611842318413048a08fc27f851d085206641ec84bb03fa026c464801507be06f20fec1f3037a01fc03e81fc879f30dc3274375850634f217ecbe10379049609281ff86ae3082092c12503fe0f0c60841ff824a08fc0ff8157037a0f0c12e800f02c2366c5f082fd06c20ba217ec3c305320b7c2148d23088e22ea0ffcc17024905ee22382711181049611f83610a26140409281bd17c205ac1bd8d4d072e0a64528803506c22d7445d80a91a8505ae11f8513024a06f40b0850117c20d84528823f0a020a6456e4125824a2efc11f8c1118620a0c2808b95029201f403f80730b6e019c1b0812b0532344c5d2831b05fa0ba416781ad0b6e2e941d185010692133c0b581910a520dd432a416b879e) (ReplayFast.packedGroup 6 0x98401e82cb057e0b243a687390e8a09fe204825284e3065c130803d0ea21ca43c4856b0c220b2c15f874d0e72272c26780db09261162130c03d1982036a047c03d011e0744165819c811f00f40e8808f04c206e43a6829301b509860dc8197076e1c5438e82450f0a1ffc3a6877d102628040a581e501e201ec32183f50d01023e0dc803d076e023c5da856d0a9e07440cb881305961d343d980f705ed0746039816f82de023a0d8c4dd09d20f720d0ccdb1241062614b8712817b134c05e415385a62f4a05ec2170179047619b87dc817b164c67940b9823a0d041e68b4e81472de42c5843b02a5025e5ff8ba4812b0f2414583e681270e845ea840509fd020622385c88017009416680010016305c040809316222d9c48a8011161603e42838b0907621a5a049c57b0001002e01280010af6000416680950126020401a83ad16220dec5fd8b09176a10e41668b110ace15ac2e586110c322b240a58b65001618cc5e4882e81270004049857b1229024e000809301460b3400080f90af62c44584833708a215d404b800a814700042ad8092812b15ec58b40938af62c2a040c57b13f901765fd825d001e00445cd403781522d940678949029619643fd8270804b0004012894f0af6263c1d88037007622b201bc57b131e269401b82a11a9a22b414180210302159c5bd82650af2161a01bc305060e26845f9839906f500964d283b1000215ec4c788ad00760a3428d400181460af41628001130e11741d88025129e353460b837b05060a644d289b1073222b44c78021007606244b8831f0ace15c401b8961087622b4010831f0ad618441d8805d01e214ea02ecc130c3225ea01bc0a908de18240f185fd12b500964d280251362366c1418299115a09fc4c740258f0616bc2b6854f012622b431680950abd0006012801b01460af4000803715fa06dc56183b1030215ac30888390a2a186201bc0a3057a117400080250022006c01889f112160ec41fe81810ace15b45bc858b0a9e00dc52b80970102068405c812b035a290402e857d0eea2b0a040ca57042a07442fa843f14822bbc19d81b11b4100de012801b0762028c15e8001002206042b38b79119208542fa81ad1481009605182bd0002117405e8037004a27c201bc0bd01460af4000803715fa117457983b1121600840c0856d0a9e159c5be8b7b01f22cd404c8aef0aae00f40408cb100a60184676833b04c20c1419c8383191603bc1858a7915c228941468578817b0ec405182bd0002242c01081810ada153c22e814913e204ac05e81a181f22bca01bc0a3057a000422e803713e2242c0d0812b029a2b0c5f284d30ada15ac2a78611017a165c22c41a181460af4000803713e2117448585af0ace2de4040805300c629040d082150ada153c5be803d076209841c18c8b15e6116c3168aef012e295c5fe8ca10616317a130c3fd06ca0cc441382a8806f146422e402599621f32000c45d19560ec401b800112760094618828305320bf458b4025995603c407c86710049000601b826102b616bc2b586110ace2dec1d882a709a6186422c838f086e10d400080f906420ca448a85790b12098a000c5af0ada153c00083c705ea1d2c5c043c790a62e0217ac28d0a750a9e0db8ac911fa241413fc0f905f909860ad845d04c222fc22e803704c227f401d828d18fa22ca130c0330b8d00de22e8033006e171c505403799562ce4051802b0b5e159c01b8b2d18622e5414c892d161600ec130852700ba06b452142618122025c1808a7518be077201bc0a309ae0a9c21c8099005616bc29b8567078e172c29382f5006e0c141308b0b053209fa22ec0a305820af457b82c5135600cc1d8845d182e2cf4499856101e22cfc4018be509a615ac3088d2119222cba2b0c0a305820af457b82c513560ec4287815b05fa2c42287c2831861117605182bd05822bdc16289ab0066284412e83c3167a028c160850f076200ac44481810ad6184422e8515886e10d45c0450f81460b1416089ab09a606dc56a40a38a1e14544cc841912fa0ec45548b1f0146366c48f82830532062401d8b02814726640138b29095e06042b6853d15522c7c2498999004e247c05180fd16060a646a6810d0cdd143e28a8999059a2c8c20c897d0a1e15846a68035182e0dec609828305322ca41d18399123e2b2c58184d317ca00ec2b3856b16f618446908b1b1a522fd45f9835d060a209c1324561963e280c48f850f01f2193a287c0f10a2a266420c897d123e15846a6837b05060a641d1850e8ac314544cc841912fa247c50183b101e215846cd8b290b5e15b42a782f68ac303c41418a01032228aa2abc38109d20da228ac51515d20b1c5918b1f15d21464501802d075e155c12885ad0ade1e2457445578526247a28cc1491b1114560198c3104ba0a0c14c83a307862c7c48f8b030076145428c851b81f214ea28ccb291646134420c8a0316ee051c28086ca8a2b14542e38a028a2b2c7c07c850f85fa2c0a26bc7d7171512ee2b785ae88b715ac308856d005610e42b9845a8547145c151448982de19421efc02307bd09f6290827c87b3145c1ec43f38a2e2f7a189c48316750ab612789468107020c15642d1827e05bc4ce42278486089a151c51909110a3e1dd8c6484fb130468042698a4612c40e78ac68267045c151813305a2))))) (q (q (q (ReplayFast.packedGroup 6 0x6f4035813b018e09741ca80b91986066c0cc820318d502e612482a680d7031c629804306ae06f43ee8173016609741cb806a80a31b2c3628ae70699010e0b9804300a202e46a68da50bfe2e5c1ca83728173010c173805105a6037c05c8121130610ac3668291052e1cb2090c04300a202e42c282e705a60f5441f80b281bf010c173805105a602e405980430b0a014405c82e705a6354c2c08d110e4102e60b98d6900fa01fc1828137102d0146021805103ae368c0708d6881070abc4834051808632040b982e7070a143428480c5018e1fec16f805119661f74041810f0912116c24f81bc81073534063858502e60594071810301be331455c8155037225ca028c0c7018a1fec16f8173112e02e404180df02e1010e1ae805101ca010c0e9405186ba05cc17f80510d6a08940908527034604342558197055f0abc1488a30834705cc11280c7029611d45a981a30c8d0abe157828d0516242a157c90315c108960b98225018a031c1f0851d044a353406386b500a20d741b081730c7e043c5a9864701c20e041f38ac1198a0b9c57c84af055e0b7a28ec2251a9a04ec0a480c70d6a01441ae836102e625ac23481e706e614dc31f810f0c8e0b9c28e8187055e2e9a28ec36103ce11a44b5814b02920d7425882ef08ee14740de87dd07e514de1b0821108d1089635a805102e60d7417f85ff044a149e618825704aa366c65281eb072a0dcc4868b09051a249a112c10d0d6a0d842558d1115ce33ea028c6b506c205cc2938149027635340288373186a05b430740518a4e35341b0890708ea18fc1738225186a014441f42258a4e35340a5814906ba183c3ee81bc8347068c112452782e60d7417f84ab0bfe149c54889068957368c070838106ba0d8425583e68a4f095465281eb072a0dcc18b4475818a031c0b983e182060f8423a42ff912e309417f41d3862a16442d08da4808703940b98da308ea0314063813b00861fec1f481d3073a2fd228ecd8b05be0b9a157c5f9055e07141568477095901460c3821900a212bc4e582de87c31fec17342058c9e08143524093897e137c6224003988e0f840018092815f000c05743d180060f4222ac00308a9146e00189ee87db000c1f64273800609ca264c0030991011600180448a33000c351451580062a3217dc00305f5140e0018a5489df000c46b44d780062292253c0031451127e0018afa893b000c5a844758006353a239c00314c111be00188d8810f000c043445d80061c2a22dc0030a0511260018d768877000c69c41e18006078221bc0031a7d10d60018c9e885b000c5e6440d8006319a202c00314b50fa6001898a87cf000c23a43df8006318a147c003051d0f5e0018c40879b000c20643cb8006315a1e3c00314d50dde00183768727000c2774373800629ea19dc00314d90ce6001849c866b000c5294321800621b2182c00306e50c0600183d685ff000c17f42fd8006235217bc00311a50bd600188d0855b000c1c942a78006233a13cc003119509c6001862084c3000c23942458006127a121c003094d07960018880814b000c05241d1800614720b8c00302e1073600183e8833b0c040018acd089102c60588c0282ff003c5ba416f866a09320b6c2d304f105a66688b8d180d036e5b28ce91181030e4fd80c3051a0a1447840c3957a0a4c479408f82d22774047818513d1023e0b489dd011e27ac45c80c3128a3014162856701b627845bd857b13be05ae259881a8187030c4f388b90042023c4f5816913ba05fc2b380db16f62e0c1cb82c113c215ec5e9856513bd030e45c802102d22774061894502fe036c61840c382d2277445c808f13d630142b38b7b058a279406189e081b715a4296856d0a7a159c5bd88b90042023c4f583b102d2277414c89e501b6277a0b4c8b9198227920b1c00316fd053e2fc82d506b60b92080c0030812272c0228d1104a60fac57c870a81b7327467a83210fd5030e2bd805d13be36c44f1408f811e27a445c88470ada16ac1ab8c210be22772047c3c113ba06ec15683b71a22274445c817d0ada14f40c989b507be2792028cc990cd900f626884588007023c2aa80c3000500e601c83cb00a1000e06d803d04ae000a06dc003006a023c0b6816302122d52061c03d1b36000a047c003194a00f61ab803d00060a6414e82830e3a060c0cc80db0006023c38e80c3111e1d240b587ae818733bc38e83cb02fe1e042b3856d16f614f406183210af21cd4415879c818733bc38e83cb0f02123c1d58a010e321d443f487410e49023e60b8b54807b000c14c816d01b60a74141816301e2323c0848211040602dc1bd8c170746023c01e86c8811f1c745008748807b123c3a880ff10ad000e0b78261000600f40dc82cb0e99000e01e808f033a06bc0018d11102232f406d4003811e080c673819d007a090c0b1816903a2208c017817d0ace162c0018101059201cc061888712a22574278814e8187023c101803d048a1924651887101e2073406187ae839b09145ad855311262054219883680071f8c101871d0ffa000c0f28217072207320e8c08f19ce00f40b7871d0052036c3f38291178218320cec03d03a205be0b7819c83a301cc12187790e7a10b20a7c14f0a55023e04781d10e3a090c12282710eca04043af81970ec6079432b86a10466019c356427184e2) (q (ReplayFast.packedGroup 6 0x217a0cac023005a1c6a0a9c28305260a143a5873705a60f540368320827701c41a1815303460d4439d843d0e3600b409d874b032a0a0c1428737074f0b4c5b4806d05ca0e0c182419580e200b409d874b06de0dac2d18d830b4a16a439f8b7b0bba0cdc1958bdb09260b4c395873704ee065438f435180e2008c3df8293074e16946c18b7b01ca11441a887a30e1a1e9a1a8c43d1b29068e03881010346008c14983a7057a360c6c341a382020af43a7415380e2040407883510e9e0af403883b301e2068c1a8873706860dc41b5873b087a0b4c0a9839b157e36b4377435186de0dac1a887be88a3211421e879e83470dc41b7836b050a0cb42ec85dd16f616a40d1444d8202220c215c2bd10bd0f1e057885e868708cc1a1876a874f0dbc1b587bf01f20d4614985a6868708cc3bd8233005e04043c380710e2e1efc2d6856f18350bfe5a08846846708cc16582fe84670d0c1a883c705fe08cc03883a71a9a10ac16687ac885701c417f83c706a208cc1a183a7085611342d7856716f621ec2bd884f06e20dbc3a3803b051a0992226c2cd05fd10ae1668860874f0dbc1b58d4d00ba1e8c65285af10c61cec2b685df074e0f9e247829706550d0e1a883c7046601c41a1885b1b0217542b78d4d0b5e1e8a1a1c351046601c42bd83e706de32940f5887306861cfa1f3c5b90b6a15bc2e88d810b5e35343d34351878e20b417f8071059a20d41a88831066e0f9c22887ee87cf01c417f8c050ad6184420f882e86a336041a885d487c30b4c41483df851a1cca1e3c2c505fd0e9e419805d058a217a13bc37106de09da1c6c2c5059620b21a1cc9d10910bfe080888302020bfc3a7432986de0dac145848f146e32e217fc10105fe20f4194885500e20dc41b7836b051a00ec13285b50bba0cac196848f01f2224466187b48653040417f883d0af6219c3a7810105fe20f41198329052e3294448432980b20404038837106da0dbc1b5825507460ef4448848f065617642ee8b7d0c160e3415442ff846604040148883057e219c19482ff10a90ca60808071050a0ca217fc37105a61d3c14986d2846704041198343107a00a417f88550506040403883298f1a16945bd832886870a0c080807105320a7442a8891074e220a119c28300e20dbc1b583c705320a741a1823307be123c19585d916f632e416282cd07c10f7e1b8836f10a61d2c01d82650b7215bc16282cd07bd08ce1b8836f07ce16d4215823310a510ae1b7836b091e32e41958d7d10910f9e1b7836b0ba217746c0832b091e21ca1a1c84d068621fa1f0c84500ba213a1efc3df108e22221efc05d108e218a1e3c071075a0a0c1b8836f078e0a6c1658733105200ec1328cc90b710f1e1e382cb10710f1e165873300e2211c141836f06d615b42ef8833091e0caa1d3ccb9074e123c1a6cb7b0c0e02521a1c7431ade32e2194c0e50e9d0bfe080829b05fe0b2c44842ff80e200a4080813b055f0b2c441424d859621d2119c26500761d2a112c7d503a7100c41641a396da099209dc36f06d604ea0adcbbb197104ee148845f0f1904061ab81bb00e206bc61081010eba1dac0ad82e70ef6159c5be8d3d08060a143b982d30edd04061ab8c210372040440c88211a7a0a4c397410180e2068c1ab8c210fbe159c2e58b7d035e04046c087e110de100c22a885e82031f7c2b685df0b56159c2e58027035e0d5c1b7836b1b0204ec69e87bf02020a44197848b008a1d2a09dc13b08aa20c2080c7df0ace15ac30880271a7a0afc1488329089a11641c881d306ae1f943ed83b90201074e5bc82331359068e1ab81bb00e2089461081af03461dac013813a834706e412681a303a604c415d8772849b1dfc15f8860844b0d5c0dd807118420b9c16982250efe20d442787df0ace2dec0728746844b06e40d181d302621dac3b781e79a7a0a2438b41a38346074e40c82c90ecd068e1b6836b09aa0d642f7856f02b71f7c3c4876a82771f54416813b171d052e291881e80e301c444c815b034621ac3a981d31082052c42c80e503af25942dc414b8ea6052c038889909720b4c009854b04b622520e9c14b00e2308444c41cd9aea026429741a3829601c444c82bf184221020adc1bb0f15052e0388357113104ee2dd8402817317446ba407180e221043a980b90ace2dec15e886b01ca2164169813b028f0a0c173413b80e221045e180b881cb0dc41b7803b0512099205ccbe30ea501c63a98021076201c43c58b9d183222541b88b7b1036056c42c407180e2061444a40718ea60dc4423856716f6206c16288590af621aa035c88507bd014635882330d95010e1b0806b0086368c0708d6903ae0d7411780508087010c035836102e6031c0a58139070a142417080b904ba0a641cb839919022fcc1a182b100e2080c0724121926e0c8c58940e5849a167430b882502de1bca038c147018e05cc31f8647035601c205cc04300d6052c0b982490272051c1ab80b9053e0c146198cd10332127c03480b28173065c035814b0492051c2c2804306ae33144b9406b82e601ac039807f00fa191c1018c7680d71234021836106ae05cc0de806b0276314c3ee80b90242004c28c80e50206341c30782e10702068c38780cb1925068e23481e7078e07341404121818e010c0b986471866065c06fc305053d02e60b9804306ae) (ReplayFast.packedGroup 6 0x20f400480e702620b8c0a8807106da0dac37f835f18a901c6073825302620be4004807105c6010441a8c9b0c720c4c22082c3105a362c14342f985d20546004807101ce04c4171837106da0b841b08357107a054420f86f685c70b8c170837106da01ec3478357107a0b3420f883506b61a4a171c36b00f619f2129c13100120dbc1b5825305c601ec34f42e386e20dbc170807b0d19094e09880e706e20db41b7825305c60b841ae86f485c70db41b7836b0e0e0d7c38483571b25094e073807104a620d2098c07100120db41b7836b02621b94373807b0d1605461ae812302ea0542098c13100120aa603d868882630dac09886df06da0d7436e413181ce00241b8836b106a04c417182a90db10b8e073883500e200241b8836d02ea054409186d705530b4c0b3c2c3105904c6073883500e20024020837106da04c41b0817502a2059c09186d71ad60a1e166883c8263039c414807119360024020837106da0dac37486d90886048c14383bf077604c2143c3131b3d094e1a48157045e00241668c2681cf01c4073414385f636ac23340b9827a05142da80b910dd039e0ad829d053201042298b4301ce0024129829906de0dac0a185b90bc204f46bc884c82870a7414c853f187a214c0a1887e84a70a7414c874b0e6e32e42dc856f1351039e38d87ab0f3e1ec41d580e701fd056e6cd804080e300240ad825300e20dc41b6836b0dae1b641ae807b0d0d01c6020807103ce0b4c1c6883d04ef14e402042538012056c020807103ce20d416184991059056e00480710082079c0ad882d05a60dc41b6836b0d821afc03d867906ae0d7441e82cd1069079e14c89f880e30104038812b982e20a2038c04100e204ac1dd81cb0b7215bc602883d03ce20b4204858d04a6136c273826105c6362c34d82d50669072e09e8732825701c40958131839620f2095c12b00e220e465c81e7026220b20f3c5b30b7e16e42b7837106da01641548389176904c62048041077e0dbc2c6825309b613cc2738835103204c417582e706c20b541bb868a825701c409581cb907232e42dc856f074a2ed20adc2c502570d5c41e4071982e0102017ccb9027a1d2a004c04100e21d5c0048c170ed500260f3876f00121dfc13b812b0eee0a1c3bd80710eae01041b6836f06d6056c14d87830e2e17c42d285a90b961774319832b0ec2122c5ad8469019a270465d8b8d06c22eda004c0710eae01041438c1302561ddc3bd837106da0dbc1b583b7005e1c5c14982510b4a16a45be85cb0bba18cc17882f306561d841c88009091625741548469019a130c6248be10ee504ae02080710eae0a1c3bd836d06de0dac64880cd003604ac38b83b7052609442d285a916fa17742f581cb06561dfc2458359099e11a2143c77b01e20dbc1b5807d04ef1dec1498716839701c43ab8041088a072c3b982bd08061e1c3ae83bf0815097621f80a105f108ce02083bf0b19089620484c90a65068e14883a91b0a35d20adc3710da60aec169877280e301c438b414d850e04ee0ad8b9082031874299809f880e0792038c0710ed60dbc1b5877b052603e403ec32d0bba16a464b40718082366c14c87170ede05143bd404180e208cc020807d030a1e0c38b88470ada177c080877a80fb01f40208c19006601c412b8299029a068c09d809e83471ec4194879e8277051407c885302763634423414d86e221fc3a182ff109905161b7836b01f20a3420d813c82770dbc1b5848f065d04061b7836b07cd01f60208c1900fa2dec6a68283053204046c7874a8203010403e8b7b1a9a0a641418c19020201c409e88550276214a09ec37106de35c209dc36f06d632e4426848f17ca15b42ef832a823b0a646a6407d8c0e159c0208c19006604040388d4d04ba0a641d1807d013e2f944488855017b123c04a409f8e960ca439b407d8082159c60c8743108e21fa020c041017a01f469e82930202027c43d40c18f5a0b1c3da40bd808208cc080807106da0dac3b5883d106a1344160882d017a159c2f4835902561e842d7879a817b08cc3b58071020220f40208835058220b4268836d06d603041ac812b0f421e6c05e84bb0c4903062f68623017b01c45bd8101107a010441a82c1105a134403e837106da0dac05e882905a61bbc376827d0de502f61b8836f007609ac1c7862680fb1ccc020807d0e8d027e163888280fb0404163874e808301041a18ccb00e204ec419807d0f36040441e837106da0dbc1b585af0ace15b45be854f0bbe1ccc07c862d065a002414b828d107220a45b4882d07fa0aa203fc06500c6089203ec07d0a8e0d0a03ec071020204ec41e8831087236042e5861f00fa186440c407d868604ec03e879b00e220c46c085cf0b7e06ac3ea8403087a20b203ec071027620c46c085d5099a20cc04c862d0e65010609d8071020220f41d6834306da05240a6879b1032134c02088310cea2e2a020c13b00e20d0c0a6881902921e6c080883d0256027c3ea80bd0fde01fc03e813d028a02bc05a882d0032100c02083050b7a1f0441485b104ed027e269837106da00ac60d8ba10ace15b42b5883116fa153c308811d018218644168009013d04ee1a1807102761d0c01181a30f5611341908d830b4621bc2d2833716f62f6c07282d310990c861418289052a21341d3887e8347040444182bd087a))) (q (ReplayFast.packedGroup 6 0x1d0a002c007000a20ca003c005000e00a4034879b028a1cca034c0070b9a16c40048041078630645c18283005d00a62e685b1000a010460b83df0395001e002804106e20db41b78d7505e60bc40038091071e09ac2da85dd00520a0c145806913f20f7a034c0090f3630643d8402986de0dac19680f1005100de405878e805300245928009008232ac3cd400586e20db41b78029050a00dc17982f1000a029a01bc37106de17342e885b10b52098c132838716d900a601b85a516f600a201bc36d06de01dc17982f1000a0e2c12882890e850026038803701ae03bc03480090f5635d403bc5cd0b6200a60728742801301a406b80ef001201c4014837106da0dbc142807705e60bc4053c00707161814132407780e2035c0778285001200a41b8836f0b9a17442d885a91086098a034c0d701de010403b80a700d20e0c08080370f4e21bc0a2873e81af010403b80a700d20e0c080838100e20024169806d013a0c1419d8357049a01a403b82d3014e02741c0838300da0c1419d835700e20024157806900ee0b4c053809d07020e0c036830506760d5c01b80710012035c034807705a6029c04e8381070601b4182833b06ae0a0c03880091afe0b2c3a740ef808201dc05380690706040401b800900e200a43cf884d01de21240d1885282030cdc20e84a681df01c4077800900820eec080835705962152080c36d0dba01a4053807700820dbc1ad833702861b6a077c077014e01a41c180710522054a06bc2cb0f69029e0048071006e029c16487ac814f029c03b807106e2035c077887b11120a440a6884f05a61b4a077c0710592002206bc077008204440bd4077828e01c40048077057e217a03bc07100120afc0388009029e01c41b8835700ee03bc369407780d201dc1ad835700820efc01b87a307060dbc5d78d11089220241f9847b01f6042c335407780d201c4004804106da0dbc15f82cb10ce0efc27886f9175e11ec224406986da0dac37f800900f60024038836b00d20b2c1b8869106de1a7c06b8037005201dc175810106ae09b419b87b510ea21540e6803b0e9d035e17580a786ae05ea034c06902f600dc03481b902ad01a6034807986ae0baa034c2eb06da0dac37f810106be36441418349001201c416982cb006e01c402084530a0a0dac3da88550276035c381403780e2002401b80a7057e0b2c433806906ae0b92034c0a7006e051c020800900e20afc165886709e20ccc1b4815b00d20efc3ac834704ea01e20adc0a71b2d05662e8825c82632dac12e40a7814e00dc038800900820afc165814710ce0d6c10c8562814f029c0218177006e01c40048041190e04c40e38be70a160e143e182bf029f0b2c433414780e2002415f82c910c1029e01b80a7020301c400482bf05960d5c43340a7806e01c400482bf05960b2443388611826217c40e80a701df0a4c39d40a7808213c401b89f70fee0efc1b78d9d18fe1f0c22480a70fb611ec10b86ce81d318d40218cba81cf25ac04084690b0a31d4066408186c22fe40664037806e05ec020840901b60efc01b8081088a2fcc643833f0682336c1bb846f05aa3474699800f18ba104c0e440818082102404080db877e139c2124081808200dc06d82d5010201a420483bf0466136c1bb40db88120efc34d84248103102402083bf1b3a148426d815903a100de02080e704fe010404082d501d20e0415682e10eb600dc08080da81d30dbc1b586fb01020b4c16a80410eb600dc038800901d236ac28585110a2a0b2c16a804106da0dac06d83bb082e0aac37f4081806e01043ad80ef01022d240748dab088221442a881bc81df03bc020807100120b9414d82cb04fe036a077c06d013a01c4004838307020c1419d835716d20b2c06dc00900e200a443a88011106224412e899b196d02061b8836f0dd501a61b7836b0df500de020836f06d62d6c223895d028e01a43ad8037001e036c04082d305c21f4437d408180da0ad45a48397010230e206dc0410eb60dc41b780db171a1b5206dc0410eb60db41b7836b05ae0b4c3e886e50dce0cf41c1835d13920332034c04116b625740a3836d06de036c0348c7b01de053c372406980d2010206dc04116b6257406d800f088e059c5f98487044a056c6c8822580822d6c223895d02ce35145f9417b80e2002416582c91119059e1b6836f06d631ec07782d305c2059a0a3c0e7008201c4127814712ba111c5ad80db001a003c0bd847d044a11b4261851f14e20f3416a82b4844b01041df83bb11220a543a7417b8506111c6368c4f10ba0efc5cc891681b725742238b6501b6230411e842f08d1059e3e8870681df0dc41b6836f171a1bd2034c0ef001e01a40bd8b6481df111c5ad8bf3090e03bc0b382d30629059e172815b856a25ac1e6414f85a61f420a3c283088e2d6c3ad810101062e340b64101901e313c0a7847281cf0024165807181ce01c4141815a81cf01c400480e7106a040441c8167028e20d20a8c04107760a0c1fb84a1093620cc1e68733051a0e841478829088a0b74192414780820a0c143811187761024112858d0942044426d8260820301c40a3883281cf01c4141804101ce20f41df84f11a6620cc0808839028f0a5c399410189e20402073c071028e039c419413186da0dbc03d869c81cf002403883e1071901c6073813106ae) (q (ReplayFast.packedGroup 6 0x276425787c48097137427481d0808f2ff46418ba280830d5c0de402b891e00ac2d787810ad60e3c30885d2806f144423d84d6805f074426283d6805b05b45b482d3001a005407682e500da0e0c1f4402981ee02645598a3d19b23012011cab3155e0b344b640138052111c11d81df002a076c31b8b8d002600b40118984805b06dc223823b03be005c0ed84f50aba13ac27984df119a349c15b80b28027111c27584df0026118c016888b1199004e0168c6d077600bc00981f503de0662017c4f3005206dc0178447044213d45fe80d30476077c00b82b9016500be5c6823b0c6d00b611d8b888053111c11d81df00222d9a011c3f5189d000e209823f0006008c0148107013500a6011800308c6026c0de8173018e00a46b381a70c8d00a6001806708c2118c53340238006118423180230292311c0338a668047000c3aa809a800706441b0800309ba0ce46b682e880071184231836100060ba2002c00500a9007e002855e80330014301401389d6137c0e840038a3e019c11f836115ea000c175826f04e5002608181050911001e37186150469001600c8041000a007c0098009000e001400f829b07aa288c6d44007800e008c441800505a610aa004c0070012008c44182bd014d008e003800904ee21ea004c00700120b1c0dd8882800b0014003884c803f006400f800704b621fa00fc0070e850066003804110660f0c0038005001221340118832800f00b40148007003201041b7836b076e007c3a5802f0e5603ec009848b19e23634197402f803e00b40cb874a805b001c00c802d196e16b42b783a919e100a60028737003f001c00c829301f200ba00cc0050012010400c8cab1051006600c87330032001c0048041003e00dc41c83bb07aa011c0dd83d1107a1f5418f856700522df40a881d2808f004c0204037852e211c014c00701f20dbc1b5856d0bbe0cb200cc00900520102003c0050012010400380190f361e7c014c3c300470a645c14019800e002400c8029006e008c03f87330b8600842b78178806f002409f8ba88053001c00c8009005200dc0238137060a30ca023c007005200245d480378012010402f8061139209c45ad8b5f195601fc41881310fdd00a60148c2f001100a600c8009006201041b8836b0292146c16d80e70ddd008e0f38040803300140958040800f00240038023006200a401b8047001200c405580e90031011e0048041088a2fcc002805f00ca018417a8271061633dc42782bb108900de0bb81751a5100a600480ab006e00a409f8b44806f002405580310ff63642014c009005205942444029801201042228bf3006205c413880f301d5008e003802306ae1ed40148349057a01c2014c02306ae0302011c71b0526008c01483710da600143cf82d30f46344415e87b480531ec438d836f06d604343cb80fd092a198433284e50ccd008e38d8293000a1e7c020837106da0eec1ea829b1522065c3cb80fd0cc6197426282d903ca004a003c0070f4e065438d802305261ec401480fd032e1e5a011c0070e3606543d382910052008c07e8796804701041b6836f0be216942b885cb05e60974048879516b2078c0f6803680270eec02540078082001c1dd8013008e0a4c078800506de0dac64b85a50b52172c2ee832b0916008c424804b87aa070a011c36d06de0bcc1788091086600240208d1700ce3052003c013008e0a4c078800700120db41b78873192e16942e58022808f001c00980f1000a1d2c39b829b000a0024020874b0e6e0f540258b6915e21cec15e874f00d2086404f4013800e00bc14182930e7e1d2c002800900821cdc023801300ca018c64a873b0e462e342018b5b0b8205643934047800a1cdc1ea80090062010403b807d008e2ea203ec3bb0452325203bc3d500820eec004803100962da464a879301d6046416d84a4809700c400a80c9008f011c00a8031026e04fc1f4402f86de0dac03e402986de0dac196836d06de17642ee85cb0b520bc41c58250800f0a44004836d06de0dac003873f192e16942d485cb0bba0bcc196809101e22c92003c291000d008e17980911649001e1d4802303160942002c25f000a001c01480b9010600bc5bd85a500961cfc2f888728097012c05c81950052001c12f8083005e2dec2d28997005221fc3d881450e95012e014800704be0104222829f00122fcc067804b01e60022025c0ab006201dc0258018819f02ac0208c87088a2fcc12f80090f7631742858511090615345a2854708d204dc1a284fe8173001c3998007001220cc0148839051632e42d985bf00fe02e45d5879b0b7214fc01d81888173001c419802910720a2c02080051062111412f800906d60a7c39981450f3600c45f980ab019e320435c40698992136c0f24029808200a422280b900d202be64c809f07360f4c61a80db09b6074204fcc99077620fc04f83a080d301a43a7800700d202ba05cc069000e0d5c3a780af907a03942dc856f0f1100a60348005005101c600487a3015e1eb2034c071057a0b1c1d780050172008c034860501c902e6004873f0e8e02bc39d40a780120f1c43d407781560d4c5d44071800e01a4399813d0b7215bc5f14069800e01a41ef883280d30a241428742805300240dd8874800f01041e18b4700110016004804105da001c00283c3182e2e0c3d582830172) (ReplayFast.packedGroup 6 0x66c05d81bc81ef20343e340f380c632ba077c12f11c903b611d8c428113022412340eb805a13f205ac0b505f900263f680090435039e09382b481c7039c68880e281cf000c56e80e7047e3072073c4bf097a0c22071cadd01c5039628f80850bf5038e0018bbc81b700246d240d98afe0dca00cc3570031014602880c281af0d5c02240d3822e01ec62640c98062022a063c3d5107d03161e9883e804b00944d740c189f6008c27e40b980121d5204fc4b5013d02ae101807318ed027e4558aff1269002600480c7018a027c0818043064e10ea004c09f1a2202ac04f80c5018e010c0b980b9064e002205ccbeb02aa06f409187dd023e06a41cb837b016502ae04f80c5018e02ac3fd80c8813f05cc05c80c1013e10bc11b895d041e0664067c57f054d032602182e88183010c0b980c117ae0c6400240c196a6331205cc0b902e6065c5eb8d5300860fd41f18319000a0dfc35440b980860baa02fc20d00bd02c6019890c810f20ec04340af869e04ca055c105093d02764128c4b0c2601cc5ec8b71037900de01b84a880c70b4c172806d013a0e0c1c083050675011e12586830b320f8c5ec8769033100c62a0854517b2186c0e081830f5100be055802f018e0f3a017c031005e064c10180cd015e308c6008481129100c60178031045e0f8c3414031805e064c0558203006a00c40668063016206bc0d289770fba2d245e582d70252011c63d8cc51846250c4e4850b077605dc3f940b1837a010405c8c35199a017c0584063805e064c05582030062018c611805f0a16144428b848102c636d40f440b9837a010441f406387c606cc0cd81bd008220fc61a8ccd016100be01780b9018e030403183650191018e10180ab015e00bc05c80c100c60664067835705d2035c62d80d303ea316440340d78062003c622839f18a225242db8c2a81a700c40208357006a004400681a518b607d40ea8c59078a30b427482d51759033e06082ea80c7038c0cc818d006a00c4008800f001a2f74234852501922e4c17583570082018c05983c519fe1f3c40340c9806a00c4175835714de0102060c0af018202e605583ce80c70d5c3828040805f02e41018199015e063405580c90a4a06e401a8469078a06ac018800f00c603c40638369016626ec174802f05a612141a58ce30241018e0668c1301660ba416b802f03ee018a064c1b9015e080c0cc80ab006a00c406080cd182608e405980c905a60872064c27b053e2a62060c203138d02e60dc822f015e02ac101823b047e03340718c0b006a00c436386d117de0d244dd84950df902be66280ab840600d40188011001a02bc05c8199013e02ac5f484af031e0bac17481871a8a0df4676821f016502e6057820303260fd41758523017211f431885db095902e6008820307ea0bac291840f07ea0bac1f883eb015e080c05c80c7040902e601a800d019a15fc675858512220d9c2628c5b045a14ac06186ba815f080c00680b907360e5c21084bf015e0f8c1fa82e7084e079412185b7017708bc34140b98a3e02e41bc8c73095902e62888d6707e202be0cc809f05de29c40c740ab84d20662017c2d5005d006e00d858f16ce009c0558021116102ae0108b430156009c24588a90b1e04741da88ad059e228c532834d16dd02ae661858e814f040c0828170813f0e541ce847914cd01fe14b860e80fb2d2420a843480ef124425786c880e306c4314402d8052008c27684f10842108c43c8648805300a401184f709e200b40fc8a99008a016e0cc81830b061b22016c4ed09c213c457c88cc805300a40718c0b05d500a627b84f103f20fd40fe402386ae00a401186ab09e22b740dd86e1055225d2011c35709da138413083b900460fda014c4ed09c20a0c014802d07720bda016c029050600140168c21154100b617584e109ee13c427683011b6a0e0c01684ed09c210da016c30d08fe043c18e40298d5613b427083b904c2008e2788af908b9001600288e6803302bc66684610431001600c80051562008c6af800515620064549802303762acc5dc8289153a0f54014802d057a2a92014ca93003206ec55982c7155d008e0148005030a2ac200cc02306ae001455880230326287c1e08a930f12159c5bd8019153a0a24259894080330f0400c4023800a2ac40c28d1880330f54549896d0a860afc0168aa4800b01f4559802300e20a6454e805b12da00741e4803b074a211c61d83230ace2dec64e847101b200143158019092e0fec681405b804601c414c8a9d007601f45598073035a28f4010884706460ffc2b38b7b00b6327406c801e80e3008c014c2831771008e03e8ab300ee287c423802315261f6415e807e804701f455983e30a522e0c4b68023058a366c5528ab5005201c203fca9d04ce2a9203ec1ff152601dc50f8357108e159c5bd8531154a099c0b58a9c80ef0f8c25b4071956a14a41bd805d00aa0a9455640299562239c2bd8a9d0076106400e852909a613445428aaf03560dec02e8055155a00a4191406580ca2aaa034cbb900aa03e469e88de80cb0a0c64a8ac080c70b440de8139028205c2030c1d104460bf202bc26106020a7a02ac06313a601944ec88b713ae01541d5805700c2366a032c063030a274a031c8b71982275a030c283053a0a644ec89d513ae02ec07f405f872a0e6c289405588a6)))) (q (q (ReplayFast.packedGroup 6 0x2934494407f80c6244a03cc00304fa01ac1178185122612d4150824b0d0a166c34a407785d601ac00186c308f6061448980a101760e4a035c00300d63444042406b8006001c0724069801e2d9a032c35b00f2194a001c06508c2118c001851f0cf601a411782310d6201dc2148c090d7a13fc1a4806b0f921b1403cc5c5011501de46681d1044e06946b3406b82261b1a034c0030cf601ec61440658006130c260867b0d6201942cf855919fa08c408a813480cb19ec33f86b080bf34440de405b847e026a028c007139900b603280828053136c049401980fe1c4200acd110059001e03c802907c600646888357037206bc003860115f203fc63c8523044e11dc23c8d31002a1b8c341401580520d5c00c80071a22052c07f81bb002a3254074810d040a040200ac1ff000e344400c8c7908f211dc69881af0a4606e407f8af90c02089c028400780520d5c0c980151a2220fc06380c503f6001c61a81ff01ae32bc5fc8648800f00a41ab8015037206bc1f18419000e2f3a014c357037201e40d780150032344403b8029000f001c08583610ced00a600c8d11095e016a00cc3571842061c21083bf1a2200641f68079002a13c4273838502be28145fc86490376019a00ac07900be00a400a81dd073a34440348177019d01a6014801503ba2d642278d11089631e43248d11043206e4060405f805200540ee844b073a2d64688807906ae31e441f8198802b017c0c9806900f2017c00a80291a2209a41ab801517461fe40548d11021a005c00881a1014501a602f80291295017e1ab80111aae344402f8199015a0d5c00a8029174634440348caf018e046464a40698152344408680290409017e0548d1106ae0434014864d06ae02a4688810d00d2197a014c35700f2344402f81cf005205dc0d781b91a2231a45c680a2805301e4688805f039e00a41df8c6c8053344403c806b0a4200a2035c0eb1a2201e408f81f30306017c0e7821900d634440dc86c900ee160c11a406b80d606e40dd816081d7344403c89c7023e017c0dc8121043212f429080ea824306e40d78b4b0152077c43b86b501062fd46b0411f9a2201e402f8198805300a41c2405f9a2203fc41f805f018e02fc68880a3879e028a088c363178a04441b240d38cee1adc1a780d2810b16dc0428ba481bf037c140411d82de1af2088c00318a103f60008939162a0a34061c001166d02e6378820b0cd1023e002831b063a0b8401ec16f127e19a2015c11f11e200ac0ff88fe805702e444f802b059a23ea015c11f11e223e4061803d1a9a366c173808f120200ac0908904807b047c4788111053223cc09182e105060e0c05c889f004e030c01e8d09091603f408e4123823e23c447c80b9113e030c01e82eb05d20a0c14c82cf11e60f2460282c50ace23d45bd805d04c60c1c47b4111823e23c414c88f30172227c06181110079048605c889f05a6047205cc11f11e2143c47c80c302422404015808f017202ac46e4121823e32ac478411f818600f465e88f88057030c015803c8187047c14e829b0185047e08f818511e1047e090889f049e030c15f811e824306ec47f824f01860af408fc2e705a623d2061c8f1018634f208ec2c511e9044601383b1030215a429688f9017a240205cc8f9007a32f447881bb017223fc2b4852d0762353414e8299007a23cc24a809481730fbc0bc88ff004e06ec44f409b8172026a050c1b7013d01d60188198807b00f45448d1115ae044408e8075022201cc0504075807a2a246888ad70002047c04788fd022215ec564805d159e01d4568411f822200f45448d1115ae0b3456a411192f600f40558a88807b00f45618ad1198223f201ec03d0406366c03b403d807a0d5c56b403d91fa0a64564803b050600f4670808e807b00f4050c0a11262047c561403d8376080c47e802115ae0ec40be856b0c22044456a81211586305c56c8491007904861638ad4823f25ec08f82c915a9047e4bd8d1100ee13c41df858d057e2b2a088c0a102922b5c3d08000814325ec56b8c050ace2dec00080a1147e044408ec2cb158504462bd8b4911fa2b2456882cf007624141328307059a2b3c02e8ad4814330142b383b1004e0b2c56180350af623f45648ad1007624146d9853b059a03c456a805d159e23040508a4a81831484060408b80f6022a085c4190369041e108810b07ea041a085c4af078628d2083c107095e27e40864107877a096408640638506018c04141059ac20c3c5c68311090605941534101830a008a07fc1cf08fa00c463c40fd98a211a44e282b081f700042f240a3863a0012022c95514420b2c50e40238046259c07d889c8047019c02282bf0596028c01189cb11c603ee149800481470a0c0338b4d00c62b92022c28300ce01140798b4c808b00c454d88df003a0a0c0338023077201140dc81af084a34cc52f8a3b195e0fe44d3817d05d60b9c2b3838308920e0416d8b79014611f44d68a45042a0782033c72100ce0a0c17382d3195d019e4b9835712e61c8420482e7059e0b4c07d853305d6148416a850304c2130c0dc80ff00ce1aba07dc0fb01fa0b244b48971113a2d043c440ff916a2a1a07ec96f153e2adc47481d7103503ee39088df152e0b9c6b782cf05a6206c54740bb85aa0b9a018c019032e0f8c21880310c26022c5ec8073037e) (q (ReplayFast.packedGroup 6 0xd84170801306b6002402a8641017202bc105865280130d841708013000a190405c820b00c90016002800902de03e4334401d85c2080c08e401780260d6c1c183610212035433d86c500f6045c00f4013802602ac00b40138026001c280806b0a4213fc25e846b0786310c014801d0379005e2908013000e310c00b84ff097a1404035846b005206f41e1801d80de02ca00bc521002e2fdc00980071886311c3e4850100d60d846588cab081a23245cf822a802f2fe400b801300d6023a00bc01300d60f3a009c1b90066064400980031aca12fc25e81c50055004e019803f036e14845fb82e10506349c0408203045e084c1c2815d02be004c5ff84f9176209f410084c3097a02d400e8209007a138c14c8025184d004e6938013009a2c841e180b305620ad40108017033900fe5fc80330a42084c076801d070a057c18e81b709b2366c12b8bff176200440308bec80770d8401680cc806708bc0234025804a0b141668b1d079607c40194025804a268c454899f129a26341d282c11a4a02644ca898107960ac4029801707b207c41fc895f0c7a256201cc03b00720d6c3ee803109ea017c5ed8cab05c2018c35a4039807200fc27a84f106be2f8408881bc807300ec02082e905a600e402584f50006010c5f8403f85d20b4c175803109ea13c414f8cab00d200fc622403b807601d2021c1ef017e0a8a020c04109ea05740b2807d09e206f2020cbc702ca0ba416b8405007f32fc174403b807601cc0c880c8807700ec17584e9000600e46288bc709ba0f74156804b09ea010406e81f514e500ee0018c5109ea13c41ad87dd023500e616a85f906b60ba2019c92b145e00e4599402b8006025a013c23f00d500862a88c5101cd00760928b8c8013002446f801d03fe23b200ec00911be007444e8005006600ec4758b6711de123c0db802b09a6115c1c78c310506247200ec03b11d6002446f802116ce0072010c021059a23a2010c03b11d6009c3de800911be30142b4852d076200fc097802111c900fe00488df0786366c27a8299146a0014470809509161194047403b8012061446f40278012237c0d5802b035a22740138011006a015416288e30fba0cc416688e900760174077403b8a0e04b44724027913a00740048b6711bd007600e800911be15ec4708c050ad214b41d888ef017a0012010c05d003b0b1447140098012001c4764009849e237c69e82c705060af447480f311c5000600e802d06ae0004004828301e2065c69d8a01032234f4513401d805a0d5c05580010042002414180f1058a0b2c00e8adb053603ec1d28a010322012200ec02d0002097c69a400180120084021802d020e009c1628c17007e330c1bd80010746007401d848f00f61a6201dc29916090076000801d040602dc078876d01e9009e01a80210012010c016803f06ae0a0c0788cc3008a013c593805905322c5401d801d004d013e08387c4808b00d460b801d05062cac02c8299163200ec013c53501220342010c009005a00fc0138045198600b41ab80ab182e26cc078802500421db414c8990808b00b41ab80ab004e0dd44c44027805a0a0c69e802d06ae02ac0138009032e0a0c07880fb074a28040c88956804f330c0168299000200b4004803f020e305c05580270f8a264a013c3a5040602dc3e280f4801300b401f80ab06ae1c4460b8027116222bc14c829d114634142008009114d009e016835701561c4460b803f0506011449e8cc31a0a123c0138bd10322231a022c35701561c4460b8283058a248c66182991a0a243c24783c9004e1e0201fc0ab06ae183c14e8299007e246c45482c5125d00fe06180ab01e200fc191898c807f030c01f8323161900fe1628323160100b601686b5007e02ac6a68d11032e006201fc02d0206010c3d086b51a9a01146888177009e00fc17384d9013e0b4c149828d15c62b7c166897e809f161403180bb048900fe031819f007d01160bb850908222fdc01fcbc7086a369c0b8402f800612ba016c1770c7e02940038ceb008603c40168523020e013c01f8003168a09e42578a19005e0404022403f82ee33ac0168523009e041c31f80a5000e010c0788b4504f200fc69d8083005e011201fc02d0a4600fc1cf8399006221e201fc177008600b42c2836719d6148c02782e717e6131c0e2402d9a9a05dc31f80a5138e15fc6758043005a14844e28bf9168a09e4007803f00a22284038403f87ae128c15b402d938e18fc1738043005a2fdc286803f05be1e846628066807f05dc31f8007021e33ac021803f093a02ca016c177021e03844e38ceb00ee24440164019803203ea016c007005a33ec20f820680ef0e040bb863f014a001c4e382e7008601da022c87d140201140c98abb06462a3c4b482cb154501de662823500ee341c54582d5035609040ec84cb01a501de21e81b7150501c60cc8071054d013e06c83d507b612c200dc04f0006147c256847d0506038c00d806b045e191410280f6809f000c28f84ad103e0a0c0718107021a18fc31a89f3005a0bac0bb802f04f1006e14180e300d6006c0db804f01e2033403d889a809f01ac027801b040608bc044401b809e01ac0db828301c603c4066806b0476001c001828305d609f417380e30a3e133c03b8079174a12bc606879917fe13bc216828309161e4403f81eb0036) (ReplayFast.packedGroup 3 0x6641c18249019d002e002801306b60d8401d817f05c2032c5d582b300a10026002801306ae00b400a40058016001400b8055079e0814001863a800b005c006800b00120b84007800518f211f4102400f879e0012004c0310011003600b86b5001a02ac00d86c9011a193a006c009030a005c35a800b0046006c1e7400b832e0026009800706b61484004801d01561ad400c825503d6095c6cd8397073200340078011056e0c0c00580fd01620c5a005c6b5000e097c01b86c907ca002c598401980121ad400e80ab003e1ad40038018803f018c009401d802e002401786c90d6a0f941e788b28013007401786c9002e))) (q (ReplayFast.packedGroup 2 0x420e806d014d000e00280130706148400584dd182e000c016857f00ae2f5c01880de8007004c005835b000a321c60b8039000600241c18671001a01d4082831d0c1d0036002800b00260d6c6438c1705c201d40b48031053d002e002801307060d840058d4d006a0b840438013000a002c1bd8395030a) (q (ReplayFast.packedGroup 1 0x19cc33d80db00b60c6410185f6800b1b1c0358027045e19ec5f783550d8d000e365841f000e309c117809c800300145b98003000a004c1ad802d05c2) (ReplayFast.packedGroup 0 0xa000400140058d8e00142a486ca800b1b1c00286c91a2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21411 : (runProg 6 (evenMask 217) (s21411,get4 s21411 0) p21411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4393 u26 26) u42 42) u90 90) u106 106)
  have u81 := (R (R (R (R Z4394 u26 26) u42 42) u90 90) u106 106)
  have u33 := (R (R (R (R Z4395 u26 26) u42 42) u90 90) u106 106)
  have u97 := (R (R (R (R Z4396 u26 26) u42 42) u90 90) u106 106)
  have u8 := (R (R (R (R (R Z4819 u26 26) u42 42) u72 72) u90 90) u106 106)
  have u23 := (R (R (R (R (R Z5424 u26 26) u42 42) u87 87) u90 90) u106 106)
  have u32 := (R (R (R (R (R Z5535 u26 26) u42 42) u90 90) u96 96) u106 106)
  have u38 := (R (R (R (R (R Z5552 u26 26) u42 42) u90 90) u102 102) u106 106)
  have u56 := (R (R (R (R (R Z5569 u26 26) u42 42) u90 90) u106 106) u120 120)
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u16 := (R u32 (R u15 (R u8 Z766 8) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u55 := (R u63 (R u56 (R u23 Z2815 23) 56) 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have good : Claims4 f s21411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6443,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1393,(R Z7147 u108 108),Z1393,Z1393⟩,(R u49 Z2718 49),Z3771⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z6682 u108 108),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1817 u97 97),Z7633,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z3057 127),Z5117⟩,⟨⟨(R Z590 u16 16),(R Z6838 u68 68),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7771 u108 108),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3228,(R (R Z5848 u42 42) u106 106)⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z6993,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,(R u104 Z2494 104),Z3525,Z6090⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z6515 u108 108),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1479,Z7341,Z1479,Z1479⟩,(R u86 Z2788 86),Z3847⟩,⟨⟨(R u1 Z426 1),(R Z6721 u68 68),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1871,Z7657,Z1871,Z1871⟩,Z3108,(R (R Z5509 u26 26) u90 90)⟩,⟨⟨(R u79 Z647 79),(R Z6861 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2252,(R Z7810 u108 108),Z2252,Z2252⟩,(R u127 Z3293 127),(R Z5970 u68 68)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z7024,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3619,Z6138⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6567,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1549 u90 90) u96 96),Z7450,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u113 Z2940 113),(R (R Z4907 u26 26) u90 90)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z6746 u68 68),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u38 Z1932 38),(R Z7692 u108 108),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u127 Z3153 127),(R (R Z5562 u26 26) u90 90)⟩,⟨⟨Z709,Z6888,Z709,Z709⟩,Z2339,Z3392,(R (R Z6010 u68 68) u108 108)⟩,⟨⟨(R (R (R (R u23 (R Z1154 u7 7) 23) u24 24) u31 31) u55 55),Z7097,(R (R (R (R u23 (R Z1154 u7 7) 23) u24 24) u31 31) u55 55),(R (R (R (R u23 (R Z1154 u7 7) 23) u24 24) u31 31) u55 55)⟩,(R u113 Z2573 113),Z3666,Z6255⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6615,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1785,Z7602,Z1785,Z1785⟩,Z2992,Z5015⟩,⟨⟨(R u79 Z543 79),(R Z6820 u68 68),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u104 Z2061 104),Z7738,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3211,(R (R Z5772 u42 42) u106 106)⟩,⟨⟨(R u79 Z744 79),Z6968,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2390,Z3464,Z6051⟩,⟨⟨(R Z1287 u81 81),Z7120,(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2645,Z3732,(R Z6331 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6463,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1404,(R Z7158 u108 108),Z1404,Z1404⟩,(R u113 Z2732 113),Z3794⟩,⟨⟨(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40),Z6691,(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40),(R (R (R u8 (R Z376 u7 7) 8) u24 24) u40 40)⟩,⟨Z1822,Z7640,Z1822,Z1822⟩,Z3068,(R (R Z5150 u42 42) u106 106)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z6844 u68 68),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z2212,Z7784,Z2212,Z2212⟩,(R u127 Z3248 127),Z5859⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z6999,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,(R u49 Z2510 49),Z3543,Z6098⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6535,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1496,(R Z7365 u108 108),Z1496,Z1496⟩,(R u127 Z2849 127),Z3861⟩,⟨⟨(R u65 Z440 65),(R (R Z6726 u68 68) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1897 u33 33),Z7664,(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R Z3118 u108 108),(R (R Z5517 u26 26) u90 90)⟩,⟨⟨(R u79 Z660 79),(R Z6873 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2262,Z7816,Z2262,Z2262⟩,Z3318,(R Z5982 u68 68)⟩,⟨⟨(R (R Z1075 u81 81) u87 87),(R Z7030 u108 108),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,(R u49 Z2544 49),Z3637,(R Z6150 u108 108)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6579,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z7577,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64)⟩,(R u113 Z2952 113),(R (R Z4966 u26 26) u90 90)⟩,⟨⟨(R Z506 u90 90),(R Z6778 u68 68),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u38 Z1942 38),Z7702,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u127 Z3165 127),(R (R (R (R Z5570 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z715,Z6892,Z715,Z715⟩,Z2348,Z3403,(R Z6018 u68 68)⟩,⟨⟨Z1254,(R Z7102 u108 108),Z1254,Z1254⟩,(R u49 Z2597 49),Z3688,Z6278⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6626,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1789 u33 33),Z7611,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R (R Z3014 u90 90) u106 106),(R (R Z5029 u42 42) u106 106)⟩,⟨⟨(R u79 Z551 79),(R Z6825 u68 68),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),Z7745,(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,Z3215,Z5779⟩,⟨⟨(R u79 Z749 79),Z6973,(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R Z2400 u102 102) u106 106),Z3489,Z6062⟩,⟨⟨Z1356,Z7125,Z1356,Z1356⟩,Z2681,Z3742,Z6346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6482,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1440 84),Z7167,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u113 Z2743 113),Z3823⟩,⟨⟨Z406,Z6703,Z406,Z406⟩,⟨Z1832,Z7644,Z1832,Z1832⟩,Z3086,Z5168⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z6850 u68 68),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R Z2237 u108 108),Z7791,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3253 127),(R Z5935 u108 108)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z7007,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R u49 Z2518 49),Z3575,Z6110⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1503 32),(R Z7389 u108 108),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R (R u56 (R (R (R Z2884 u24 24) u40 40) u55 55) 56) u64 64),Z3874⟩,⟨⟨(R u65 Z449 65),(R Z6730 u68 68),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7679 u108 108),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R Z3122 u108 108),(R (R (R (R Z5525 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z691,(R (R Z6877 u68 68) u108 108),Z691,Z691⟩,⟨Z2295,Z7840,Z2295,Z2295⟩,Z3324,(R Z5990 u68 68)⟩,⟨⟨(R u86 Z1110 86),Z7035,(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u49 (R u18 Z2548 18) 49),Z3644,Z6159⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6590,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1736 u33 33) u42 42),Z7591,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u113 Z2958 113),(R (R Z4973 u26 26) u90 90)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z6810 u68 68),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R (R Z2001 u7 7) u40 40) u55 55),(R Z7724 u108 108),(R (R (R Z2001 u7 7) u40 40) u55 55),(R (R (R Z2001 u7 7) u40 40) u55 55)⟩,Z3194,(R (R Z5691 u42 42) u106 106)⟩,⟨⟨Z719,Z6899,Z719,Z719⟩,Z2358,Z3420,(R Z6026 u68 68)⟩,⟨⟨(R (R Z1260 u17 17) u26 26),Z7107,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u113 Z2621 113),Z3703,Z6306⟩⟩,⟨⟨⟨Z244,Z6662,Z244,Z244⟩,⟨Z1798,Z7622,Z1798,Z1798⟩,(R u63 Z3024 63),(R (R Z5041 u42 42) u106 106)⟩,⟨⟨Z565,(R Z6829 u68 68),Z565,Z565⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z7759 u108 108),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,Z3220,(R (R Z5821 u42 42) u106 106)⟩,⟨⟨(R u79 Z757 79),Z6979,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3498,Z6070⟩,⟨⟨Z1376,Z7134,Z1376,Z1376⟩,(R u84 Z2688 84),Z3756,Z6412⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6495,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1454,Z7322,Z1454,Z1454⟩,Z2753,Z3830⟩,⟨⟨(R u1 Z415 1),Z6711,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u104 Z1845 104),Z7650,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z3096 u64 64),(R (R Z5176 u42 42) u106 106)⟩,⟨⟨(R u15 Z630 15),(R Z6855 u68 68),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2248,Z7796,Z2248,Z2248⟩,(R u127 Z3259 127),(R Z5958 u68 68)⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z7013,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,(R u113 Z2527 113),Z3614,Z6130⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6559,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1534 86),Z7422,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u49 Z2920 49),Z3883⟩,⟨⟨(R Z480 u26 26),(R Z6737 u68 68),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1923 u97 97),Z7683,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u63 Z3137 63),(R (R Z5547 u26 26) u90 90)⟩,⟨⟨Z703,(R Z6881 u68 68),Z703,Z703⟩,⟨Z2327,(R Z7847 u108 108),Z2327,Z2327⟩,Z3328,(R Z5998 u68 68)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z7067,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,(R u113 Z2568 113),Z3651,Z6167⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6599,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1761 u97 97) u102 102),Z7596,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R (R Z2988 u26 26) u42 42),(R (R Z4978 u26 26) u90 90)⟩,⟨⟨(R u15 Z519 15),(R Z6815 u68 68),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 Z2009 104),Z7731,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z3201 u64 64),Z5764⟩,⟨⟨Z723,(R Z6927 u108 108),Z723,Z723⟩,(R Z2371 u42 42),Z3456,Z6038⟩,⟨⟨(R (R Z1282 u81 81) u90 90),Z7115,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2633 113),Z3725,Z6318⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z6674 u108 108),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1812 u97 97),Z7627,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u127 Z3049 127),(R (R Z5107 u26 26) u90 90)⟩,⟨⟨Z580,(R (R Z6834 u68 68) u108 108),Z580,Z580⟩,⟨(R Z2109 u33 33),Z7764,(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z3224,(R (R Z5838 u42 42) u106 106)⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),Z6984,(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,(R u127 (R u79 Z2447 79) 127),Z3517,(R Z6082 u108 108)⟩,⟨⟨Z1388,(R Z7140 u108 108),Z1388,Z1388⟩,Z2700,Z3763,Z6426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6446,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1394,Z7149,Z1394,Z1394⟩,(R u49 Z2719 49),Z3773⟩,⟨⟨(R u79 Z341 79),(R Z6683 u108 108),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1818,Z7635,Z1818,Z1818⟩,(R u127 Z3061 127),Z5125⟩,⟨⟨Z594,(R Z6839 u68 68),Z594,Z594⟩,⟨(R (R Z2134 u97 97) u106 106),Z7773,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3229,(R (R Z5849 u42 42) u106 106)⟩,⟨⟨Z917,(R Z6996 u108 108),Z917,Z917⟩,(R u104 Z2495 104),Z3536,Z6091⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6522,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1480,Z7354,Z1480,Z1480⟩,(R u86 Z2797 86),Z3848⟩,⟨⟨Z429,(R Z6722 u68 68),Z429,Z429⟩,⟨(R u38 Z1873 38),Z7658,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3110,(R (R Z5511 u26 26) u90 90)⟩,⟨⟨(R u79 Z648 79),(R Z6862 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2259,Z7812,Z2259,Z2259⟩,(R u127 Z3296 127),(R Z5971 u68 68)⟩,⟨⟨(R u86 Z1057 86),(R Z7027 u108 108),(R u86 Z1057 86),(R u86 Z1057 86)⟩,Z2541,Z3620,Z6139⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6570,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7480 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2943 113),Z4908⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z6747 u68 68),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u38 Z1933 38),Z7694,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u127 Z3154 127),(R (R (R (R Z5566 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z710,Z6889,Z710,Z710⟩,Z2344,Z3395,(R (R Z6011 u68 68) u108 108)⟩,⟨⟨Z1235,Z7098,Z1235,Z1235⟩,(R u113 Z2575 113),Z3670,Z6258⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1786 u33 33),Z7604,(R Z1786 u33 33),(R Z1786 u33 33)⟩,Z3002,Z5016⟩,⟨⟨(R u79 Z544 79),(R Z6821 u68 68),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z7739,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,Z3212,(R (R Z5773 u42 42) u106 106)⟩,⟨⟨(R u79 Z745 79),Z6970,(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z2395 u102 102) u106 106),Z3465,Z6054⟩,⟨⟨Z1341,Z7122,Z1341,Z1341⟩,Z2647,Z3733,Z6338⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6470,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u32 Z1413 32),(R Z7164 u108 108),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u113 Z2733 113),Z3797⟩,⟨⟨(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),Z6694,(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨Z1826,Z7641,Z1826,Z1826⟩,Z3071,Z5151⟩,⟨⟨(R Z614 u108 108),(R Z6845 u68 68),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z2230,(R Z7788 u108 108),Z2230,Z2230⟩,(R u127 Z3249 127),Z5865⟩,⟨⟨(R u84 Z951 84),Z7000,(R u84 Z951 84),(R u84 Z951 84)⟩,(R u49 Z2511 49),Z3553,Z6099⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z6538,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1497,Z7374,Z1497,Z1497⟩,(R (R Z2855 u87 87) u120 120),Z3863⟩,⟨⟨(R u65 Z441 65),(R Z6727 u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1911,Z7665,Z1911,Z1911⟩,Z3119,(R (R Z5519 u26 26) u90 90)⟩,⟨⟨Z671,(R (R Z6874 u68 68) u108 108),Z671,Z671⟩,⟨(R Z2263 u42 42),Z7817,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3319,(R Z5983 u68 68)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z7031,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,(R u49 (R u18 Z2545 18) 49),Z3639,(R Z6151 u108 108)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z6582 u108 108),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),Z7585,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64)⟩,(R u113 Z2953 113),(R (R Z4967 u26 26) u90 90)⟩,⟨⟨(R Z507 u106 106),(R Z6807 u68 68),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u38 Z1943 38),Z7709,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3166 127),(R (R (R (R Z5571 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z716,Z6893,Z716,Z716⟩,Z2351,Z3412,(R Z6019 u68 68)⟩,⟨⟨(R (R Z1256 u17 17) u26 26),Z7103,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,(R u49 Z2598 49),Z3697,Z6282⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6627,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1791 u33 33),(R Z7618 u108 108),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R (R Z3015 u90 90) u106 106),(R (R Z5036 u42 42) u106 106)⟩,⟨⟨(R u79 Z555 79),(R Z6826 u68 68),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),Z7746,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,Z3216,(R (R Z5817 u42 42) u106 106)⟩,⟨⟨(R u79 Z751 79),Z6974,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3493,Z6063⟩,⟨⟨(R Z1364 u31 31),Z7126,(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u84 Z2682 84),Z3746,Z6406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6486,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1443 u90 90) u96 96),Z7170,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,(R u113 Z2744 113),Z3826⟩,⟨⟨(R u1 Z408 1),Z6706,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1833,(R Z7647 u108 108),Z1833,Z1833⟩,Z3087,Z5171⟩,⟨⟨Z618,(R (R Z6851 u68 68) u108 108),Z618,Z618⟩,⟨(R Z2238 u108 108),Z7793,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3254 127),Z5943⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z7008,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3598,Z6118⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6551 u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1504 32),(R Z7391 u108 108),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2912,Z3875⟩,⟨⟨(R u65 Z450 65),(R Z6733 u68 68),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7680 u108 108),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R Z3123 u108 108),(R (R Z5531 u26 26) u90 90)⟩,⟨⟨(R Z693 u16 16),(R Z6878 u68 68),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2300,(R Z7843 u108 108),Z2300,Z2300⟩,Z3325,(R Z5991 u68 68)⟩,⟨⟨(R u86 Z1111 86),Z7036,(R u86 Z1111 86),(R u86 Z1111 86)⟩,(R u49 Z2549 49),Z3645,Z6162⟩⟩,⟨⟨⟨Z194,Z6591,Z194,Z194⟩,⟨Z1754,(R Z7592 u108 108),Z1754,Z1754⟩,Z2965,(R (R Z4974 u26 26) u90 90)⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z6812 u68 68),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u104 Z2004 104),(R Z7726 u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3195,(R (R Z5761 u42 42) u106 106)⟩,⟨⟨Z720,Z6900,Z720,Z720⟩,(R u38 Z2362 38),Z3437,(R Z6027 u68 68)⟩,⟨⟨Z1273,Z7108,Z1273,Z1273⟩,(R u113 Z2622 113),Z3704,Z6310⟩⟩,⟨⟨⟨Z247,Z6663,Z247,Z247⟩,⟨Z1800,(R Z7623 u108 108),Z1800,Z1800⟩,(R u63 Z3025 63),(R (R Z5102 u26 26) u90 90)⟩,⟨⟨Z569,(R Z6830 u68 68),Z569,Z569⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z7760 u108 108),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,Z3221,(R (R Z5822 u42 42) u106 106)⟩,⟨⟨(R u79 Z785 79),Z6980,(R u79 Z785 79),(R u79 Z785 79)⟩,(R u127 (R u79 Z2437 79) 127),Z3500,Z6071⟩,⟨⟨Z1381,Z7135,Z1381,Z1381⟩,(R u84 Z2689 84),Z3758,Z6414⟩⟩⟩,⟨⟨⟨⟨Z35,Z6502,Z35,Z35⟩,⟨Z1455,Z7331,Z1455,Z1455⟩,(R u56 Z2755 56),Z3831⟩,⟨⟨(R u1 Z420 1),(R Z6713 u68 68),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u104 Z1850 104),Z7651,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3099,(R (R Z5177 u42 42) u106 106)⟩,⟨⟨(R u15 Z634 15),(R (R Z6858 u68 68) u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2249,Z7805,Z2249,Z2249⟩,(R u127 Z3261 127),(R Z5959 u68 68)⟩,⟨⟨Z1023,Z7014,Z1023,Z1023⟩,(R u113 Z2530 113),Z3615,Z6131⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6562,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1535 86),Z7424,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u49 Z2921 49),Z3884⟩,⟨⟨(R Z481 u42 42),(R Z6740 u68 68),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u38 Z1929 38),Z7685,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u63 Z3140 63),(R (R Z5550 u26 26) u90 90)⟩,⟨⟨Z704,(R Z6882 u68 68),Z704,Z704⟩,⟨Z2329,Z7849,Z2329,Z2329⟩,Z3352,(R Z5999 u68 68)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z7069,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,(R u113 Z2569 113),Z3661,Z6246⟩⟩,⟨⟨⟨(R u1 Z211 1),Z6607,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1762 u97 97) u106 106),Z7597,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R (R Z2989 u26 26) u42 42),(R (R Z4995 u42 42) u106 106)⟩,⟨⟨(R u15 Z524 15),(R Z6817 u68 68),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u104 Z2010 104),Z7733,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3208,(R (R Z5768 u42 42) u106 106)⟩,⟨⟨(R (R (R u15 (R Z741 u7 7) 15) u16 16) u31 31),Z6929,(R (R (R u15 (R Z741 u7 7) 15) u16 16) u31 31),(R (R (R u15 (R Z741 u7 7) 15) u16 16) u31 31)⟩,Z2377,Z3460,Z6042⟩,⟨⟨(R (R Z1283 u81 81) u90 90),Z7117,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2634 113),Z3726,Z6319⟩⟩,⟨⟨⟨(R u38 (R u8 Z262 8) 38),(R Z6675 u108 108),(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨(R Z1813 u97 97),Z7629,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u127 Z3050 127),(R (R (R (R Z5108 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z581,(R Z6835 u68 68),Z581,Z581⟩,⟨Z2122,Z7766,Z2122,Z2122⟩,Z3225,(R (R Z5839 u42 42) u106 106)⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),Z6989,(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,(R (R Z2475 u40 40) u64 64),Z3521,(R Z6083 u108 108)⟩,⟨⟨Z1389,Z7141,Z1389,Z1389⟩,(R u49 Z2705 49),Z3765,(R Z6430 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6447,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1400 32),Z7150,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u113 Z2727 113),Z3774⟩,⟨⟨(R u79 Z344 79),(R Z6686 u108 108),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1820,(R Z7638 u108 108),Z1820,Z1820⟩,(R u127 Z3062 127),(R (R Z5131 u42 42) u106 106)⟩,⟨⟨Z603,(R Z6840 u68 68),Z603,Z603⟩,⟨Z2189,Z7775,Z2189,Z2189⟩,(R u63 Z3239 63),(R (R Z5852 u42 42) u106 106)⟩,⟨⟨(R u23 Z934 23),Z6997,(R u23 Z934 23),(R u23 Z934 23)⟩,(R Z2503 u108 108),Z3540,Z6094⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6526,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1494,Z7359,Z1494,Z1494⟩,(R (R Z2800 u102 102) u120 120),Z3849⟩,⟨⟨(R u65 Z434 65),(R Z6723 u68 68),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u38 Z1879 38),(R Z7662 u108 108),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z3112,(R (R (R (R Z5514 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨(R u79 Z656 79),(R (R Z6869 u68 68) u108 108),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2260,Z7813,Z2260,Z2260⟩,(R (R Z3316 u96 96) u120 120),(R Z5978 u68 68)⟩,⟨⟨(R u86 Z1058 86),(R Z7028 u108 108),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u49 Z2542 49),Z3632,Z6146⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6571,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7568,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2946 113),(R (R Z4914 u42 42) u106 106)⟩,⟨⟨Z486,(R (R Z6774 u68 68) u108 108),Z486,Z486⟩,⟨(R u38 Z1934 38),Z7695,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3162 127),(R (R (R (R Z5567 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z712,Z6890,Z712,Z712⟩,Z2345,Z3397,(R Z6014 u68 68)⟩,⟨⟨Z1247,Z7099,Z1247,Z1247⟩,(R Z2593 u82 82),Z3680,Z6270⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6622,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1787 u33 33),(R Z7607 u108 108),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R Z3012 u106 106),Z5017⟩,⟨⟨(R u79 Z545 79),(R Z6823 u68 68),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z7743 u108 108),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,Z3213,Z5774⟩,⟨⟨(R u79 Z747 79),Z6971,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z2396 u102 102) u106 106),Z3467,Z6058⟩,⟨⟨Z1343,(R Z7123 u108 108),Z1343,Z1343⟩,(R u56 Z2664 56),Z3735,Z6339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6474 u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1428 84),(R Z7165 u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u113 Z2738 113),Z3799⟩,⟨⟨(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),Z6695,(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨Z1827,Z7642,Z1827,Z1827⟩,Z3079,Z5166⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z6846 u68 68),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z2235,(R Z7789 u108 108),Z2235,Z2235⟩,(R u127 Z3250 127),Z5879⟩,⟨⟨(R u84 Z952 84),(R Z7004 u108 108),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u49 Z2514 49),Z3557,Z6106⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6539,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1499,(R Z7383 u108 108),Z1499,Z1499⟩,(R (R u56 (R (R Z2881 u24 24) u55 55) 56) u64 64),Z3866⟩,⟨⟨(R u65 Z446 65),(R Z6728 u68 68),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1912,(R Z7673 u108 108),Z1912,Z1912⟩,(R Z3120 u108 108),(R (R Z5520 u26 26) u90 90)⟩,⟨⟨Z688,(R (R Z6875 u68 68) u108 108),Z688,Z688⟩,⟨(R Z2264 u42 42),(R Z7834 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3320,(R Z5986 u68 68)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z7032,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,(R u49 Z2546 49),Z3641,Z6155⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z6583 u108 108),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),Z7588,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64)⟩,(R u113 Z2955 113),(R (R Z4969 u26 26) u90 90)⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z6808 u68 68),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u38 Z1944 38),Z7710,(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z3175,(R (R Z5637 u42 42) u106 106)⟩,⟨⟨Z717,(R Z6896 u108 108),Z717,Z717⟩,(R u38 Z2356 38),Z3417,(R Z6022 u68 68)⟩,⟨⟨(R (R Z1257 u17 17) u26 26),Z7104,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,(R u49 Z2609 49),Z3699,Z6290⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6654 u108 108),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1796,Z7619,Z1796,Z1796⟩,(R (R Z3016 u90 90) u106 106),(R (R Z5038 u42 42) u106 106)⟩,⟨⟨(R u79 Z556 79),(R Z6827 u68 68),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2083,Z7747,Z2083,Z2083⟩,Z3217,(R (R Z5818 u42 42) u106 106)⟩,⟨⟨(R u79 Z752 79),(R Z6977 u108 108),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3495,Z6066⟩,⟨⟨Z1369,Z7127,Z1369,Z1369⟩,(R u84 Z2683 84),Z3747,Z6410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6490,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1447,Z7171,Z1447,Z1447⟩,(R u113 Z2745 113),Z3827⟩,⟨⟨(R u1 Z411 1),Z6707,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1834,Z7648,Z1834,Z1834⟩,Z3091,(R (R Z5173 u42 42) u106 106)⟩,⟨⟨(R u15 Z621 15),(R Z6853 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2240 u108 108),Z7794,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3256 127),(R Z5954 u68 68)⟩,⟨⟨(R u84 Z1005 84),(R Z7011 u108 108),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u113 Z2525 113),Z3602,Z6119⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6555,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1516 32),Z7413,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u49 Z2914 49),Z3880⟩,⟨⟨(R u65 Z452 65),(R Z6735 u68 68),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7681 u108 108),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z3124,(R (R (R (R Z5544 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨(R Z695 u16 16),(R Z6879 u68 68),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2319,(R Z7844 u108 108),Z2319,Z2319⟩,Z3326,(R Z5994 u68 68)⟩,⟨⟨(R u86 Z1112 86),Z7057,(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u49 (R u18 Z2550 18) 49),Z3647,Z6163⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6595,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),Z7593,(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,(R Z2986 u42 42),(R (R Z4975 u26 26) u90 90)⟩,⟨⟨Z512,(R (R Z6813 u68 68) u108 108),Z512,Z512⟩,⟨(R u104 Z2006 104),Z7727,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3196,Z5762⟩,⟨⟨Z721,Z6920,Z721,Z721⟩,(R u38 Z2363 38),Z3439,Z6030⟩,⟨⟨Z1274,Z7109,Z1274,Z1274⟩,(R u113 Z2623 113),Z3706,Z6311⟩⟩,⟨⟨⟨(R u8 Z249 8),Z6667,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1808,(R Z7624 u108 108),Z1808,Z1808⟩,(R u63 Z3031 63),(R (R Z5103 u26 26) u90 90)⟩,⟨⟨Z573,(R Z6831 u68 68),Z573,Z573⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z7761 u108 108),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z3222,Z5823⟩,⟨⟨(R u79 Z788 79),Z6981,(R u79 Z788 79),(R u79 Z788 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3501,Z6078⟩,⟨⟨Z1382,Z7136,Z1382,Z1382⟩,(R u84 Z2693 84),Z3761,Z6418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1467,Z7333,Z1467,Z1467⟩,(R u56 (R u38 Z2756 38) 56),Z3832⟩,⟨⟨(R u1 Z421 1),(R Z6719 u68 68),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u104 Z1856 104),(R Z7655 u108 108),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3101,Z5178⟩,⟨⟨(R u79 Z645 79),(R Z6859 u68 68),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2250,(R Z7808 u108 108),Z2250,Z2250⟩,(R u127 Z3263 127),(R Z5966 u68 68)⟩,⟨⟨(R u23 Z1037 23),Z7015,(R u23 Z1037 23),(R u23 Z1037 23)⟩,(R u113 Z2531 113),Z3617,Z6134⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6563,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1536,(R Z7429 u108 108),Z1536,Z1536⟩,(R u49 Z2927 49),Z3885⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z6743 u68 68) u108 108),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u38 Z1930 38),Z7688,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u127 Z3151 127),(R (R (R (R Z5559 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z706,(R Z6883 u68 68),Z706,Z706⟩,⟨Z2330,Z7850,Z2330,Z2330⟩,Z3357,(R Z6006 u68 68)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R Z7077 u108 108),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,(R u113 Z2570 113),Z3663,Z6250⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6610 u108 108),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),(R Z7600 u108 108),(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,(R (R Z2990 u26 26) u42 42),Z5013⟩,⟨⟨(R u15 Z525 15),(R Z6818 u68 68),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z2015,(R Z7736 u108 108),Z2015,Z2015⟩,Z3209,(R (R Z5769 u42 42) u106 106)⟩,⟨⟨(R u79 Z742 79),Z6931,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2378,Z3462,Z6043⟩,⟨⟨(R (R Z1285 u81 81) u90 90),Z7118,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 Z2635 113),Z3729,Z6326⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z6678 u108 108),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1814 u97 97),Z7631,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u127 Z3051 127),(R (R Z5111 u26 26) u90 90)⟩,⟨⟨Z585,(R Z6836 u68 68),Z585,Z585⟩,⟨(R (R Z2130 u97 97) u106 106),Z7767,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3226,(R (R Z5841 u42 42) u106 106)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z6990,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,(R (R (R Z2478 u16 16) u40 40) u64 64),Z3522,Z6086⟩,⟨⟨Z1390,Z7142,Z1390,Z1390⟩,(R u49 Z2706 49),Z3767,Z6438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6454,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1401 32),Z7151,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u113 Z2731 113),Z3793⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z6690,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1821,Z7639,Z1821,Z1821⟩,(R u127 Z3063 127),Z5149⟩,⟨⟨(R Z612 u68 68),(R (R Z6843 u68 68) u108 108),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z2191,(R Z7782 u108 108),Z2191,Z2191⟩,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u64 64),Z5853⟩,⟨⟨(R u23 Z935 23),Z6998,(R u23 Z935 23),(R u23 Z935 23)⟩,(R u49 Z2509 49),Z3542,Z6095⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z6534,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1495,Z7360,Z1495,Z1495⟩,(R u127 Z2846 127),Z3854⟩,⟨⟨(R u65 Z437 65),(R Z6725 u68 68),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u38 Z1880 38),Z7663,(R u38 Z1880 38),(R u38 Z1880 38)⟩,Z3115,(R (R Z5516 u26 26) u90 90)⟩,⟨⟨(R u79 Z659 79),(R Z6871 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2261,Z7815,Z2261,Z2261⟩,Z3317,(R Z5979 u68 68)⟩,⟨⟨(R u86 Z1059 86),(R Z7029 u108 108),(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R u49 Z2543 49),Z3633,Z6147⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6578,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R Z7573 u108 108),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32)⟩,(R u113 Z2947 113),Z4919⟩,⟨⟨Z496,(R Z6777 u68 68),Z496,Z496⟩,⟨(R u38 Z1941 38),(R Z7700 u108 108),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u127 Z3164 127),(R (R (R (R Z5568 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z714,Z6891,Z714,Z714⟩,Z2347,Z3399,(R Z6015 u68 68)⟩,⟨⟨Z1248,Z7101,Z1248,Z1248⟩,Z2594,Z3686,(R Z6274 u108 108)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6623,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1788 u33 33),Z7609,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R Z3013 u90 90),Z5019⟩,⟨⟨(R u79 Z550 79),(R (R Z6824 u68 68) u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),Z7744,(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,Z3214,Z5775⟩,⟨⟨(R u79 Z748 79),Z6972,(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R Z2399 u102 102) u106 106),Z3488,Z6059⟩,⟨⟨Z1355,Z7124,Z1355,Z1355⟩,(R Z2671 u20 20),Z3741,Z6342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6476 u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1430,(R Z7166 u108 108),Z1430,Z1430⟩,(R u113 Z2739 113),Z3800⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z6702,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1828,Z7643,Z1828,Z1828⟩,Z3085,Z5167⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z6848 u68 68),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R Z2236 u108 108),(R Z7790 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3252 127),Z5915⟩,⟨⟨(R (R Z969 u81 81) u87 87),Z7006,(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,(R u49 Z2515 49),Z3559,Z6107⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z6546,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1500,(R Z7388 u108 108),Z1500,Z1500⟩,(R (R u56 (R (R (R Z2883 u24 24) u40 40) u55 55) 56) u64 64),Z3868⟩,⟨⟨(R u65 Z447 65),(R Z6729 u68 68),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1913,(R Z7678 u108 108),Z1913,Z1913⟩,(R Z3121 u108 108),(R (R Z5522 u26 26) u90 90)⟩,⟨⟨Z689,(R (R Z6876 u68 68) u108 108),Z689,Z689⟩,⟨(R Z2265 u42 42),Z7837,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3323,(R Z5987 u68 68)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z7034,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,(R u49 Z2547 49),Z3642,Z6158⟩⟩,⟨⟨⟨(R u8 Z159 8),Z6587,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1712,Z7589,Z1712,Z1712⟩,(R u113 Z2956 113),(R (R (R (R Z4972 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z6809 u68 68),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1977,Z7720,Z1977,Z1977⟩,Z3177,Z5666⟩,⟨⟨Z718,Z6898,Z718,Z718⟩,(R u38 Z2357 38),Z3418,(R Z6023 u68 68)⟩,⟨⟨(R (R Z1259 u17 17) u26 26),Z7106,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u49 Z2610 49),Z3701,Z6298⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6655 u108 108),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1797,Z7620,Z1797,Z1797⟩,(R (R Z3017 u90 90) u106 106),(R (R Z5040 u42 42) u106 106)⟩,⟨⟨(R u79 Z557 79),(R Z6828 u68 68),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2099,Z7756,Z2099,Z2099⟩,Z3219,(R (R Z5819 u42 42) u106 106)⟩,⟨⟨(R u79 Z754 79),Z6978,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3496,Z6067⟩,⟨⟨Z1371,Z7129,Z1371,Z1371⟩,Z2687,Z3749,Z6411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6494,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1452,Z7172,Z1452,Z1452⟩,Z2750,Z3829⟩,⟨⟨(R u1 Z414 1),Z6710,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1838,Z7649,Z1838,Z1838⟩,(R Z3094 u64 64),(R (R Z5174 u42 42) u106 106)⟩,⟨⟨(R u15 Z622 15),(R Z6854 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2241,Z7795,Z2241,Z2241⟩,(R u127 Z3257 127),(R Z5955 u68 68)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),Z7012,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,(R u113 Z2526 113),Z3613,Z6123⟩⟩,⟨⟨⟨Z88,Z6558,Z88,Z88⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z7418 u108 108),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u49 Z2917 49),Z3881⟩,⟨⟨Z459,(R Z6736 u68 68),Z459,Z459⟩,⟨(R (R Z1922 u97 97) u102 102),Z7682,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u63 Z3127 63),(R (R Z5546 u26 26) u90 90)⟩,⟨⟨Z702,(R Z6880 u68 68),Z702,Z702⟩,⟨Z2326,(R Z7846 u108 108),Z2326,Z2326⟩,Z3327,(R Z5995 u68 68)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z7063 u108 108),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,(R u49 (R u18 Z2551 18) 49),Z3649,Z6166⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6598,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),Z7594,(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,(R Z2987 u26 26),(R (R Z4977 u26 26) u90 90)⟩,⟨⟨(R u15 Z518 15),(R Z6814 u68 68),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 Z2007 104),Z7730,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R Z3198 u64 64),Z5763⟩,⟨⟨Z722,Z6922,Z722,Z722⟩,(R u38 Z2368 38),Z3451,Z6031⟩,⟨⟨Z1280,(R Z7113 u108 108),Z1280,Z1280⟩,(R u113 Z2632 113),Z3722,Z6314⟩⟩,⟨⟨⟨(R u38 (R u8 Z251 8) 38),Z6670,(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨Z1809,(R Z7626 u108 108),Z1809,Z1809⟩,(R u127 Z3045 127),(R (R Z5105 u26 26) u90 90)⟩,⟨⟨Z579,(R Z6833 u68 68),Z579,Z579⟩,⟨(R (R Z2108 u33 33) u42 42),Z7763,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,Z3223,Z5831⟩,⟨⟨(R u79 Z791 79),Z6982,(R u79 Z791 79),(R u79 Z791 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3506,Z6079⟩,⟨⟨Z1387,Z7137,Z1387,Z1387⟩,(R Z2694 u120 120),Z3762,Z6419⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6514 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1478,(R Z7338 u108 108),Z1478,Z1478⟩,(R u56 (R u38 Z2767 38) 56),Z3842⟩,⟨⟨(R u1 Z424 1),(R Z6720 u68 68),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1868 u68 68) u108 108),Z7656,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z3106,Z5179⟩,⟨⟨(R u79 Z646 79),(R Z6860 u68 68),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2251,(R Z7809 u108 108),Z2251,Z2251⟩,(R u127 Z3291 127),(R Z5967 u68 68)⟩,⟨⟨(R u23 Z1038 23),(R Z7022 u108 108),(R u23 Z1038 23),(R u23 Z1038 23)⟩,(R u113 Z2534 113),Z3618,Z6135⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1546 86),Z7441,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u49 Z2932 49),Z3886⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z6745 u68 68),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u38 Z1931 38),Z7689,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u127 Z3152 127),(R (R Z5561 u26 26) u90 90)⟩,⟨⟨Z708,Z6886,Z708,Z708⟩,⟨Z2338,Z7852,Z2338,Z2338⟩,Z3359,(R Z6007 u68 68)⟩,⟨⟨(R (R (R (R u23 (R Z1153 u7 7) 23) u24 24) u31 31) u55 55),Z7081,(R (R (R (R u23 (R Z1153 u7 7) 23) u24 24) u31 31) u55 55),(R (R (R (R u23 (R Z1153 u7 7) 23) u24 24) u31 31) u55 55)⟩,(R u113 Z2572 113),Z3665,Z6254⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6611 u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1765,Z7601,Z1765,Z1765⟩,(R (R Z2991 u26 26) u42 42),(R (R Z5014 u42 42) u106 106)⟩,⟨⟨(R u79 Z539 79),(R Z6819 u68 68),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z2029,Z7737,Z2029,Z2029⟩,Z3210,(R (R Z5770 u42 42) u106 106)⟩,⟨⟨(R u79 Z743 79),(R Z6966 u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2384,Z3463,Z6050⟩,⟨⟨(R (R Z1286 u81 81) u90 90),Z7119,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u113 Z2636 113),Z3730,(R Z6330 u108 108)⟩⟩,⟨⟨⟨(R u86 Z290 86),(R Z6679 u108 108),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1815 u97 97),Z7632,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u127 Z3056 127),(R (R Z5114 u26 26) u90 90)⟩,⟨⟨(R Z588 u16 16),(R Z6837 u68 68),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7768,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3227,(R (R Z5843 u42 42) u106 106)⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),Z6992,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,(R (R (R Z2479 u16 16) u40 40) u64 64),Z3524,Z6087⟩,⟨⟨Z1392,Z7144,Z1392,Z1392⟩,(R u49 Z2707 49),Z3769,Z6442⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21411 ok21411)
