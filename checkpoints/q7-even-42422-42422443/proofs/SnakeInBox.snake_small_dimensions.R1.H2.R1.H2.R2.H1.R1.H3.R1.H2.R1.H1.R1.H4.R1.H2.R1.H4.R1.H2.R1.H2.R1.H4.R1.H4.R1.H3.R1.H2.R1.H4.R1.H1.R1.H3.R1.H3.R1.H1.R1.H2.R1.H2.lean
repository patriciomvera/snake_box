import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 1098971775352242218) (lf 57349)) (node (lf 6509830169) (lf 1135030262339436640) (lf 6509830169) (lf 6509830169)) (node (lf 61028197556239) (lf 963880277192015916) (lf 61028197556239) (lf 61028197556239)) (node (lf 1675407238955417700) (lf 105015977771068) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 134153707094086) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 9298059812248247402512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711950489) (lf 1008918478797406284) (lf 16711950489) (lf 16711950489)) (node (lf 114852675792889672658288700) (lf 1098955282677268492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013707411) (lf 112163272884268) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 8264979098121896673304) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 9298239987019668127816) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 882786895388934164) (lf 3350935) (lf 3350935))) (node (node (lf 3959644171) (lf 1080971125167358006) (lf 3959644171) (lf 3959644171)) (node (lf 118211393167559) (lf 9150422815860589019164) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091627) (lf 14966489108) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473729) (lf 16375513124) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597575) (lf 3449251) (lf 107758314094648) (lf 1597575)) (node (lf 1466531) (lf 8043465042451602014224) (lf 1466531) (lf 1466531)) (node (lf 12470404365078690807826) (lf 1080981565829988396) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9298276040563618513076) (lf 13556768842) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112710479126669) (lf 963859940656201752) (lf 14093615186) (lf 112710479126669)) (node (lf 102816619585683) (lf 9298275985030361579536) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126021967331803290) (lf 1135030263480287328) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056891) (lf 882782497342423052) (lf 1056891) (lf 1056891))) (node (node (lf 99516071190675) (lf 878301994572759086) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009373) (lf 9298077831044803428376) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 9298239989218691383372) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 9932865556) (lf 3424537) (lf 3424537))) (node (node (lf 51131384569869) (lf 1080966176089964602) (lf 51131384569869) (lf 51131384569869)) (node (lf 1646791) (lf 8855364982673246896156) (lf 1646791) (lf 1646791)) (node (lf 7584211023) (lf 1826852) (lf 7584211023) (lf 7584211023)) (node (lf 3260747) (lf 108856349229094) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 89620667195420) (lf 129749620686904) (lf 13221601413)) (node (lf 90068884532267570048622626) (lf 900799095143497744) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1613973) (lf 1135006073821823022) (lf 1613973) (lf 1613973)) (node (lf 66528440393785) (lf 15839518828) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5301985295) (lf 98966986522652) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675319574676) (lf 927825091356885016) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826911) (lf 9150593966940080570422) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 108861046964236) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 98966515843100) (lf 1564847) (lf 1564847)) (node (lf 62129454227529) (lf 860268902083624972) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326245) (lf 93465468026916) (lf 3326245) (lf 3326245))) (node (node (lf 846763051944411276) (lf 981896882039767116) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8634058124478226456770) (lf 918829986595848236) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577380161132323242088) (lf 1004406082405629994) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3473751) (lf 753702) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646745) (lf 837759150552727568) (lf 9003074060844199149628) (lf 1646745)) (node (lf 59926403964941) (lf 963869285968166928) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798001593970114710) (lf 900822192135667770) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 7231790286609372577804) (lf 16980599019) (lf 16980599019))) (node (node (lf 149535729000460) (lf 1080953531236483100) (lf 149535729000460) (lf 149535729000460)) (node (lf 66524279136281) (lf 927840489486008344) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 8265060189303468556360) (lf 843877) (lf 843877)) (node (lf 1056881) (lf 1098955282677727244) (lf 1056881) (lf 1056881))) (node (node (lf 31337759301653) (lf 131954483036272) (lf 31337759301653) (lf 31337759301653)) (node (lf 11953940561512800755778) (lf 900818891990171676) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040943819) (lf 1062954524816015372) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 13153894436) (lf 3309875) (lf 3309875))) (node (node (lf 1269903) (lf 981902379597906006) (lf 1269903) (lf 1269903)) (node (lf 12249052438445024641036) (lf 900819985864507436) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577896691) (lf 1062972119552196658) (lf 16577896691) (lf 16577896691)) (node (lf 3514795) (lf 846770195413827626) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 90119) (lf 3441009) (lf 108863597101106) (lf 90119)) (node (lf 10805813401) (lf 1135039060579942512) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339913230) (lf 1135017065582231596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549875) (lf 909834889686761540) (lf 16980549875) (lf 16980549875))) (node (node (lf 42333143965709) (lf 107212584615960) (lf 115462277578826) (lf 42333143965709)) (node (lf 1974417) (lf 9150503874056812068880) (lf 1974417) (lf 1974417)) (node (lf 51133398278171) (lf 1080977172347093070) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245757) (lf 9395552268) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12013756563) (lf 117660831105068) (lf 12013756563) (lf 12013756563)) (node (lf 138001260044443) (lf 7600959361861928157208) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 8043744298613848326220) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 7453331363877431509012) (lf 3326221) (lf 3326221))) (node (node (lf 12550643867) (lf 1135014320695902262) (lf 12550643867) (lf 12550643867)) (node (lf 127007486173319) (lf 8265042150715703230492) (lf 127007486173319) (lf 127007486173319)) (node (lf 132507057823949) (lf 122605479362580) (lf 132507057823949) (lf 132507057823949)) (node (lf 3178821) (lf 129749620588580) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3187075) (lf 108857825738808) (lf 1597587)) (node (lf 1315106069256880132) (lf 9297843639466133225488) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16309215443) (lf 1117012562409111596) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 1099000918181838922) (lf 7986667575) (lf 7986667575))) (node (node (lf 918813498284261508) (lf 1008895936929988632) (lf 852060) (lf 918813498284261508)) (node (lf 8929061901273753084066) (lf 7379400274593406222360) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332555816989) (lf 8264979114614571089974) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 76971988418572) (lf 1007727) (lf 1007727))) (node (node (lf 12147925139) (lf 918829992434565166) (lf 12147925139) (lf 12147925139)) (node (lf 11658900734477227884572) (lf 9298086838244058185752) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 134156258156740) (lf 8855419053356566134862) (lf 134156258156740) (lf 134156258156740)) (node (lf 3490077) (lf 945837291782946836) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280076) (lf 918844288233209928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829979623499) (lf 8265123215508996046876) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194347) (lf 134155384815652) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 6174474278) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1237127) (lf 734170311808974864) (lf 882808887232200764) (lf 1237127)) (node (lf 129205167055019) (lf 1008885487811002384) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761367) (lf 9150485876150976970798) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 115461539463250) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892722831) (lf 837759151358033948) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796951) (lf 1116976278525018136) (lf 31339772796951) (lf 31339772796951)) (node (lf 778319) (lf 8265042167208377647162) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 909804096717406220) (lf 1958111) (lf 1958111))) (node (node (lf 5838921751) (lf 102266662314042) (lf 5838921751) (lf 5838921751)) (node (lf 175930450870304) (lf 918820090991181852) (lf 175930450870304) (lf 175930450870304)) (node (lf 13282160193960349040712) (lf 105012756152332) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326247) (lf 103358120001572) (lf 3326247) (lf 3326247))) (node (node (lf 270351) (lf 1080976073842098252) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 1135002771930857516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200706664) (lf 11409285162) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490139) (lf 801734195918815274) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5033271307) (lf 927831143100301328) (lf 13154091076) (lf 5033271307)) (node (lf 59927477723149) (lf 1135006071808557072) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761433) (lf 1008908583192756282) (lf 1761433) (lf 1761433)) (node (lf 16846315707) (lf 666609716838957068) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187981) (lf 1134996726765027356) (lf 1187981) (lf 1187981)) (node (lf 33539064487979) (lf 1080962876816883736) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 8265069196502723313736) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 81367618846740) (lf 17249050849) (lf 17249050849))) (node (node (lf 1261038684137005078) (lf 136352529547384) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11953940561512599404548) (lf 1008905283047260188) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772246187) (lf 1004396185324437524) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 1098986069003108388) (lf 3277113) (lf 3277113))) (node (node (lf 1564823) (lf 1135024766928781398) (lf 1564823) (lf 1564823)) (node (lf 112713566560397) (lf 1008906378532012076) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 122608700391480) (lf 16577880275) (lf 16577880275)) (node (lf 3260771) (lf 8707746001783609655338) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 882808885621522488) (lf 1106053)) (node (lf 15100813457) (lf 684626311150501904) (lf 15100813457) (lf 15100813457)) (node (lf 999912930287337614) (lf 1008918473160097836) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980582645) (lf 945863686705791044) (lf 16980582645) (lf 16980582645))) (node (node (lf 80999653353768227677749252) (lf 878301993096364056) (lf 134153975529546) (lf 80999653353768227677749252)) (node (lf 11289668611578869858322) (lf 8265105194513416765456) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104575551798932480008470554) (lf 1080981570393604182) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224653501) (lf 6936741460621285212172) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1220629) (lf 123158389325868) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 9150485864056349065240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 8265123241897275113548) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 107762072190996) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 927843788759089210) (lf 12550627467) (lf 12550627467)) (node (lf 8486466154191170060422) (lf 7600977378459460927516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135039063399416036) (lf 1098983322371915796) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293509) (lf 1099008059235991588) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 14093533240) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 7526974222785304559632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8929206034056095482002) (lf 1135030259721961516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 1564764) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 1116982327987077144) (lf 16375513192) (lf 1171471)) (node (lf 103915996995733) (lf 9150287705672744402968) (lf 103915996995733) (lf 103915996995733)) (node (lf 68725987057741) (lf 8855337975369133785142) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105595) (lf 103363488743436) (lf 2105595) (lf 2105595))) (node (node (lf 99516071190661) (lf 963865988708352046) (lf 99516071190661) (lf 99516071190661)) (node (lf 139100905971869) (lf 8265123213309972791320) (lf 139100905971869) (lf 139100905971869)) (node (lf 7986798631) (lf 9150593986731289870426) (lf 7986798631) (lf 7986798631)) (node (lf 3473695) (lf 311332) (lf 3473695) (lf 3473695))) (node (node (lf 88521223348365) (lf 1008916280780783688) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233316286277107722) (lf 8855446047466539712540) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 1564710) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 1062952873400696870) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1187975) (lf 89619861700624) (lf 8707773033276978577468) (lf 1187975)) (node (lf 1053937981793255562) (lf 7379481334988652527632) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248573974) (lf 9150593962542034059310) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754200477940) (lf 12818645084) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13892706439) (lf 918841536836894748) (lf 13892706439) (lf 13892706439)) (node (lf 65424633159703) (lf 7379481339386699038744) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827023) (lf 8043699252721969889338) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 9396092940) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429659287) (lf 112163273736268) (lf 14429659287) (lf 14429659287)) (node (lf 581699) (lf 1080949679992438812) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1004411577950584844) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 6979780644) (lf 3391789) (lf 3391789))) (node (node (lf 778255) (lf 963883583041880142) (lf 778255) (lf 778255)) (node (lf 42336231399437) (lf 112162266251308) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 105014769713194) (lf 1990771) (lf 1990771)) (node (lf 3277149) (lf 846770192461004842) (lf 3277149) (lf 3277149)))) (node (node (node (lf 10403029131) (lf 981874338628845584) (lf 1062957271447470148) (lf 10403029131)) (node (lf 25841409253391) (lf 7379535378184181071888) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711868569) (lf 927851486481334344) (lf 16711868569) (lf 16711868569)) (node (lf 9298289549712696230074) (lf 76969572335628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1543675923) (lf 12080930860) (lf 1543675923) (lf 1543675923)) (node (lf 67623924949035) (lf 7527091320773662916632) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 9298122893429356281928) (lf 1925349) (lf 1925349)) (node (lf 1157563659344281824) (lf 81370840072212) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1253527) (lf 900819991971561526) (lf 1253527) (lf 1253527)) (node (lf 15369609413) (lf 7379517370382741323804) (lf 15369609413) (lf 15369609413)) (node (lf 68727060930637) (lf 1004406080929234964) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506491) (lf 111056849027108) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140627507527822) (lf 1080983770423492698) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 112713499443340) (lf 900822184887795756) (lf 112713499443340) (lf 112713499443340)) (node (lf 16309182643) (lf 115461539381304) (lf 16309182643) (lf 16309182643)) (node (lf 3211625) (lf 11409260586) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1062952873400696888) (lf 1597573)) (node (lf 319523) (lf 7379382255796850196496) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 981897974504865836) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 1062957277017636932) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321394720907) (lf 900827138058944536) (lf 1062960569982353482) (lf 86321394720907)) (node (lf 100617462112403) (lf 9298140877041540218896) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407855819) (lf 1117012566435889242) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975676) (lf 9002776796880513089548) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1243006692703223812) (lf 136352529055788) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4094124061) (lf 8043699234030272217112) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 8855446073854818779212) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 111060607123476) (lf 3293461) (lf 3293461))) (node (node (lf 1286173) (lf 981886984287633466) (lf 1286173) (lf 1286173)) (node (lf 180324806475844) (lf 8855355975473992138780) (lf 180324806475844) (lf 180324806475844)) (node (lf 1135039063399366860) (lf 122608834625572) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3424585) (lf 11408850982) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155205) (lf 3506559) (lf 16375513144) (lf 1155205)) (node (lf 32438747504683) (lf 783705503087034384) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443400389) (lf 900818893198131246) (lf 16443400389) (lf 16443400389)) (node (lf 16577781943) (lf 852063) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239499) (lf 89620667007004) (lf 129749620686940) (lf 3154239499)) (node (lf 103366241173652) (lf 819738698689380376) (lf 103366241173652) (lf 103366241173652)) (node (lf 12839492374438441861196) (lf 8265060179407863906358) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2105535) (lf 9002857861673805905932) (lf 2105535) (lf 2105535))) (node (node (lf 10537312389) (lf 1008901984982138926) (lf 10537312389) (lf 10537312389)) (node (lf 1135011022429913244) (lf 9298167903037351002136) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 135255904018630) (lf 9150666047623862812768) (lf 135255904018630) (lf 135255904018630)) (node (lf 3195173) (lf 93462246801444) (lf 3195173) (lf 3195173))) (node (node (lf 6936696433977169445004) (lf 1135017070347386952) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 113813212455051) (lf 9298239962830412316700) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 105014769418282) (lf 16040714415) (lf 16040714415)) (node (lf 3293523) (lf 13288128550) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1253509) (lf 98966986424336) (lf 129754989428796) (lf 1253509)) (node (lf 24741897609229) (lf 837768496401563664) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430036119) (lf 918834391621926966) (lf 14430036119) (lf 14430036119)) (node (lf 8255332443) (lf 1099008064269221996) (lf 8255332443) (lf 8255332443))) (node (node (lf 1224996691971784716) (lf 981874339434151964) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1107989974220161174) (lf 9150368770466037219352) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12987084341976450695200) (lf 9150566947541339553850) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 945832894541742092) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642887) (lf 119859855130714) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 7527055294175667142684) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 945860934504169484) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 103361072824356) (lf 3506479) (lf 3506479))) (node (node (lf 1319055) (lf 1080977173353726030) (lf 1319055) (lf 1319055)) (node (lf 59929625468997) (lf 123157382692908) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679219) (lf 1004410480989077554) (lf 7852679219) (lf 7852679219)) (node (lf 3408225) (lf 93465468141610) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13624270987) (lf 1080971122617221136) (lf 909835983359918150) (lf 13624270987)) (node (lf 11745452175) (lf 7527172381168909221904) (lf 11745452175) (lf 11745452175)) (node (lf 2040009) (lf 1135017069340753992) (lf 2040009) (lf 2040009)) (node (lf 68727329235005) (lf 9395535884) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422773267) (lf 107214866432044) (lf 3422773267) (lf 3422773267)) (node (lf 11585104750433446215706) (lf 8855256894083166552088) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925351) (lf 8855446071655795523656) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 93468420816916) (lf 3285391) (lf 3285391))) (node (node (lf 1319065) (lf 981884785264377910) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 9150404801462079504412) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016824881924623630630988) (lf 909832138022010900) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3350935) (lf 14093533220) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 1080987066810892384) (lf 270365) (lf 270365)) (node (lf 129756131000460) (lf 1116994970222805036) (lf 129756131000460) (lf 129756131000460)) (node (lf 13724936103172250681444) (lf 1004413780195098684) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342697) (lf 945849387216158762) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 846774590507515954) (lf 90117)) (node (lf 270353) (lf 1135030264486920288) (lf 270353) (lf 270353)) (node (lf 12322920488879339946054) (lf 1008916274136809516) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1675407239156768868) (lf 1062954528037240892) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1155085) (lf 734172511369134104) (lf 945864780378947654) (lf 1155085)) (node (lf 1433745) (lf 7896125277042280857616) (lf 1433745) (lf 1433745)) (node (lf 1117015867253129368) (lf 1080976072835465292) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672121417788) (lf 765688905285812236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161191059) (lf 113260637044780) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393259) (lf 8855274908481676066840) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 9298276015816687157320) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 9932570644) (lf 3244301) (lf 3244301))) (node (node (lf 6107389979) (lf 1116992774085738550) (lf 6107389979) (lf 6107389979)) (node (lf 127007486189767) (lf 9297996768450533867548) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507057873101) (lf 945860935041040404) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506497) (lf 115455700910116) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204363) (lf 3473785) (lf 107759119401016) (lf 1204363)) (node (lf 1315075282931302404) (lf 8264825971336519286800) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12470512451469747699730) (lf 1117010363385823276) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 14966931530) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093893) (lf 963877532842246168) (lf 14093713490) (lf 112710479093893)) (node (lf 133603213631667) (lf 702645107706527768) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 1117024661063794800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 909804095509299212) (lf 1056879) (lf 1056879))) (node (node (lf 10268876947) (lf 837765199141748782) (lf 10268876947) (lf 10268876947)) (node (lf 8389107757) (lf 8043708241229526974488) (lf 8389107757) (lf 8389107757)) (node (lf 16443613413) (lf 9298276018015710412876) (lf 16443613413) (lf 16443613413)) (node (lf 3490073) (lf 9932963860) (lf 3490073) (lf 3490073))) (node (node (lf 85835946946058649289785356) (lf 1116994973108994106) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1646789) (lf 8043744272225569259548) (lf 1646789) (lf 1646789)) (node (lf 7584210991) (lf 122609640030244) (lf 7584210991) (lf 7584210991)) (node (lf 3342667) (lf 111055640920102) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 10939293740) (lf 1099008059235991608) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 918813493921415184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2007189) (lf 9150404811357684154414) (lf 2007189) (lf 2007189)) (node (lf 70926621122617) (lf 16376127604) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9731956875) (lf 107214464581660) (lf 9731956875) (lf 9731956875)) (node (lf 134153036538004) (lf 981868287690637336) (lf 134153036538004) (lf 134153036538004)) (node (lf 794719) (lf 9150666024534118629430) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 891789699013197836) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 1116999921649516590) (lf 3691192343) (lf 3691192343)) (node (lf 175925887434784) (lf 819740897712635932) (lf 175925887434784) (lf 175925887434784)) (node (lf 66528037642313) (lf 105012755988492) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 1062942977795899428) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413179532) (lf 1008918477656555596) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8043708269824413548682) (lf 927837185984806956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792662171752) (lf 882810541734133802) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3490135) (lf 852006) (lf 3490135) (lf 3490135)))) (node (node (node (lf 900803498022584452) (lf 878304191582781456) (lf 108864805060676) (lf 900803498022584452)) (node (lf 33538124849165) (lf 1008905282241953808) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843415) (lf 918836590645182522) (lf 1843415) (lf 1843415)) (node (lf 16980599003) (lf 7453151215494289850380) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956877) (lf 1080971123422527516) (lf 9731956877) (lf 9731956877)) (node (lf 8120639513) (lf 963869286505037848) (lf 8120639513) (lf 8120639513)) (node (lf 876645) (lf 8855355999663247949896) (lf 876645) (lf 876645)) (node (lf 1056865) (lf 1062926485121990668) (lf 1056865) (lf 1056865))) (node (node (lf 1261025489527685140) (lf 136351522422819) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11953832472922519257092) (lf 918833290499686428) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040943787) (lf 1098983321835044876) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 107758314094628) (lf 3326259) (lf 3326259))) (node (node (lf 1564827) (lf 1008923977362178134) (lf 1564827) (lf 1564827)) (node (lf 12249124496039062568972) (lf 918834384642424876) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16846332147) (lf 1098983324385181746) (lf 16846332147) (lf 16846332147)) (node (lf 3539297) (lf 8707709972986590625834) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155655) (lf 3457393) (lf 11946229810) (lf 155655)) (node (lf 10805813393) (lf 1135043456478969976) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 927853678659469356) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664576181) (lf 13154902084) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 42334217707533) (lf 783715955561054232) (lf 13556744266) (lf 42334217707533)) (node (lf 16107552912) (lf 9298077826646756917264) (lf 16107552912) (lf 16107552912)) (node (lf 51133398212635) (lf 1117005969366122574) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067180221) (lf 1062926485121449996) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161240211) (lf 119857706909740) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 7896107267041817853976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 8265105227498765598796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 103364025614356) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 900822190994817082) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489772093634) (lf 8855337961075482624028) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091597) (lf 105013293416468) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195205) (lf 134148203970596) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 13556596792) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 702640709660016656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430134419) (lf 1135026961187029036) (lf 14430134419) (lf 14430134419)) (node (lf 16712130803) (lf 14094426194) (lf 16712130803) (lf 16712130803))) (node (node (lf 918820095555379338) (lf 1008889885857701912) (lf 15838576732) (lf 918820095555379338)) (node (lf 8929043885775664726162) (lf 7526974227183351070744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718605901) (lf 7527172402059630149686) (lf 68725718605901) (lf 68725718605901)) (node (lf 974959) (lf 76972793724940) (lf 974959) (lf 974959))) (node (node (lf 86321931657349) (lf 918841538044854318) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399665309) (lf 8043744270026546003992) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 8855446074954330406990) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 1062930883168403476) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 963880284506996808) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385855918146) (lf 8855419025868775440412) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194343) (lf 93464864047142) (lf 16175194343) (lf 16175194343)) (node (lf 3440975) (lf 129749620293670) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1630343) (lf 878285499884830736) (lf 8707746011679214305340) (lf 1630343)) (node (lf 129204361715851) (lf 1080943082922672144) (lf 129204361715851) (lf 129204361715851)) (node (lf 65426781003847) (lf 9298059828740921819182) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259417144) (lf 115461539561554) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11745222795) (lf 878304192388087836) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 1134990677302935576) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843423) (lf 8855337977568157040698) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 9002920912068589207564) (lf 1958079) (lf 1958079))) (node (node (lf 10268893331) (lf 107214867431482) (lf 10268893331) (lf 10268893331)) (node (lf 175930450837536) (lf 963856087935975452) (lf 175930450837536) (lf 175930450837536)) (node (lf 13282196222757368004680) (lf 860290892316508172) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162411) (lf 107756703383588) (lf 3162411) (lf 3162411))) (node (node (lf 778273) (lf 1117004870861127756) (lf 778273) (lf 778273)) (node (lf 1679437) (lf 100067638165548) (lf 1679437) (lf 1679437)) (node (lf 16175194349) (lf 14966669354) (lf 16175194349) (lf 16175194349)) (node (lf 3539291) (lf 6936777505910978658346) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2885902347) (lf 927848735286345744) (lf 13154189380) (lf 2885902347)) (node (lf 11068532865973856059404) (lf 7379517363785671557136) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16711950551) (lf 1116994974249844794) (lf 16711950551) (lf 16711950551)) (node (lf 16846250203) (lf 666609717644263436) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805715085) (lf 1135014318951071772) (lf 10805715085) (lf 10805715085)) (node (lf 33539064487963) (lf 1116991673835913240) (lf 33539064487963) (lf 33539064487963)) (node (lf 942187) (lf 8855365006862502707272) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 882786895388770324) (lf 17249018097) (lf 17249018097))) (node (node (lf 1261038684137005076) (lf 138550546030716) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 13758963909) (lf 1080962877085319196) (lf 13758963909) (lf 13758963909)) (node (lf 9224444023324234301610) (lf 860285395295158292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 13288128548) (lf 3359035) (lf 3359035))) (node (node (lf 1826967) (lf 1008926174237950042) (lf 1826967) (lf 1826967)) (node (lf 130305886871693) (lf 1080963973643681836) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 1564728) (lf 16577880243) (lf 16577880243)) (node (lf 3309923) (lf 108863060230186) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 12616958008) (lf 1138821)) (node (lf 1008894837687255184) (lf 810731505474273296) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1071978770998050958) (lf 1080976068271767596) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028021) (lf 1004418178778546244) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 81000833945388945089052676) (lf 837759151089598488) (lf 945866978596896842) (lf 81000833945388945089052676)) (node (lf 11289920813158002606098) (lf 8265123208911926280208) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 1117010367412633686) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 93467883945996) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182728842672787832836) (lf 131952334995500) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 9298059816646293913624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 8855419052257054507084) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 882786896999645204) (lf 3522833) (lf 3522833))) (node (node (lf 14698111115) (lf 927848738104918074) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 7896125283639350624284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080994218402152652) (lf 12818251812) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3342661) (lf 801734195516096550) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 753720) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 8264843985735028801552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728709) (lf 1117024657037197356) (lf 1728709) (lf 1728709)) (node (lf 16577880279) (lf 778332) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973579) (lf 1116999920173121560) (lf 134156257230956) (lf 1140973579)) (node (lf 134702859460787) (lf 9297861658262689251352) (lf 134702859460787) (lf 134702859460787)) (node (lf 53332555702301) (lf 9150485880549023481910) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105591) (lf 846753701934104588) (lf 2105591) (lf 2105591))) (node (node (lf 10268876933) (lf 963877534318641198) (lf 10268876933) (lf 10268876933)) (node (lf 103916332548252) (lf 9150566928849641881624) (lf 103916332548252) (lf 103916332548252)) (node (lf 6912794663) (lf 9298167939321234718810) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 6979633188) (lf 3490079) (lf 3490079))) (node (node (lf 103914654638229) (lf 1080973872671359048) (lf 103914654638229) (lf 103914654638229)) (node (lf 99740291233317385788735498) (lf 9150593952646429409308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 778278) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 909834881834975270) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1253511) (lf 107212047745040) (lf 115461338054716) (lf 1253511)) (node (lf 1053944578863022218) (lf 8043564121643404345360) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134471) (lf 9298276001523035996206) (lf 14430134471) (lf 14430134471)) (node (lf 2056315) (lf 134153237332060) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 927831143905607708) (lf 13892968591) (lf 13892968591)) (node (lf 11437512781245968695318) (lf 7527055291976643887128) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1843297) (lf 8265060181606887161914) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 129751768203276) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159251) (lf 113262785364046) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 1116978477548273692) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 12818939916) (lf 7315742795) (lf 7315742795)) (node (lf 3457325) (lf 129749620293668) (lf 3457325) (lf 3457325))) (node (node (lf 10551960966120767406094) (lf 1008919577168183374) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 59929625469003) (lf 113261777895468) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986913395) (lf 105015306289202) (lf 7986913395) (lf 7986913395)) (node (lf 3342685) (lf 882798990016839722) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11476770955) (lf 981891930814890000) (lf 1062957271447568452) (lf 11476770955)) (node (lf 61026049810471) (lf 8043618164838932889616) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843401) (lf 981894682009878600) (lf 1843401) (lf 1843401)) (node (lf 2072701) (lf 846753699786424332) (lf 2072701) (lf 2072701))) (node (node (lf 1812111379) (lf 13087703084) (lf 1812111379) (lf 1812111379)) (node (lf 11584825526706189451290) (lf 7600878297068635340824) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1990885) (lf 8265123239698251857992) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1062930883167944724) (lf 3162371) (lf 3162371))) (node (node (lf 10805780629) (lf 900827140072210486) (lf 10805780629) (lf 10805780629)) (node (lf 13758931077) (lf 7527091322972686172188) (lf 13758931077) (lf 13758931077)) (node (lf 68727060930605) (lf 882810540257738772) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178813) (lf 111057654333476) (lf 3178813) (lf 3178813))) (node (node (lf 1318945) (lf 1117012567442522202) (lf 1318945) (lf 1318945)) (node (lf 1062962225558880396) (lf 918836583665713196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056519836713138) (lf 12818546744) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3228009) (lf 11409358890) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 1098981670956531768) (lf 1138823)) (node (lf 352291) (lf 7526956208386795044880) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 1008919572671741996) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664461493) (lf 1098986074036666436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112709673787531) (lf 918823944382414872) (lf 1098989367538188362) (lf 112709673787531)) (node (lf 133602945179827) (lf 8855446040869469945872) (lf 133602945179827) (lf 133602945179827)) (node (lf 1126021967331868874) (lf 1135026964945403994) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606910140) (lf 6936777489418304241676) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1243008891726479364) (lf 138549404860460) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8389107771) (lf 8265060162915189489688) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 9150593979034708475980) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 909808494763917332) (lf 3326229) (lf 3326229))) (node (node (lf 33537050976269) (lf 981891933633462330) (lf 33537050976269) (lf 33537050976269)) (node (lf 1477237857281687620) (lf 9150503880653881835548) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1957999) (lf 122609103093796) (lf 1957999) (lf 1957999)) (node (lf 3457353) (lf 1062942977795899430) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1220741) (lf 3539327) (lf 6980075576) (lf 1220741)) (node (lf 58827026571307) (lf 98965710536720) (lf 58827026571307) (lf 58827026571307)) (node (lf 14161584277) (lf 918833291707645998) (lf 14161584277) (lf 14161584277)) (node (lf 16577650871) (lf 1826920) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723147) (lf 107212853051420) (lf 134148204068956) (lf 5301723147)) (node (lf 134153036538034) (lf 837753097467297816) (lf 134153036538034) (lf 134153036538034)) (node (lf 12839366271999406604316) (lf 9150503894947532996662) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2056439) (lf 107761535320076) (lf 2056439) (lf 2056439))) (node (node (lf 12147990677) (lf 1008913530592428078) (lf 12147990677) (lf 12147990677)) (node (lf 138551150149788) (lf 9150666008041444212760) (lf 138551150149788) (lf 138551150149788)) (node (lf 66528037642343) (lf 9298240000213807661152) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 846770192460890148) (lf 3227941) (lf 3227941))) (node (node (lf 720662262378037388) (lf 927853684363739212) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129207314784459) (lf 9298275991627431346204) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 93464864161834) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342675) (lf 1062958370958917670) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1646725) (lf 107214464483344) (lf 134153036005436) (lf 1646725)) (node (lf 59926403964965) (lf 900818891184865296) (lf 59926403964965) (lf 59926403964965)) (node (lf 16577650839) (lf 1008906384169500726) (lf 16577650839) (lf 16577650839)) (node (lf 8255266907) (lf 1099008066416705644) (lf 8255266907) (lf 8255266907))) (node (node (lf 149534722342924) (lf 981891931620196380) (lf 149534722342924) (lf 149534722342924)) (node (lf 135252682399894) (lf 819754098428919832) (lf 135252682399894) (lf 135252682399894)) (node (lf 1585337444088922144) (lf 8855446063959214129210) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034785) (lf 9002956940865608237068) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429905047) (lf 123157383241824) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 8855220867485170778140) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 1004418175020449804) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 1062952873400696868) (lf 3162419) (lf 3162419))) (node (node (lf 1564833) (lf 1117005970372755534) (lf 1564833) (lf 1564833)) (node (lf 51132458639373) (lf 131953475846188) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896947) (lf 945860937054306354) (lf 7986896947) (lf 7986896947)) (node (lf 3440993) (lf 1062942977796014122) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11476885643) (lf 1116982327450206224) (lf 115462009143366) (lf 11476885643)) (node (lf 16040452267) (lf 8265042144118633463824) (lf 16040452267) (lf 16040452267)) (node (lf 1646745) (lf 927853685504589900) (lf 1646745) (lf 1646745)) (node (lf 68726792364093) (lf 945832893064970252) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570453523) (lf 109962102112300) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 9297978751853001097240) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 9150593976835685220424) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 765693307493105684) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 981891933365026870) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 7379535384781250838556) (lf 56630687948871) (lf 56630687948871)) (node (lf 110016824881924623630630956) (lf 1004413777510744084) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3375425) (lf 753700) (lf 3375425) (lf 3375425))) (node (node (lf 6509830173) (lf 1080987068958376032) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 1135009369000722476) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 12819333180) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3178861) (lf 93465468436522) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 11945836594) (lf 155653)) (node (lf 6509830161) (lf 1117024662070427760) (lf 6509830161) (lf 6509830161)) (node (lf 12322848423038629232654) (lf 1080973869248479276) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104933028083) (lf 1098983325056270396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 24740152582149) (lf 878287699444989976) (lf 108858631225414) (lf 24740152582149)) (node (lf 1974447) (lf 8043699229632225706000) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 1117004869854494796) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 76969572352012) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013723795) (lf 113262784528428) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 9297996766251510611992) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 8043708269816829296716) (lf 1925283) (lf 1925283)) (node (lf 3260685) (lf 81370034929684) (lf 3260685) (lf 3260685))) (node (node (lf 10537361555) (lf 1116999922186387510) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 7527172387765978988572) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104127639757) (lf 1004418175557320724) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522881) (lf 1098993765584617508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3506553) (lf 1098986069003108408) (lf 1335435)) (node (lf 1315106069726666786) (lf 8855121781696298680336) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12470512453668770955282) (lf 1008926169741606956) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 1004418179181199434) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 981891931351760920) (lf 129756465823826) (lf 702640716170477700)) (node (lf 133602945163411) (lf 810733705034432536) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555817037) (lf 1135039059573309552) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056863) (lf 9395699724) (lf 1056863) (lf 1056863))) (node (node (lf 99516339626131) (lf 878304193596047406) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 8855364980474223640600) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 8265105228598277226574) (lf 15906676933) (lf 15906676933)) (node (lf 3522841) (lf 129752305074196) (lf 3522841) (lf 3522841))) (node (node (lf 85837127537679366701088780) (lf 1135009371618508858) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663051) (lf 8265105201110486532124) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 12818546724) (lf 7449960495) (lf 7449960495)) (node (lf 3391821) (lf 458790) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 95668450910254) (lf 7453367414664683094076) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 927820693310373904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443285653) (lf 7527172397661583638574) (lf 16443285653) (lf 16443285653)) (node (lf 66528306077753) (lf 16375513183) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956871) (lf 819744752848519196) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 1008889885857513496) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 9298276005921082507318) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 111060070252556) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 1135002774548742190) (lf 5838675991) (lf 5838675991)) (node (lf 175930450870328) (lf 837755296490553372) (lf 175930450870328) (lf 175930450870328)) (node (lf 108807751488355205487820872) (lf 860285394758287372) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211559) (lf 97860293378084) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 1008918479804039244) (lf 270363) (lf 270363)) (node (lf 8634004080183119200394) (lf 1008901980485435436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723052) (lf 1004413778987139114) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359067) (lf 15838576678) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 900827137522073616) (lf 111063828348996) (lf 1138699)) (node (lf 59927477723173) (lf 1080962876280012816) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761481) (lf 927843789899939898) (lf 1761481) (lf 1761481)) (node (lf 16980598971) (lf 81373255860236) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187983) (lf 1116982328255512604) (lf 1187983) (lf 1187983)) (node (lf 1405189058262908952) (lf 981883685014552600) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942181) (lf 9150503904843137646664) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 1098955282677825548) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330428900450345598996) (lf 136351522775160) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97926681079912863791333380) (lf 927840489754443804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846250187) (lf 105013292859412) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 107759119400996) (lf 3359031) (lf 3359031))) (node (node (lf 1826971) (lf 1080981571400237142) (lf 1826971) (lf 1826971)) (node (lf 12249124504285601153036) (lf 927841584031383596) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662547) (lf 105015977410616) (lf 16443662547) (lf 16443662547)) (node (lf 3162467) (lf 9002857878166480322602) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 134152364916786) (lf 155659)) (node (lf 15100813469) (lf 1135043458626453624) (lf 15100813469) (lf 15100813469)) (node (lf 113813078204559) (lf 963882476215304236) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662517) (lf 13154115652) (lf 16443662517) (lf 16443662517))) (node (node (lf 24740957888517) (lf 107214464548888) (lf 13556842570) (lf 24740957888517)) (node (lf 1466419) (lf 8043708236831480463376) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 1135020367875637326) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719085) (lf 6567806579146423091212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161436819) (lf 119859854393388) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 8265042148516679974936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 9150548943038434689100) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 7748479269057321205780) (lf 3408145) (lf 3408145))) (node (node (lf 12550627475) (lf 900827140340645946) (lf 12550627475) (lf 12550627475)) (node (lf 7896134315035445444742) (lf 9150485866255372320796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127590605) (lf 1062954525352886292) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227973) (lf 129749620686884) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 111056849027128) (lf 1409392645)) (node (lf 30239724199943) (lf 810733704497561616) (lf 30239724199943) (lf 30239724199943)) (node (lf 16309248211) (lf 1080987063388209196) (lf 16309248211) (lf 16309248211)) (node (lf 16712130791) (lf 14093639762) (lf 16712130791) (lf 16712130791))) (node (node (lf 918820095354028164) (lf 1008913529116033048) (lf 16375513180) (lf 918820095354028164)) (node (lf 8929061900174174208146) (lf 8264843990133075312664) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398229021) (lf 7896107283534492270646) (lf 51133398229021) (lf 51133398229021)) (node (lf 909407) (lf 1062926485121597452) (lf 909407) (lf 909407))) (node (node (lf 99516339658901) (lf 927837191689322542) (lf 99516339658901) (lf 99516339658901)) (node (lf 139100906021045) (lf 9150548914451132366872) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274567) (lf 9298276019115222040654) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 1062930883168501780) (lf 3359007) (lf 3359007))) (node (node (lf 103914386186389) (lf 981894683016511560) (lf 103914386186389) (lf 103914386186389)) (node (lf 99739700883462732043010058) (lf 9150566931048665137180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 122608834625574) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 134148203675686) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 108864268189756) (lf 13355835527)) (node (lf 837765199679471754) (lf 1116971880478507024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 47834326425623) (lf 8043699246124900122670) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130805) (lf 1062972121699680338) (lf 16712130805) (lf 16712130805))) (node (node (lf 13892706443) (lf 900827138327379996) (lf 13892706443) (lf 13892706443)) (node (lf 30239992635415) (lf 810743600639229976) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827035) (lf 9150485882748046737466) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 115458116829196) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893319) (lf 109964250480712) (lf 10268893319) (lf 10268893319)) (node (lf 1597507) (lf 981870486713892892) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044872) (lf 846753702135431180) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3195179) (lf 458788) (lf 3195179) (lf 3195179))) (node (node (lf 221199) (lf 1135019267223158860) (lf 221199) (lf 221199)) (node (lf 51132458688581) (lf 102266661453868) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952557) (lf 945860936517435434) (lf 17248952557) (lf 17248952557)) (node (lf 3178845) (lf 97867943788586) (lf 3178845) (lf 3178845)))) (node (node (node (lf 5033517067) (lf 963859940119330832) (lf 129755526299716) (lf 5033517067)) (node (lf 11068532865973856010252) (lf 8264961079325340647440) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15101255833) (lf 1135009372759359546) (lf 15101255833) (lf 15101255833)) (node (lf 16846250171) (lf 76968364376076) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319057) (lf 95668450738220) (lf 1319057) (lf 1319057)) (node (lf 67624059232307) (lf 1135006072345427992) (lf 67624059232307) (lf 67624059232307)) (node (lf 106994141370981130044981282) (lf 9150512912042392404040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 9932406804) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268893333) (lf 138551552802940) (lf 10268893333) (lf 10268893333)) (node (lf 125907840344261) (lf 1116991674104348700) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941613) (lf 1004400583371014164) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 1062958370958917668) (lf 3391803) (lf 3391803))) (node (node (lf 1564815) (lf 1008926176385433690) (lf 1564815) (lf 1564815)) (node (lf 130305886822541) (lf 1116992771199516716) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315731) (lf 778296) (lf 16846315731) (lf 16846315731)) (node (lf 3342691) (lf 111062083518506) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3195253) (lf 945859281344233528) (lf 1204357)) (node (lf 1335331) (lf 6715299469142098378768) (lf 1335331) (lf 1335331)) (node (lf 1071978770998018190) (lf 1117004865827602476) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641205941) (lf 107764958068804) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 81000834017446539126980612) (lf 878304192119652376) (lf 9002956974950468698186) (lf 81000834017446539126980612)) (node (lf 11289920815357025861650) (lf 8855419019271705673744) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 1135024765922148438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975724) (lf 765688909446594572) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182728842672787832836) (lf 131954482479148) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548349) (lf 7600977376260437671960) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 9150566957436944203852) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 8707745989688981749780) (lf 3178773) (lf 3178773))) (node (node (lf 14698373275) (lf 963872585778118714) (lf 14698373275) (lf 14698373275)) (node (lf 1646665) (lf 8043699236229295472668) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416012) (lf 105015977410596) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3162439) (lf 93462246801446) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 852024) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 9150287701274697891856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 2007251) (lf 1135039055815114796) (lf 2007251) (lf 2007251)) (node (lf 16577880247) (lf 1826908) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 1134996726496591896) (lf 1062964968028864594) (lf 3154255887)) (node (lf 134702322573461) (lf 783709901133545496) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057693) (lf 9298059833138968330294) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 846753702739410956) (lf 2105583) (lf 2105583))) (node (node (lf 12147957909) (lf 981880387217866798) (lf 12147957909) (lf 12147957909)) (node (lf 138551150198964) (lf 8855446045267516456984) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040911047) (lf 9298239996915272777818) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 129749620146212) (lf 3522847) (lf 3522847))) (node (node (lf 103914654638221) (lf 1080973874818842696) (lf 103914654638221) (lf 103914654638221)) (node (lf 120410416455883) (lf 9298167905236374257692) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 1826854) (lf 16040911055) (lf 16040911055)) (node (lf 3227987) (lf 13153894438) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1646727) (lf 783715955024183312) (lf 12617220156) (lf 1646727)) (node (lf 8633913991695749628042) (lf 9150368766067990708240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134423) (lf 837769598329110582) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 129755190755432) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 927848736091652124) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 104465887019158) (lf 8264925054926368129048) (lf 104465887019158) (lf 104465887019158)) (node (lf 1585337444088922204) (lf 9298077849736501100602) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067553) (lf 134149814779916) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642899) (lf 117660831875158) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 1134992876326191132) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 9396019212) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 134148203675684) (lf 3359023) (lf 3359023))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 1319067) (lf 1319067)) (node (lf 51132458688525) (lf 117659824472108) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255348851) (lf 860290894866645042) (lf 8255348851) (lf 8255348851)) (node (lf 3318163) (lf 11408965674) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624254603) (lf 1008895936393117712) (lf 1098986069003403332) (lf 13624254603)) (node (lf 1360147563759878158) (lf 9150422809263519252496) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 2040033) (lf 1008916279774150728) (lf 2040033) (lf 2040033)) (node (lf 68727329366109) (lf 882782497342259212) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3422724115) (lf 100066497314860) (lf 3422724115) (lf 3422724115)) (node (lf 11585104750433446281258) (lf 8043600154838469885976) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1876163) (lf 8855419050058031251528) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 81367618863124) (lf 3187075) (lf 3187075))) (node (node (lf 10805780629) (lf 927848737836482614) (lf 10805780629) (lf 10805780629)) (node (lf 8412634141899923931268) (lf 8264961085922410414108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129722466349) (lf 1004410478975811604) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244349) (lf 1062960569982205988) (lf 3244349) (lf 3244349))) (node (node (lf 2214830105) (lf 1135026963804553306) (lf 2214830105) (lf 2214830105)) (node (lf 129756131049612) (lf 1008908577555300396) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007157) (lf 134155384815672) (lf 2007157) (lf 2007157)) (node (lf 3260777) (lf 129753781469226) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 909834881834975288) (lf 1204359)) (node (lf 417827) (lf 7600743184681767469072) (lf 417827) (lf 417827)) (node (lf 50033618214931) (lf 1117005965339246636) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549813) (lf 1099000917779185732) (lf 16980549813) (lf 16980549813))) (node (node (lf 112710479093899) (lf 918841536568459288) (lf 1062960569982451786) (lf 112710479093899)) (node (lf 102816485367955) (lf 9150593946049359642640) (lf 102816485367955) (lf 102816485367955)) (node (lf 999919527894007962) (lf 1080987067951743072) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1139548161054703804) (lf 97865930522636) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1243008891927830532) (lf 98967724777518) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 68723570860077) (lf 8855355973274968883224) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564549) (lf 9298167931624653324364) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 8707773011286746021908) (lf 3375385) (lf 3375385))) (node (node (lf 51129237020685) (lf 1008908582051905594) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490512069) (lf 9298077833243826683932) (lf 13490512069) (lf 13490512069)) (node (lf 7584211051) (lf 1564708) (lf 7584211051) (lf 7584211051)) (node (lf 3162443) (lf 11945787430) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1613957) (lf 89619861889040) (lf 129749620588600) (lf 1613957)) (node (lf 58827831877675) (lf 819734300642869264) (lf 58827831877675) (lf 58827831877675)) (node (lf 16443400341) (lf 1008905284255219758) (lf 16443400341) (lf 16443400341)) (node (lf 9150697582724241866934) (lf 15839256684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154239495) (lf 783715955829489692) (lf 1099008059235991656) (lf 3154239495)) (node (lf 1098981675319574676) (lf 900803493190008856) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12839492374438441861148) (lf 9150512902146787754038) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056431) (lf 882782498953134092) (lf 2056431) (lf 2056431))) (node (node (lf 12147925125) (lf 1080959579020197934) (lf 12147925125) (lf 12147925125)) (node (lf 1564859) (lf 9298239960631389061144) (lf 1564859) (lf 1564859)) (node (lf 66527500755017) (lf 9298276029010826690656) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260709) (lf 11408850980) (lf 3260709) (lf 3260709))) (node (node (lf 846764701413228692) (lf 927853686511222860) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 120410282221707) (lf 98967723819052) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 860290894329774122) (lf 1974385) (lf 1974385)) (node (lf 3359063) (lf 13556596774) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1253521) (lf 819744752043212816) (lf 1062952873400959036) (lf 1253521)) (node (lf 33538124898317) (lf 918833289694380048) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804116164807) (lf 1080963978207559734) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 666609713080860684) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 1008895937198424092) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825655833) (lf 900818891721736216) (lf 3825655833) (lf 3825655833)) (node (lf 17248821409) (lf 9150593969139103825978) (lf 17248821409) (lf 17248821409)) (node (lf 1056889) (lf 76972794019852) (lf 1056889) (lf 1056889))) (node (node (lf 7896026202252887867526) (lf 123158390014048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1728707) (lf 819754098697355292) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 105012756447244) (lf 15906726091) (lf 15906726091)) (node (lf 3195187) (lf 1098981670956531748) (lf 3195187) (lf 3195187))) (node (node (lf 1826977) (lf 1135020366734786638) (lf 1826977) (lf 1826977)) (node (lf 59928551661581) (lf 136351522422828) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 1004418177570586674) (lf 8255332403) (lf 8255332403)) (node (lf 3473761) (lf 7453331375972059414570) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13624369291) (lf 1116999919636250640) (lf 13288407110) (lf 13624369291)) (node (lf 16040452239) (lf 8855337954478412857360) (lf 16040452239) (lf 16040452239)) (node (lf 2039961) (lf 963882482523619404) (lf 2039961) (lf 2039961)) (node (lf 114852675792889672658419804) (lf 76971988254732) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10134659219) (lf 109964249595948) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 7379535382582227583000) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 9298167929425630068808) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 801722103706828820) (lf 3318163) (lf 3318163))) (node (node (lf 3959660571) (lf 1008906383028650038) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 7527109337371195686940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016382146554406048989228) (lf 12819005460) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408193) (lf 852004) (lf 3408193) (lf 3408193))) (node (node (lf 2214797329) (lf 1117015863829921888) (lf 2214797329) (lf 2214797329)) (node (lf 61028197556295) (lf 918844280247222316) (lf 61028197556295) (lf 61028197556295)) (node (lf 1675407239156768882) (lf 14966816828) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3195245) (lf 1062942977796309034) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 107764085456946) (lf 286725)) (node (lf 794657) (lf 1135039058432458864) (lf 794657) (lf 794657)) (node (lf 12322920488879339945998) (lf 1117002666804314156) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905641320629) (lf 1004411581708681284) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 24740957921293) (lf 89620398571544) (lf 1062958370959097926) (lf 24740957921293)) (node (lf 16174669969) (lf 8265060158517142978576) (lf 16174669969) (lf 16174669969)) (node (lf 51133398278219) (lf 1135019268364009548) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 846753699786440716) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161207443) (lf 117658683621420) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 7527172385566955733016) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 8265069198701746569292) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 7305757411287486660628) (lf 3293453) (lf 3293453))) (node (node (lf 10537361547) (lf 1135007172595253302) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 8043681221830785957916) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091621) (lf 105013293318164) (lf 139104396091621) (lf 139104396091621)) (node (lf 3547567) (lf 6980075556) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3539321) (lf 13288128568) (lf 1597579)) (node (lf 10773348923200854310916) (lf 9150269686876188377104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698602707) (lf 1080983764853276716) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 1098989372571549770) (lf 8121147447) (lf 8121147447))) (node (node (lf 7526974222789667537028) (lf 1008889885857439768) (lf 134154512400466) (lf 7526974222789667537028)) (node (lf 6863008549520194945170) (lf 6715317487938654404632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057755) (lf 1135043457619820664) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 945832893065134092) (lf 1007735) (lf 1007735))) (node (node (lf 10537312403) (lf 900815593925050414) (lf 10537312403) (lf 10537312403)) (node (lf 68723570745373) (lf 9150512885654113337368) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 8265123242996786741326) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 134150351650836) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280084) (lf 1135014320964337722) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033081294923) (lf 8855401011470265925660) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 129755190755364) (lf 7449731119) (lf 7449731119)) (node (lf 3490125) (lf 115454224302118) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1171591) (lf 109964249595939) (lf 107764756545596) (lf 1171591)) (node (lf 102816082649227) (lf 981863889644126224) (lf 102816082649227) (lf 102816082649227)) (node (lf 134154513055892) (lf 8265042160611307880494) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872528070710259515496) (lf 16376389748) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11745239183) (lf 878301993364799516) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 1080947480969183256) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 7527172404258653405242) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 7748542315054057996300) (lf 2023615) (lf 2023615))) (node (node (lf 5838659603) (lf 1135014320159031342) (lf 5838659603) (lf 5838659603)) (node (lf 1441222253529727008) (lf 900805692213264412) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 13282196226605860044900) (lf 1004400582834143244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 11945787428) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 1080976071694614604) (lf 270359) (lf 270359)) (node (lf 8634058123378647646346) (lf 1116988373152940076) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723048) (lf 12819185706) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3391835) (lf 16375513126) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2885787659) (lf 918823943845543952) (lf 115461874925636) (lf 2885787659)) (node (lf 59926403915789) (lf 1116991673299042320) (lf 59926403915789) (lf 59926403915789)) (node (lf 2040023) (lf 981886985428484154) (lf 2040023) (lf 2040023)) (node (lf 16846315739) (lf 7748299120674179547148) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805715085) (lf 1116999920441557020) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 1008905282778824728) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 9298077857433082495048) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 9003074034455920082956) (lf 17249050865) (lf 17249050865))) (node (node (lf 1261038683667218452) (lf 136351522422851) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11953940559313576148996) (lf 981883685282988060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250155) (lf 122605478903828) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 1062957271447273508) (lf 3424567) (lf 3424567))) (node (node (lf 1237135) (lf 1117010368419266646) (lf 1237135) (lf 1237135)) (node (lf 130305886871749) (lf 981884780365135916) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 107764957872184) (lf 16443662515) (lf 16443662515)) (node (lf 3228003) (lf 107763548586026) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 945853785262669874) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 5756068777307456864272) (lf 15100813465) (lf 15100813465)) (node (lf 1071978770998051014) (lf 981896874993221676) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028069) (lf 14966882372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 42334217805837) (lf 819744752580083736) (lf 129755928952906) (lf 42334217805837)) (node (lf 32439284424723) (lf 8265069165716397735952) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626072694811) (lf 1008923976355545174) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719037) (lf 765688906225369100) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7748434236364146507923) (lf 123156241842220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 8855337958876459368472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 9298122895628379537484) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 846758099980615700) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 918836589504331834) (lf 14698111123) (lf 14698111123)) (node (lf 8486430125394151096454) (lf 9298059818845317169180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298240007368016167116) (lf 1062972117538930708) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260741) (lf 134148204068900) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 111057654333496) (lf 2483134469)) (node (lf 56628540203047) (lf 7379400270195359711248) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698569875) (lf 1117015860944044076) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 14966997074) (lf 16712130775) (lf 16712130775))) (node (node (lf 918820095555379332) (lf 1080971123154092056) (lf 15838576744) (lf 918820095555379332)) (node (lf 8929061901273685835922) (lf 8855139800492854706200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 8265042165009354391606) (lf 68725718605853) (lf 68725718605853)) (node (lf 14093889000144529899614) (lf 1098955282677432332) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10537345173) (lf 927848737299611694) (lf 10537345173) (lf 10537345173)) (node (lf 139100906021021) (lf 9298122867041077215256) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 8855446081551400173658) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 93461307244580) (lf 3408159) (lf 3408159))) (node (node (lf 103914386186381) (lf 1008916278633300040) (lf 103914386186381) (lf 103914386186381)) (node (lf 99740291179273090748661770) (lf 9298140883638609985564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 122609103093798) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 12616957990) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 878287698908119056) (lf 909830484996472892) (lf 13355901063)) (node (lf 1053944579064422562) (lf 1134986279256424464) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12618104422856248672278) (lf 8265060175009817395246) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018101) (lf 1098993770618060882) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745222791) (lf 918823944650850332) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258023) (lf 6715398552731947221016) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 9298059835337991585850) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 9395994636) (lf 2105473) (lf 2105473))) (node (node (lf 12282175639) (lf 112162266964044) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 1008892084880769052) (lf 565315) (lf 565315)) (node (lf 13282196226605860028488) (lf 882810539720867852) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3375405) (lf 6174474276) (lf 3375405) (lf 3375405))) (node (node (lf 188431) (lf 1135019269370642508) (lf 188431) (lf 188431)) (node (lf 59928551710789) (lf 109963242962988) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663541484) (lf 1004418177033715754) (lf 140753663541484) (lf 140753663541484)) (node (lf 3244381) (lf 8707664936990316838954) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9597722763) (lf 963877532305375248) (lf 134153572876356) (lf 9597722763)) (node (lf 1433647) (lf 9150404794865009737744) (lf 1433647) (lf 1433647)) (node (lf 14430052505) (lf 918844287226576968) (lf 14430052505) (lf 14430052505)) (node (lf 16846119099) (lf 765688905285795852) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 107214061027372) (lf 1204243) (lf 1204243)) (node (lf 67624059232299) (lf 7379517368183718068248) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 8855401035659521736776) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 81370034765844) (lf 17248952545) (lf 17248952545))) (node (node (lf 10268893333) (lf 837769597188259894) (lf 10268893333) (lf 10268893333)) (node (lf 15369576645) (lf 1135006072613863452) (lf 15369576645) (lf 15369576645)) (node (lf 62129722712141) (lf 105013293023252) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473723) (lf 13556596772) (lf 3473723) (lf 3473723))) (node (node (lf 1826959) (lf 1080983768276009050) (lf 1826959) (lf 1826959)) (node (lf 129756131049668) (lf 1135007169977434156) (lf 129756131049668) (lf 129756131049668)) (node (lf 16846315699) (lf 1826872) (lf 16846315699) (lf 16846315699)) (node (lf 3178857) (lf 8707773023381373927466) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 103360267518008) (lf 1335429)) (node (lf 303139) (lf 6862873421732043227152) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 1135019264605519916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114357) (lf 107764958167108) (lf 16712114357) (lf 16712114357))) (node (node (lf 81000834017453136196747268) (lf 900809545872900120) (lf 111057654480970) (lf 81000834017453136196747268)) (node (lf 102816619602099) (lf 9150566924451595370512) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825607806998102042) (lf 1008926175378800730) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872513900345131196) (lf 8707628891700623392780) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1243008891927830546) (lf 136350381572140) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 4094124077) (lf 7896125281440327368728) (lf 4094124077) (lf 4094124077)) (node (lf 7852630117) (lf 9298140910026889052236) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 108861583835156) (lf 3277077) (lf 3277077))) (node (node (lf 8043618171440365453450) (lf 963877535123947578) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 8265060165114212745244) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135037413930598604) (lf 122608700391460) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293511) (lf 846770192460890150) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 15838576696) (lf 4630814725)) (node (lf 1400875) (lf 9297861653864642740240) (lf 1400875) (lf 1400875)) (node (lf 1728661) (lf 1135043453861691436) (lf 1728661) (lf 1728661)) (node (lf 16577781975) (lf 1564776) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301739535) (lf 1135014318682636312) (lf 1098993765584797778) (lf 5301739535)) (node (lf 134702859460757) (lf 98966247407640) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725718491165) (lf 8043699250522946633782) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105567) (lf 8707709956493916209164) (lf 2105567) (lf 2105567))) (node (node (lf 99516339626117) (lf 981891932828155950) (lf 99516339626117) (lf 99516339626117)) (node (lf 138551150198940) (lf 9150593950447406153752) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 9298276025712291807322) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 801734195516096548) (lf 3178789) (lf 3178789))) (node (node (lf 103914386137229) (lf 1117002671837872200) (lf 103914386137229) (lf 103914386137229)) (node (lf 129206509478091) (lf 9150666010240467468316) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 801734198536060970) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 1062957271447273510) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1187973) (lf 878297594512916496) (lf 12617318460) (lf 1187973)) (node (lf 33538124898341) (lf 819754097892048912) (lf 33538124898341) (lf 33538124898341)) (node (lf 16577650887) (lf 900819993112412214) (lf 16577650887) (lf 16577650887)) (node (lf 8389615675) (lf 134153237332072) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 963877533110681628) (lf 1187857) (lf 1187857)) (node (lf 135252682399922) (lf 8855220865286147522584) (lf 135252682399922) (lf 135252682399922)) (node (lf 12987084341976450695200) (lf 8265069188806141919290) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056893) (lf 945832893736435724) (lf 1056893) (lf 1056893))) (node (node (lf 12282159239) (lf 119858848358490) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 7379481341585722294300) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 14966423564) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 12616957988) (lf 3408175) (lf 3408175))) (node (node (lf 1319063) (lf 1080977171206242382) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 119858847760428) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 882810542271004722) (lf 7852679251) (lf 7852679251)) (node (lf 3375457) (lf 93464662835242) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11476787339) (lf 1008913528579162128) (lf 111063962566726) (lf 11476787339)) (node (lf 1360147563759845390) (lf 9297996761853464100880) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1843353) (lf 1080973873812209736) (lf 1843353) (lf 1843353)) (node (lf 68727329366077) (lf 909804095509135372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570207763) (lf 102265520603180) (lf 5570207763) (lf 5570207763)) (node (lf 11585104750433446281242) (lf 8264961083723387158552) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1876131) (lf 9298140907827865796680) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 9932423188) (lf 3219847) (lf 3219847))) (node (node (lf 1253525) (lf 963877534855512118) (lf 1253525) (lf 1253525)) (node (lf 1630279) (lf 8855256896282189807644) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 1004411578487455764) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277117) (lf 1098989367538040868) (lf 3277117) (lf 3277117))) (node (node (lf 2214830097) (lf 1135026965952036954) (lf 2214830097) (lf 2214830097)) (node (lf 1062962225558880396) (lf 1080966172666970156) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727597867123) (lf 882810542942093372) (lf 68727597867123) (lf 68727597867123)) (node (lf 3309929) (lf 134151828045866) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 13153894456) (lf 1335431)) (node (lf 1400995) (lf 7895891089861657165840) (lf 1400995) (lf 1400995)) (node (lf 12470512453668972421186) (lf 1135020364117164076) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443547829) (lf 14966898758) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321394720901) (lf 927848735823216664) (lf 1098989367538286666) (lf 86321394720901)) (node (lf 133603213615283) (lf 9298167898639304491024) (lf 133603213615283) (lf 133603213615283)) (node (lf 1126021967331868826) (lf 1117015864970772576) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609204256956) (lf 846753699786588172) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 86321931657363) (lf 107214464729134) (lf 86321931657363) (lf 86321931657363)) (node (lf 68723570860061) (lf 9150503878454858579992) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 9150666036628746534988) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 115458653700116) (lf 3408153) (lf 3408153))) (node (node (lf 51131384569877) (lf 1008913531397734458) (lf 51131384569877) (lf 51131384569877)) (node (lf 13490512069) (lf 8265069172313467502620) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 778276) (lf 7584211047) (lf 7584211047)) (node (lf 3244363) (lf 103358120001574) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 107212584542232) (lf 134148203970616) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 837748699420786704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 2007237) (lf 1116991675312308270) (lf 2007237) (lf 2007237)) (node (lf 2039929) (lf 15838576735) (lf 2039929) (lf 2039929))) (node (node (lf 5301723143) (lf 878297595318222876) (lf 5301723143) (lf 5301723143)) (node (lf 134152566751380) (lf 918817891967926296) (lf 134152566751380) (lf 134152566751380)) (node (lf 12839492372788972978204) (lf 8855446061760190873654) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2056415) (lf 8707745985290935238668) (lf 2056415) (lf 2056415))) (node (node (lf 6641530511650192507012) (lf 1080971124630487086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564855) (lf 9298275989428408090648) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 9298276037806919712880) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 93464662720548) (lf 3309861) (lf 3309861))) (node (node (lf 846764701413228684) (lf 963882483530252364) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 120410416439435) (lf 900815587817930796) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 846770194809847850) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424599) (lf 1062960569982205990) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646737) (lf 878301992559493136) (lf 1062952873401057340) (lf 1646737)) (node (lf 59927477723179) (lf 927840488949137424) (lf 59927477723179) (lf 59927477723179)) (node (lf 118211661586583) (lf 1116992775226589238) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 666609714423037964) (lf 16980599027) (lf 16980599027))) (node (node (lf 149535729000462) (lf 1008913529384468508) (lf 149535729000462) (lf 149535729000462)) (node (lf 8120639543) (lf 918833290231250968) (lf 8120639543) (lf 8120639543)) (node (lf 140752589668512) (lf 7600977402648716738632) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657969249) (lf 1062926485121892364) (lf 8657969249) (lf 8657969249))) (node (node (lf 1253401) (lf 131953476264048) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 837768497206870044) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 105012756545548) (lf 15906726059) (lf 15906726059)) (node (lf 3277107) (lf 909834881834975268) (lf 3277107) (lf 3277107))) (node (node (lf 1269911) (lf 1135020368882270286) (lf 1269911) (lf 1269911)) (node (lf 59929625468941) (lf 138550545711148) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 105015306584114) (lf 7718199347) (lf 7718199347)) (node (lf 3490145) (lf 103365502009386) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13624500363) (lf 1134996725959720976) (lf 129755660517446) (lf 13624500363)) (node (lf 131403384971407) (lf 9150485859658302554128) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950537) (lf 981896881033134156) (lf 16711950537) (lf 16711950537)) (node (lf 114852675792889672658419772) (lf 76972793561100) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10403094675) (lf 112161125400620) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393267) (lf 7527109335172172431384) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 9150666034429723279432) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 846758097833099284) (lf 3326211) (lf 3326211))) (node (node (lf 6107144219) (lf 1008913531129298998) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 8855274910680699322396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824868412175078228012) (lf 9932890132) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3440961) (lf 15838576676) (lf 3440961) (lf 3440961))) (node (node (lf 270361) (lf 1117015865977405536) (lf 270361) (lf 270361)) (node (lf 43435743043599) (lf 927851479636181036) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675405039932162148) (lf 1004418178241675324) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3244397) (lf 1062942977796407338) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p34370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bec00746f38de6003a8e6c3f9078d125e262849689271314249444f898e113a228c4c708a110162648404880713242014409899210221d6c35307590ec61a983b087570d4c1d5442586aa109226bc4c309ad135626184d4a36f087c8db51b1899a46c28e5c2072359468e19e91a2a1e313348785197843e465a895c33d2255472610284d8a2671b8c89951818aae46028abc35b22ad45661ad9158a2bb17c48ae513b86b644ea882c34f220908ae28d822aa2070884881514b86b6452a1bfc35106fd43de1ab90f685030d04140441789a2105a126c21f0499094610f8250849f087c127437586ae0dd224dc4cd09350f261ad83c887870d6c1e143c186b60f02208c4d10821103e268840e882b134420a42d7867e0b5a16dc33f05b50c4e19e8312861b0cf4186430b867a0c2a129c21f04a50a9e11082a685570884155443186ba10c21c8c35907211186267846085ab0cfc16a42d9867e0b62157c221055d0aa611082a8855b08841564255843e09521c9c35907250e3e1ac838e87170d641c5438d86b20e321e2c35b07890f1e1ad83c6a38f16b486744a3899a128a24fc4cd093d1276266849c8943133425050c586b6431226fc4cb09bd462e10f918a838708840e1510b867e442a8e2c7db0e432084390472f8e5e074a8e1c03506cd47068bc8366a37f03dc8ca51bd89f618823e1c7e10f851d9e4108766a37717fc1b391b98f2220628dbc27900ee09428dac719103146ce2c085870a1546c60c990f0a35f0884332865f055d033e06780cb00550d9e1a78366a35b130c37184d6a357198c34c51a983f20c640be81a6a34f07ec3f181a70e571e1c39551a5840e46628d1c6650619136e26184daa34316ac2d4850aa33f0cfc0a782d4a33b1f6c40fc821103d466e35986bb0d2946561a78035023245e41b34b81a32a2e0418b8b52a333130c37184d7226a0d228cbc35b0ad2142a8cac32106322fe28c9c03f21dd0c3e19e830e85270874149512b8cca0c3a3cac6e722551d563ca8754a32302d413b4311867a0c428c7c33d0cca0c428c6c189037d462e2b4807f04a54626289854a847f086c033823ea30f16dc2d9850aa30b086c033824498bf29e45c2808717f92b6e56d82dd05c6317a56dcaeb05be2b6a690cd131a42129c68c518380620da28c0c21b00da09121b4c51906d11e463ea8790a2ff43e408c47198faa1c628bec5230d2618828bdc34f07b6067488290e722f31e4c38dc7790e3545de27c84fb0ce1104e26580c9082545d63ee870f901a1c3c06f51738b4602d413a51718daa081c8b7c323069145b62d185730b8945ae36b834689b3130c36f84d8a2d3145c33b857ea2cf146c2aa821b00ce08ac12190e50e6d459605786e50d99458e140807901a60f128b0c06d04851d6e414875aa2bf457c2b985751a39457e6088571186145760868430a2b70d6402680d307250a9601590d7054a0b628acc0750785455e0c581870785455641a8754a2a7130c26c81a522a31f64393c82f0e4d453e36f84c30b4210242e3914d8f2a1ea2057c6610cbe142a055c0ab002602ba8a5c075078945268a3906d227e41928a3d14707a20f3c7695147a11e0f747625145839a03728a1c6630d3545060bf8494a27f0f5c1e78ebaa27b168c2e350c989a2034c864513b80ea0f1a89cd13920da0f6c769513987b20f7c75d51379d9e42ac1ee9068a26b1e0c3efc7e10fbd44ce103834aa26300fc07e802aa25f19740c182f6a25b0cf4336912b8b521b32894c6110d31070e2f8810d055507060e081d50385439e07a811a8fe31454114437f8a6601141bf46f78f161bdc3f890e6a24f199436651258ffe1cea891c67507be15fa1b0c34f06c1448633a86008457085c01782670455447e2a9857ca23b00e488dc0e90151446610b82570455445e1a78368a22b1554130857ca2270d942bf91118f1a1ffe40e87fe81ff06d407f510f8cee180237ec7910dfa443639f90c08df31be440b8600a21718ec0ad82d88f3b1e744148788a213067404b51078f3a20a439b42278062086c12c8521044d05ce0b9816d03e1441628e803506d1440e2f7866f0559440607b811aa1ff147c11550fd86aa175c07b8424a1f7046c87cc73d0e2f200c38b50f780820dd287ac64b21e71c8c3f08824a1e3198c24f50ef80e60292875c35b21d543b62a983d30afd43ae2b4807f0789439e274854a8e8704fc01180fd01ff03ac05240fd81fe03f40f840018a5e00042a590e70e8543262dc84129e7f13442dc84168d3f097c79f469d8d3a1ac434f47fb84420ad4864474989a2104a380c7010e911e5e3ea87968e971fec3a550e98d5e171c4198795906a201237ac8290f39001e37a87948003001c000852f0465439e41487eea1cb20a43a550e382a207c23dbc6f90f6d0df6296837c90571bdc3f8475f8df21d7a3a2c74510561d723fdc8290ff543864158744a1bf1d14415874ca1bb20a43a150db8a5e152a86cc0e10b331f740acc80d0e1d05560aa8159005516562cc84f10b29435e0ab8153005543560a6814b0055434e331818b093d434605a80dea19f13341da8412a19b014402b802aa197021c06c50c98202179c15550c783ae077c0df501da03a40841e8902ca03b0f541ed901ca18b061c0c583c6a18707640f081bea183085c1134363869e0d8a85fc207068d) (ReplayFast.packedGroup 6 0x137a8a8c55f049d2bae575828922a1438e26790e2a51b1b5c948515195d6454494692938dde47aa948c3490d06205c3be528f8406022c926528d94ce4a3464f479b8f361f72095c12b023e00aa946c205062a4812945c23905f14a268e383b501a2033424e842f00554a1e3df8450a50b0a0c61f4aeba50a45445758c938dd247aa575cca71926299c1418c3f19460c545ee883b10221e1490681ff00ba2baa649c2031946329c3699151250a0834265831517ba15cc19a920d067a06243bf87810f7e202c26f883b0b8a1ad461f86ab0b42322c069841503e2118c1bb814108a2324a942cca3062a327c36f820724064832941c6632503062c90e527d840a49de26d91c502d149c605181390375454693b8ca30512299c1428c3f016a2db40fc833b0666199419e8bdd010e454464f86e909960c544b48965249e0374351870b02b245543d4878104ea0d0c11b927d190a02ac9388c8b0b5a1b3426f8ecf03aa076410784ad0626105456d8c99054614dc87891b324ff10d434a52718cca49c293ec6e90b16137c0eb820f15b60b6c93dc6c30b9d49de19d9151193e49dc9398a66a4f3168c93a5277862a2db40fb92110f061c445ee808701c1491641587fca2a32db418a81fb22a2328c144828517ba299c61f920f810e1b8c927515196da07ec19d8315241e32148a88a6705060ccc61f86650b4648448cc878309521ebc64c9245032a322c25080c123a70e94203515196da1b7c19d920f190a07ec18a9151095232643318bdd010e474a934c08724d145465b6831522a22f7293ac6e1249149ce37491eea4e3101c1d283a7248632628e9c333249a49148e9526f8e821e4a936c0e124d7166426d5269816a08e406e917324cf45543855265868e498e8f48168a4c3435c16d525f8182102292ec57322cd496e25a9150a4b307e425a9198894719bc251515183f6021c8e491510fba07340ac80dca4af0de492ac62902921142929c14f05b147ee2d091faa4a30e941fa524f816a49361a4920901b9492e2d19249a422491e8f885c4a48b0ed4921c19509411cae3958830a483099c749523f8306197417c523d8c121a5291dc2a105a948e61da8c98a46f0dac1f95235829e0b6a919c3830a1548c61288312a28b45140d4522f8dde47ba916d209069148ae0a28168a4531b5c1a4522783161282912c5a1080d488e0c48334a443195424a521f8ed6444a90ac5a1242a30fa90ec3b50941486e28d826704564866892857ea2a307ec8a85217841204bc0dd52159916484e1da90c8a3db47b42e251e78cae20ec2d18239100a45543b591e704e91f2e1da8725832a19bc25045c98e4a1f2a2e1c5c90d46170a908c1f92419483e18a81fb09664662906c6e10691482e1b583f8a4131c443c15207840e4816371834924071e0c3ef84daa403133c21390d284db0d2413687530f0147fe3718348a3fb163430c8694a2a347248a881a8a3f702dc20351f98352454426b51f78cc612828fac5a106f210228f9c6a1069147c63c28810a3df084426f471f8e4e1c7a8f6d1e309b547ae10684dea3d31c8c3c151e7839a0be28f2c0b101bd478e3ef880ea2c7458c06f51e18f521c2a8efc463072147762d38276a3b7037c8b185c6a3b3135c34191d7902e1f628eac0a10375474e05b8c8a8e671e4439951d18dfe1f5a8e7c07700fe1d2286cc2050116436426b51bb808e01240f851838df61cca8bdd0d9239145b60e987eca2cf03742e291638e2620428b0c75104d9454e2d68414a28314748dd5137813a00aa894c5ad0b9d448e05b80dea2431b5488cc4b509ad444e11b82f8a21f04342f882ac8d0b205c3424743807e1d0a152c33f054943fe1a79112a1cf07ec8a950cb86b6458a41dc6d322d920e628b9120906f147c88748358a2e448a419d139226d20be0fb90ca905b0f748c147958cc21e521b4c34f06d120a61339166904300d48bd481d8aae4582406c4c522810df61a8837c8fe300cc87f47e18a3e44623eac2170fe103fe01c80fe8f9300d487342918dca44a210ec21d0521088e10b82228483086c120424584360912121c21b04850ece1a983b28f0f080c8684235843208d2118c219046108ce10c8232875f0d4c1d74229842e08a2112c21704490a5610e829486cb0d3c1b2442386aa108a20fc355083d10861aa8420892313142484495898a1252203c4c9080d1cb63c3872c8f0b1e1c3c247258f0e1c92389c7870e25074e3f081d28e531f8439447a78fc21e9a3d7c7e10f5d1de63f087c88e231f8438847238fc21c8a007c779001d1d063bc87408e131de438447638ef21d8a37dc7d50df51c1e3ea87068f731f543dc480b901a202a3d6c80d0f591e6e406879a8ea720343a947bf90421efa3ccc8210f31205e417882c8f8f20bc3e347a5905e1e923b6c82f0ed91d4641787508fd320d43f446ff906a1bfa3e2c8350f891ef641a87bc8f5320d43d4476b906a1daa3b2c8350ec9200e40188168fa3200c3e8477790061dda3b4c8030ed11f3e40e87ce8f3f20743cf4775903a1dd2381c81d0e051f9641487e48de720a437947b390521eca357c83b0d5d1fb641c86ae8fd720dc35747e990661aba276c7e909d91f9e3f384ec8fcb1f9427647358fda13b2399c7eb09d9074e39981d28e631cc40e9472d8e6a074a37fc72d03a5003e37f800e8df7)) (q (ReplayFast.packedGroup 6 0x12941d3908aa6631b8c995532f840a4b72996c36b088d4cae10284daa5330c9c11c9298a6530514312844ea64f1d0439a5325851a17d41605323894e3452990d0d700560a6416c513180e6087c898515fa642457c61651f983f605fc25491f8a62b0b8498a5321a2be34ec2bb8d18a63f129c25a8b4ca63b056c230531b8caa476298cc20102d14c5e3128648a62b050c9855313830a06e2083c10b020e07c2988c5750ae230da5d7c4b1096612945d7530f88aa111a986c1bf231a061c129530b8db649de1009276a6131b5c32a84ab25214c1e19e818903e148e606885ad24714c160c483108777062c1dd84a0a4e349c4969802a92d309442d88968a60716e40698414a47f0c5c11c923ea60306cc07e52ff85f24bec1a451ff840e08e418b865d030647fc97ec2f925f71db43be52f980e64bda64fcc9f06c94bde2af8250a58b0cbc9625233840e47fa3a7c239062e09ac3a7875322aa1e0413a86a3069147f60c4912a885b0dac33183b512ca47f424d83ef03c210b42c2923308214b1e3f492c6a28b07dc38887292289448689092f58b32037296ac6df040a4b52099c123026600aa964d2c901b94bce10292f1a4d6037a977c03901494746261814523a2136a973d2e7031e0a9a976c5230c414b9e0e192e705514bae2b38252a5d319543415103855a440c2f8849ea5cf17bc24f52e58076018a971c15305a920ee05a916310751eb63d687dca5b70b5431a82aca5a7061409381baa5a3040415351d789ae475c34052cf8862111a8ecc6d523b14b061ae835b093945ce11c9172a26f06240de414d83be05340a5921724e244da959c3bd250f064c2505263803a04fa90ec3b524391c7e38f81a28f574a1c3d5472d8e5a1ec2925d1e101bd487635886b51bfb12840f0874899b3195c32a8cd88e571cac0d44ca7807e0292651c7090f25327e2a58c9990561e2a642d263069531ae19e92b297bb00ec8dd802a96db0c8496f4aeb8e421dfc1a549698ad21d224b2c6632439258e4b189650512328a4b2cb6d194e324c64f89632582028464280e3013e02645ee820b15d625a44b285751bfa0c5c635833d031244ac8c7924b094a326426690d3259e07c2925d0ab0abe0a0c1284dfd92c62db496080a1190a329c6498c9f04162bac6fe91a5094a32640c590d3086e06f2653c96316da4b040508c8517ba2bac653832324954b065b6896304162bac4b4896525a206fa956c2072559485612b8e78987f111434e4b6d987e2db44b19215190a2f7496080eb25a64a1464f52d383f64b4a960cbdd242a32145b6808f15d60c8475852858dd2137a90acbdd16da0c845ee8b6d12c630fc9398c9f03f62bac8cc84a91932198c90a92db20b2026c7ab825b1fbe0a0c921c251049a15a4921521596da258c61f9273193e07ec8cc84a919321b8c2b6858b242a328a61fcc3f194d492e2bb905924930a242ca4c3f96da258c5758bdd064e415425a8c9f23de1b3c3778ca30ae6492c9424a678f7e1f6a4b1c963187e49246498c9f0dc6020c533820524d948e61c2841499173cf41328ff4987f299c92489631926327c10286e324da49244b18c93193e1b8c533820517ba022c6428c3f0516322c0ea92032581322e5758bdd12c649246498c9f14ce08140458c85187e0a2c65190c30dc646340df8c6b02f6062c18b8c9923fe19743bd87810ed6202c17c823704c217142cd8280987f2bac92481c112c6162c96c4963a4922f745338aeb194e080c36b832312c6020c927924d187e02dc64590c92472327c10684df0dde328c2b9905907d6165291cd1990962129c91c8c8492c72f74653832314ce080c9248aeb255a3ac464f808b041a32144b184df0dde328a924cbdd14ce2bac5b680872492329c9718ca30dce0c8475880ab0b16416434d869d0cca3d5c12d843f1fbe462c1f752e397ba299c5b6808703ee0c8490887830e220382924cbdd14ce2db40439248a5c3166494f52d98d3a259e22283f88f8f1f1c3ec4963841a1b5c575896912ca259c4b181c1037e46340bd818b030a061c6358c990636195c1a48eb10ef61df43c0876b102e202c89782f902724b64220843700ce00ac33f85c5208e414c021851d0bb216742cf803101f6460a96fc34903521ca43c152dd816e037296dcaeb1d6246640ce869d07f21114785524994ce07dc91487830e521c44192929f01ba451461f80b7096e12bc6458c852426326290ad2492496485296cd0550ada19d41fc844520b54b5e9378366a5ab168405b9166a5a712cc1909198a5a306140c390cca52f05f494b52cfa1ae070a966c185030e00aa94bc31f252d4b2e0a18168a593056439852c7900a1712962c189231d4b06575896912ca47fc899831718d6463c12492c0a587061409381bca58319940c4912b218e46341048adb05b60a8c35986390d36163428552af8dbe081426d85a3016a1f5c3ee915502b2202c8b992af01b94afe35986bb0d354af636b8323251d4aee37486650d354ae636b831b24994ade3d48406a55b1b8c95646338c661b3295ac5a7080d4ace334830f0bd717ac36652b18b4e09d2957c2610b894ab69019170a557152c954c82b0e714a9e8e683f6a54b00c404b52a38e6e4302950c17d063206a2914c32524514a7e05a80dca53b1b0c140529b864a496294cc17d252f195c17c52958dde) (q (ReplayFast.packedGroup 6 0xf1a6c8d2a92181361e03483d7012935e617d82ac9ae70cbc1564d6b8aaa09848c24d4f8e3604626a2c6bb0d66186c34b4c558c764c723e4c01b07891dd686083290eea1cea10ecd9d0b92353c10e87c91bf600dc29082290e7e1c6462a8d7d01ea046c0cf8e3098ab148401b8d6b1baa08a439f87191ae637323e4c521006e076c0f182c10f923754114873f0e3235140de8c549a8b37546b58d451ae7067c6ef4d459ad6047416e8dd28f93148401b87c91b22381407a82290e7e1c6408d819f1ca51f266be85d90a4200dc6d880f50f9208a439b875b05260b1c6f247c981ea1764290803704521cdc39f873d0eb61c6440182950f920c7c300421d9a9e36742e4821d057e2f9c39e88030e7e1c642908037067a0cfc6be8333066a0664339811b023a03d40af8de31ba62b6c31f8602843b148401b8d450a4200dc5f3873f0f22445c10e8d871ae60f349eb8d78843b00dc5f3873f0e324da419e821d1b9a06646e183329b9b046c07b84351bb52f9e2908745806e08a210ec0f50a4200dc6d887370e7e1d6c38c87910236445c6f582c70526177c07a8db10e8a087436081e3067e10d424f8e491b9a12b411c8be69a8b36c46a28d411a9203d416382290e6e1d6c14985df086a35626c6c7630c9135ce6c383d91b19353e6ce85c91b62375c6a78d731bee0b1c6f34df7806603d470b8e1b086a384470a85df05261d843af87190f721cf408d93df0452067c243851b1bee38249eb8e189c2f147c2ec822905261d6c39b47459c2e1cdc11484e509c20a4c3a282309c2f43743ad8e16a7cb48a49f1c6ff0ef54b7e0fc92dea7af1a4c9eb53df81f64f7a9f0c521006e430237ec6fd222d4f7e2ef8424a7af148c1f593a58aba165a3b1c785104d1cd614a87630e694e2e0ff834aa5731b7432488270f0a0d2a72bc6dd06952fee1928bfa98ab0cf419f8c5506322d72727c4870849392e10192b88e031c043c94e178462374627482929b87187419b45c98b9236723f0c199015917ee40985fa8b930a342e485210a3e146c6a793a51c36386415982b527ae37dc6b98dc30066385c12b93430e7e1c6408d819f1c2917269bc833d067e17243f08e0b006e393c7258d591a8203dc6e893df1ac537463f08dd09c974de46be8e4b1cae03dc01b82290e7e1c643c88119023644141b3815f03320f2c1ca938a9caf4de472580f7006e0cf419f8e5727bf179c1578015003a08a439f87190f2204641b3815f072a018a9e1c015004602a29dcc5550af94e8e00d80a8a71700e49c54e55a22e44442be4e4f8b9203a46af4e1781de4f0a6e8c5f51abb4de422347e18b92385c01b87e1159f4e1c40d47e1867e0cf496882b1277217443fd87e11ac6352c30086791ab91f8619f833d25a20ac49dc85010ba21fec7278e570c021f846de86791ba11f863f08e00906f0b7c1718ace8fc317443008673006e1f8441b873f0f22445c1e58e55271b13cc28085969c9f0cf41a093a28b930cfc70580370b921fec9dc85d10faa1cf44018e431bd6389e32285fe8b9335f47058037069e36c4297937904321f5439b873f0e7a1c643c888031c4e441471587b301ee175c88081190fca108c21285ff0c0207d40a283a90caa12b440686450b9205a2713cd531c4e4da46e34e27806e1f5439f87910e32389c72780ef0236445c0cc83cb1cb1389e39f87910e3236c4297833d067e03dc08d911703320f2c71382af1cb3005401180e9014d389e2e885e7069e36c410c87370e7e1ecc3f28791084a15542ab9117090a396471383cb27194f761f5938ca7b70d049ecc0e905154f5e19e83410abe4e8a9eac267218120d62aa8834a7a7121c1d853d18e8208929e7c225224b44942be53cd8afa4e7440050ed812e12bc87653cb86820a2a9e4c52d0a914f1e16e8a3ca78b08a49378364a78703dc727c33d067e4de415785e71c9d4f0624185d70c7e17fa9dfc4f90b2d4ef61cb8366a77713bc27c8592a7730cf419f93b782020aba9dac145262e43ce8798164a76715748a553a9806e4ea411453b18c8a258a9d7c5010c414eb6322822527574aa42a353a98e724d564159354a74f00dc96b8228a74b0cf419f8e1b26c6375a9d1c07304a94e860338094a73f20ac2a4539d8e8243029cdc33d06824e662b4807f04a94e5e9548548a72b00441ba5393963e0b7465d52ab8a2a4aac3ea5391899203040e94a1585be285287cc0f521f14e3e28f8e56a71b157489d538b80c64e2600d80a6a70f1d04114538580d24e0e39f8707012d4e06229937f80960e429bec06d0aae0ec29bdc73d100617ea9bcc33d067e4dde08685f1055d4dd62ae858ea6e700f41ba53718ffe15ea9b7c22326db1c0c04a536b87da0dd29b4c33d06824d7a9b3c2dd17d94d9619e834122a146d608c91b50bfd4d8e2f382a88e071c0c39d536196be0c6c5b7535f80e6093287cc11921f21f529aec03302324d6e87c8228a6b31ae43639357887e19429aac3970a5a4622572cae5094e2bb29a9cc5705ba2b729a8c5ff269f200c39e534d8bb217fa9a5c5a30b894d26370924d840649329a3c0370dfa0d822f5c5ef0bd54d1632b8682a68700cc1115341811207dc0d4533f8c1218648c3533d8c4a191a95ac0c125694cee0509339841606fa99bc1950cde127a8ebc6d523ad031606180c500554cd6904834aa667) (ReplayFast.packedGroup 6 0x51b60068096a8d701ec1285469830a043a39ac3550e694f3e28d93cea3a308048e8526d83fa49b28e6c56123990a9628382a4a1ff146487f4e278a22389a9f4c3cf27d14c6e253931aa1f300cc87c53a98a264ea2a33c1fd259505360eb814ca3cf0c748f3524f8406493a865c3412195228e0fd88a2a39308148e4542b895250aaa32c0e925dd4f5629193d4a81300c4a044ba58a262e92893c33d224d386610b8e18a7fb00c49fe546384064a7a92dc32724b546661029198a8bb1484a2e545784c2515aa30c15705b54c7631d931ca4530c84908481d83f248a210dc21b10391fc610b87f0a17f1b8c85f545f8192454a869c4cd21a5517601b8364a8b714b42978fb8a8b30cd419d818906251bf629086fca8af019c2aa8242a8ab0ee406684108e8b144c3a242d38c4e0b4aa29c42728a3062c24f544f809e0e32a26c1df03ae06eaa25c5610791512629a838ea88f01340f85445872e3daaa21d081072e42c2a20c0f521f550fe2978232a87b17ac156543b89a203240f8543983fe059298ec4352639228e25484d691432284451850aa09f07e410181ff141d41263e787b4a08b41141ec83cf209d411682483d3208950de05b87830e22037aa1ac5b10a1548761da921d09be07540ec84a10d7a1d228e4c0b525ea47225b6c1fb0dc62db2a19c5730da61712a18c0b70b421022a17c07304a550b635a86bd0d2950ae0bf81fb03514a860fc92a0a8530b7c16e8b36a84f1b6c98b54258bb20a4a5d2c39723852e8e26584cf099a2e4c5d184a51749508e2538b209c9f03dc7274ddd81ee03d46ee45e5899e13342f28430a84303dc9ae541f8bce188287dc03321f608a2a0ec1b72325506e291855f27a945f6291917d0d2614042c851f98db647e2708c4871c22386aa0cc023002a0292a0bc32f0d314fe69cb8228a7ab1a4c2c8539d836e329a9cac03304514dae00e82aaa63f184419d530b806604623c6c78d23131ffc2bc4dad9ada14bc2968daca2f701cc12850ed88863602714c52500824daa712c56d07dd326664c83609b5f08148bd4d35858e08c25dccd351771366e09d80aa8e6b03ec2ef87349af70a242c84147828e368264ccc99231135d62eb8e26889b175c2ff41479af639046c081471c7611341ef8e34889b00bc28a8d9b0e7e1e446ba844d1c1d34d669a84a91a75113601785151c6a36bc41a84451c8d051e22681469b5f20043a093d4889b11346e54d9b805e14549ea4d7b828e11346bd82591b9535ee0a393f307ce0f2c0178e3b0a2a366c3c98d7a9b3700bc71d85152739363e080813e9b1332641b34d858abe094a6bdce0f1aeb0d941cb8d6d1c3d35c610386e3069644d48e54ca399460d923cec4cf09a24e541c64147828e3602384cb9b0952346a0a3c4411c6a1c2471d84371c1e0d3c289803107b6051c3ce8e251c52175c88b87891ae21f9410b8d9a9ae314bc6d7479d9c76144c6b883db0062386c3ce9116828f10dc0a38e2e9ae310dc717472d8e5a101a0a3c1471c4535b626784d127f1051e3848e4709d638d470783db006238ec28991170f121ecc2438425083e051c3c788030106132c26681770bfe19141f88d1126162c626b4c0b725e5359e08082ac905b20b48d64c258abe16425a6c6df23d920b68f185c48e13020c71d81dd03ca110c6c48d7b03760f54034882d1b1e35a46b38b4d087235d4289803127fa1e243c98709012e06848768d70969b362404181dd03ca06ec6c28487099613345a68c2503424c7c6b886931855359e03483d528321ecc6b38515005e505c39f87070f22025c88b81a11aea35c421c82b31b0a4f7c6b654198e6e359ca0bc5151bb700bc8604d69888636246bd882d1b1e38ec6b487371ace00bc3ea4d699ad235c41318d669ad31ecc291808303ba07940dd8d7b1b121a4c87682b31ace35b412c8d691bb60fc421c8d8527bf121c9ef50ed8d261ecc37a8339086a36142438e1b27be155c6b682fb1ad120b603483d51c76143c2a9882d1b0a10e46ba8031222e1e243c9878d0dea1c243ff83b121da099c6b3482d8aa60d4c70d86f50f1220b421f8d74a82b0ba48c054138bce040415a82aca1db01a487654118c8e207c3f5540fa33a192aa06c1650e421f6c26d43ab8aa60f4c24383aa8df31be43c753bf89de4efaa05cc8116c612a463f540987a2445a41ac2611069353e6a78792889b1334268844b80fe15a41e443ff8bce0ab21fec44d08960ffc1fe916ca80f006c052540585f60cd29add35b0225500e26784cd22b9500617d8332a7ff12a458c46fd806e1bf29fec3db222d4fee30e8698a56304ec0de4d0f81824ac2684c4cf099a34242538d0ea7f30e849f753f7a2f204529fad1e30b8d351e26784cd01de03dc07a8d5b1a8e17c4218515d86ba45729f9c4cd09a24fc62ae83c0a7df012c1c653ed828a1b741718c84a7d719bc0ca8310a5231b5c32a9290a7d3154c72ac5191ca917762ee865705294f9e196912aa24f1b9c89353d786c24f4e64c8548a70f1bb48f752a3808a08ca8c2c28504a1443628f93869c3701a41ea93d29c33099c3f84e159ad643949514e1189d610926f1c70722191c5e2af8de28e0b1c5c3824e098a02094a6fbc2fb2315379e9ef87b90ec1378e17d82529bbf198c24d4ddb8abe165a6ebc55f0b25375628a90c09b9b15741e24dc38ad2)))) (q (q (ReplayFast.packedGroup 6 0x202c8d692a19a72336e37085c496eb0d0c1a586e12b2110ae02f95932b160a242ac85930a4a52542b6859b0d8610ac17182df16622be2215d4950d8610ac598d4b7090510ae14182890c36562c654832d25421b7418a83490ef61dac3c187df0efe207c390949509ee13cca948b75085604a421b8cdb219a46c456a88a309662c6256ad59716022b5491f8b308857111c21582af057d3326acb8cc919e648fc62352a18dba0c541a4877f0ece1c842cd958d0b7e0a3415f8cdb8222059a654c61b2a352ab61908319157516fe55485bf15592dd63c187290fbe1dfc40f86dd1952135cacb8b75011e336c6698239189d336e3be87510f061f7c3bf881f0dba135cacb832104d6023c6708cb91ec634622dfc5bf155d2be65778af70b7e2be2654c6dd09ae2dd49508ca919923d8c66d4b758dba2dd45c48f6317615636ac6958f0b7e5652acbc6dd17d2300c7b18c2cab2b2ab4a6a8b74ab271ad48f75591976e0c84619558f955253545b8558d955e53545bb558b840e07fc0fc8aac885710ac2414b7996f20b745585589a97a0aba660d429198126164c288b2998b2cfc16e8cc4ab0f148ca0f519d8db64674a135585896e2a1a8e8c17f23a153ce0228234a62f04ec0e04eb3811212b475951198da24462053c039014d48f6a79923d23411d8e3b19316ab07081c26d52f5a5ea135aac0c96305c6284aabfc96305be295aabec29729ae0c3a537c03900c5285653782e3142929be51382dd14dd55ee0ea84dea71300449c4523d8d7a1ad491e5579872e4f22553c2df154d55de16f8890930b0b744c254bd8d961b2408294bcaaeb13fc28285baaae71b741a3552986b254a2ab8c31b16f955be35e86b527f555b629a8392aad715c48ec552986b654a4ab4c0c90821559e16f8af8aacb33fc1718b0e98e731e463a84a718e5558e29a838aaaaf13bcaab5561a13a0f348394b0d961a0b8c67d555f85c633b2656c145028632b2152d461054955764b182e31119556e1718adcaab31b743708cfeaaaf13c42dd5555896e12bc688552989fa54a2aa9c07100de07c2aa8c0410149532e312837929961142aa7c56304a1553603d81f0aa97082409681bd00b2014c0c281870056088415c5549852e535c9f354c98c3a5322aa3c4b109ad49961719264aa8b162ca1655438962129c63f554186ba4cdc4fb553f8ac6093aa9ec7c30f0554ee024815caa7315cc2ba8c86aa6f0de426d87ad24bd54d605a8bc2aa6713ec28085baa4cb051436e832524c954c60a1862721e554be5a08319179954b620c87bf265151ae186946b061d460e0c8825086f70dec8c15527aa4e0b62a95c58b0d2954a628185baaa4f077c1895525807e04faa91c5590b2154860c4832b052e0c3aa8fc61d2859547611082d6aa371af435a8698aa3315642c954358b6a50d2a8bcb51064a30d28e2d1c502c5545600c80270159544e16e8beeaa230c5434d4f638a863d8aa87c6b50d86181c328550d85ba2f829b3c2e326cd542e44388890a15246648b89190a15244648789110a1554263d791f49ec70b7c7b15507816e1eaaa82c0d503e1540e03b8250aa0303043d5c1490f551a16368832303fe1a148b554ff828a499217ac65705e945ae19182e322d51eae1bc86290f5553d6a7a8482a9fb40d4a7dd027072e407aa7cc2e3156d53de07b90faa9eb109c62a52e9902e4ba2a79c619285943ce8798648a9e30bec12754ef8db6136aa76c089168d53ae14b910aa34f469c26b54e99da2191476a54e7809610423d5c7ab0811330e17182dd19855396a228f7ca9c712d419290bea9c3044422354df9fd60e5c7f354dda88641baa22d4451ec1536e0a294d0a9b30a5c9f354d783be0b62a6ac14305a5534e2598d1ea9a30de43128450a99f1b7c26d54cd8dbe135238fc1f50e3e05922dfc5430b7d532e0e78408a9930cc434c54c78a5a4aaaa62c037222d530e15f829d066d530607e815c8b7f1b7c2df84da86df0dbca5fc61f0a5152f608481f08d0b1a143be54bb85ba2f2a81fc67b0cee40faa5cc7ef21ba4a8a75fc037005e3afaa5bc15b05b552d600e8062a9671b6ca5754b1865e1a6a9b8d3710e7552be10292f509b54a8e29992a2a95b427477183d120e55276084949ca74300bc6f193a08e5705fc39592e8a20f441c1d8416b85f60afa0b3c16b038e059aa55cb0705c63392a54c2fb066d529e65882dd161d529636e92649af30acc6bc526583fe4992a44c0712911528e01e8062a9430124230540f8db6503a7bac19506253d7e7af8f751ece0f347c450f58c4e43d4a33549f809e11641c8549d85fa0ab2a4dc6db2933080426d54078022501a380c701174952260d780a48f2f00fca44437f8e8e1e5c1bf547d802651f2a4bc2e3180d2ae616f8ab8a92b1ad436186150ca1524e1808252a9232f7c2b88bd0a91f0de4228548b840e522aa46c101055542fe8e59135217d522e3719203217d52260db813f00460292a43c1350585503ea0784da9ee31c1c6c34f638c4e192a7afcf711ec60f4c7af4f71879e0f647b8519da33a136aa42c81f101116fe3ee880b0b7d520e7b083dd1cf1520603980a8a8ff305c18d8bf2a8fb006c031547b820a0aaaa3cc311260a06440565477807202a293bc14524ed51d6025838e852b176407a8294a8e74f4c1b254718a8e17dc3f2546f8236) (ReplayFast.packedGroup 6 0x175c26284c7083d412626284c70bae588c824841eac4713142619622ac4f01d401540e780e2554c0b980e714dd5896039802aac4719d425c562180de01d43a443ad80d20eb2210c4c5098e03dc21047cd8dea1f32b0fc3ed0155040e081802aac3b1bbc894561b8bbe0a4a1d8c55307615866a678a6708a1473e2d691cf25ed15ee33b85170af550860609420ac2f0cfc31886cc9b8701fc6e1561586621a72b09c62f0ca153b637785ad09be076420a52eb802e00940544f2b811653b278ec30325d53c562f582a88bdb3cac78a83cd1e3917a62f685e90d9958462f185e10d991d8e10186dd0ec60d2ab07c66506255836101916eac17080c18b8348a3bb03048ee55bd8dc656f2b04c7830fbe4caab03c6e12b795816316862b0a15580e1a581cf0efe1c840b4560186ee4c0aaffc55f285d46ce37591b30c56181432855fd8b42171299ac2032669476e10180b70dc216848ed5335a66a037aafdc631246957e614580d30b72578c864416983fa05a28f4d1e9195157de36f932aabeb1b9434a438187024c0aaf9c6d926561f6c3ee881f1016191caf8c6ab0b8d123e1719132889f169c262877f0f061dec3df93910fd2123c22755ef841606eaaf6c025078d57ae0dd80830439117e22f804f072157a61959304826f04dc05181c0abcf15741e455e58a6e1b32af1d18b05010136026838cabc3080c1a454858a86168ca42933cabbb080c37094370691330636c8cc08f57301c61187ab17d950862d392b5284209da404c5a10db2150c2e38809101e1efcaee55dfa66a037278bcf171e454d6e019935aabbb1ebca6555db86b60d5c28184f50b220fbaaecc5430c95575e5e7832318f157562d09532a45b48b407048fd825e06f247dc8fb11fa00aaae9c4ef09f21642a42d4850b8d541e2d09506aba30e2cae7c391009a1d22ae6cbcd06362f7aae5c1f7064e021c39555c98aca0f02ae3c55b0b2157163088650ab871af435885ce9ec71b647b155c18c3a1a72adfc6dd2b7b081c57c52ff862e08e437085a32b7a09d40e481cd25fd56f63ab91550eda1dec17c81c5241956ee68792b528431ebc3ac52478dc2491c1a2411d8a42508208bc11d000a045a78bcf11072e3c5aad8c3592b6134ee6978d3b095e2ec2a5ec521297952de31894b6a9ab0b84a6a525f8b4e497aadcc663244d56de31d94b6877719ac1dd51fd865e47f21fec4c907f91cb6264872ca5134b0494454a180965282adac2b90d260afaad9ccf919ea12a45c555b18a6a142aad7d0371d4a0f7480f55ad84ce3ce2ad5c579222344441b055a9840247129b7c02f26dd569e7528fd504b23d32ad2c3db1d491c263848d149d6f39cc75b55978182023c3a75589a482565c76982591efd39ceac48e7296ff2dfc5a44fff9f1a3ffc771558984d2097c1328e6e9ce75124739825b1d2151261339588832f01ec1828109032d3f8602594489eb33d6475a82591fc1568e8c583f0ab43119c9bf559f82d247a41a1559d8a6a102ca3a4ec5879a3b12acdc2591fbd4f1629080372789024e0ce811b001a024aaccc035006e3bb2ac7d58f2b19565e9208ff4905b1b7c416551faa3e32a2acac2972345564621985f2ab1f3ce41308e70a483563c12d9240ab1f39e41308f3cab1b3d4c75682591fb5562613082691e7555de13082671e7954cea8f920caa53555ca8c53ed83fe4fb2a8fd1f119b5534e8d88dcca5af4f84290803725ad533628e8f8ea97b14642898f8ca92f145428d852120e550a62eb9140a743175c300504186324102579c2df15e53ffe12c8ffea6df019c12c936ea68f146c11452a185c62c6a5bdcb7b06420c645f84b7b968e0c5c5bd504182fa4b7a55cd36715722b225bcd04104ce3d42553caa716f1460e36f9182a4073ad41338f589d6f3adc7f182591eb52fce769905904ba3fd25bfc31906422fca2dfc5bf16a20c5c5bf4aa785c62a9a8f1c017004a02b28c1c57523d93d8ea67854327e933062a185c69153081c0ff88a895ef50a466082e315ed059e0b3951e9993525c55e4b7583fe07e4554498596ea261265fc8e1095227ba654c6e106952ede290934695e30b7c1718af096eb0b8cabb4b31a99a478c2e14af9a40644ca56ac331155b04ec161416782ce0cc455680a1262d223e17182df111d2ab6144816706621564654859282cf01740b349af8c2619421cdc52f2555059e0b395932b160a0c144856d0d6a1b0c30e865107362dd4371920287371ad436186510735170637085c10be347c490645bf86420c645fb439b985e2ecc1908c511a7249e45d9416780be1b74ac9958b051215b42cd86c302ce0d2c1a482e3073616fcaa48aac82cf18fcac986c316621b743c187df2b26562c26d8166885709649d0439b85c60b7c57c41678512564c3bf881f0be21dec3b5872108560a0ca9486bd0d6a187434c832d00a2015c07280ed0736044409490cd25662b54171816692fb468c8c1912a8be325f44d7439b8ef61dac3bf881f0ece1e6435e82bf04420a34ac494bd005654cc2f894552566111c1bb8ad519920d7c17194d50736150c65f497d8dba27e47b1897c885701742ac82890b265254ac9856d0b361b0cac5842b16ea1e04405958d25421b8c2e294d3176d2dd6ac58b752b1e55245c09233241a34e2ac7cb79198248cc1909367159156363c187810fbe)) (q (ReplayFast.packedGroup 6 0x194c23082d92cc2235c463888511ce051431282e1040243ca1fec6d509a60d641ad835d11b63c247838f0d1e1e12d4b6788852582126c100817b03be078435d86530d7a118420b88d707fa235246dc6d50bea134c1ab835b2e425b4c7898f1b2e46221446d82010caa135c3ec88170cfa15b41e783ef11a15c8e1ad8f1b06ae3c4c36a85f503f60c9c26b87d9102e5c8c33e865512195c8e1e786fd1ddd5c861ad835d09460c6c19288caae3f0c94b49571d8192105ab8dc6d72669266e32b865513355c661bc925eae2f1b842e357158b42168cb89c9d52d7e24ea495c0b7016a24aab88c7df11455c3e393877d24655c362d189d8ae1755cc1908910834f07e40bf81a6ae13195436b8680ae0f02249645705810e4b7ab81c8df245a21dab80c1e50d995bfe23a895cadfb18c416b56fba1ba53caa04c6f50f125022b66c18906151e8eb6695f6801f003c3d183b2a7a34f4440d5327842e146c2a9932721815be650184ab13d95bdeb758952a79b146c9e656f58aa60f3c2be56f38e22518ab4ac29705ae0b5435d9694937b168c2d0892b92565afc4de54f38a6653ca4c4c98918aa27a2439c4b5094e21ca8c1c5a323055bc601385032ddf094496256ed9bbe009c1ab80a12d015bae1ac835b2ad15ba62c596deadcf081406e56e5840a4bd2b71d087072e41c2a8ad51522915b861ac835b2d795b4eb6796d311d55b7e1ab835b07dd5b762b9857112015b6e1ac835d02860514b6cc97f18aa278a439c84f2d7621cab6bd6d713fe1b7c50256d78db21b6c4fd56d5879e422ab69ca03095227da6efc35b06ba377ab68c5a116995b3eb6784af096a27b2b67c8df094e236ab66c7dd02b24cbab65c13b088d5b2614b82baad8f4a4c013835700320d6cb62c0a507e1489605b83d107ba48948a695fcad87081406f96c182b21f74afb56bf8b720d641ad80d3082d3ff60ef81d703793e261ac835b0b5a105a34fcffd0d3e3e227fec25704ca3ff289ac6e3266244d4b0556bd8b5a103ab5dc18b25815ae635e84169e7f034c79f5677852e59da0c2c3ff221e04248784125830a04940de56b78ae220b2b5ac16b05855ace1049306ad63148c2c956af85b65ab629b863b26fd469e0fd84a9234d4d1618d9344a3b312d40fd91d8ad571b94ae256a98a6e18bc9bf44998932111ab12c5ad1fc155b62ac855b0d994c660a182e126315416aa99504a92f415482383db1d614ebe27893aea7a70f3c8154c5d98ba0b7457453b3a92e52f47b3850f1ec9183e302860f0a154e7e39c84e7273d4e9e128824d0ace0c3a8fac3610a5e4f4a1c9c5370c5e0e4a406c21f00960d6401c96248cb706dca924659ad0e3b42248c4f9079110761f593b2812b01a404a40c38192030c1e243e18a2614bca39437b8a424e9a0d2c5ad2ad902fe064964281770e9c0bf880d011e124435486590cb60f840d283e5083a101c2018519006a02ec05f837a8f5b02dc8fa87ad2bed5a9eacd8f56ad4b15d4259882ca9df0814a7747058bb21c128e0d1c1022d3cae7958a40ad4701fc2b48250a45b080c19080872459482690480daabb31894aec56a185ba547a18fc17d063e06a2395c4af0e555a7e0529588ad3b0b74965569b8c221a5204bc06903420f5404b4bcd85d22f328e9c7830f5e168405b91d3016e1e0c3c0871110160374afe80830ada0fd2319c4cf0c655a662f582aea36b175c07b91b4831f063c217849c85fb0bf41575697841606f259dccc31675040e01d810281b7036c0e480e0abe31b643bf8781103e202caf8864aad2b077c18756938dae05fc25792dea49702dc9a447c7840602dc9259430892b135c3e38494a5fb0c64908817d25f95a460e780dcad1f15b434b554d849a01dcaa653f58b461b7c9fa95f6a4d307dc934568d8b6a4dfa44ec89d113600aab45c96305c62b7a575c1ff15d541168229058ac3703ecb0d56898a2a0892b43d06b07ba42bab42c55d078d5306a6081f0ad07141427b8596ad030fc4af383f8acff09a4738547fa8fe0c8c18b8cd4a99b144ca66470387ba3dfa048c02f21821c0c048567da62230cc2bb8d3e8b1f140c27a858eacf730541718abeacf3087c14056778c620b62b3ac29905a959ce96681b8ace300b40cd8096a24b146c892822a9ee33dc439f566f97c60b7c60a566d8a5e1522b35c0e914dd59a60ff82031445599e36d9608aa03169ca8051b986c246e471347058a5e0b1c2a587ef21ba1d6c11a800b052504663828118accb147c56793a0acc7175c2125661896a07ec8eb565fabee44d4654565d8316596e10681bcacb302d49645657868216dc36656558b16173ab22c1932c89589e01c9626aca71a4c2cb5651ac9219fab27c6672c76128257ac2e305be2bd29a1c5230b1d45fe9a1803301ea45fab26c08307e1592e0ca866f061d592641887850691591e2da8387082958ee1ad85232c7559160c7802aa1eb0b8487a55edabda142aabdc40f08221b0c0f384608947065425151f78dd255ec8fb46678cce19ac28556438b5a1d22b20c51f0cf24e82a95c6e72a5558fe28e93fcac7b032420a563b8aba142ab1cc5cb0d9958de3dc8818a7030e849c0406d899213140368557076558d60338242ac671bac2e7454589d21512b18c075223958be1d0962d807605dc031562b87d658a603a80a8875b132426283ac883f) (q (ReplayFast.packedGroup 6 0x49cc0314685810e542a33ec6e7004e006433281890d321a6c221858b03825a5c05443478db25212056c0ad068e25b22f6c9730a86260224ac3590b46169c4b0945f12a50d1e28384f5015a18841a3955d11e6258c44681ff22d61dfc3c187210fbe17b44ae835706ba111c2318111092a25522f6d1cb094e538c4ac96bb118512560a294388913141c27a850309fa0d641ae86250c4e228462a8890868f02b41a3832311e50d1e0568477068e5aec4ae925911850d1e28384f5015a18841ab835d068e5b4c1e7c12f088d0d1e8d2895c815b02b423b80ad068e0f3c24a92ad0911163e36a96092c19122628384f50a0613f448c948b05be12248d24495826a0c94191831b117623e410488d489130d6c1ae84b513825b3c463849b0d7648d21fec05d05150f3e056847b137211a44f48a0d068e0f3c504854300ba22049fa87ad13be5afc4a343cf815a0d1c50686db00ba220499587dd02b21e1c14289468753169ca9b4347815a0d1c50189ff0da2141c27a850309fa0174b818910868f280c4ff86d1015a04d41ab835d2d7627b42628655088e11ec2fa89b1068e27ec1d496e113a90ea61a389fb0836017443b82851276169c3c387130d5d0d1e20d97150a865042056c3cf015a0ea446f83472d7627b21a3c3cf0752280c4ff86d1115a141c27a850309fa12141fe89fb05c612244e296f903fe125418a834712221df42bb92e8892b27141ad8495017e27541d389c51406141c27a850309fa0d6c48885970aee0c8c828449590ee17744e28a030a0e13d428184fd257a2442244c3cf075222b44ff80ad11be0b8c262841b0276280c36896db06ae0d6c1ae84470bea0fc424a80a110ee17740fe86a708ca278c32488250f86074c2449328892b141c27a850306ae13f41ad83ef0ada1a1448843fd8b7a0ff220dc35906ba189431396d887fb0f3c1d480ad11be04ec1fe89fb2e2a280c4ff86d1115a0d5c1ae96bb088e11944f685f513c6209c32a86250fd6207c24a43fd93f65c5450189ff0da20d5c1ac835d1362150cb5d8447090627b42fa8c55098a1954a08862712fd0ea605683fd0f82236c23984630752239c46688e30a86238c1ab835b0cfa163c46885712ac242e21d4c4730422235c281834d06ae0d641ad835d2d7604ec223867d11aa17d49a1899b11d624344db8847135626b44d484ab0ae217b485c908720e242d484c853b0a7e2e9420d83a90e65243641389890ae20d5c486907320e2150c25589f2921b0d6448a890c9313272c4df89bd0a861894a08491586b612ac1e689f30a864272486d0b9072e421a475c67d2d760d5c1ac89b513e2272425589150aee5b8c85c48db88e61a9a46bc6d30da2281246ac32b226d209e26384c513c1208e2a190f48f831f049179293109d1f0623980d70d4f008400c80628c8f02dc0fe814529a21c3c3e043fd815a0d5c1ae88b7141a23ac09d84470bea11cc23189b913d20ff49498a0887fb189436c85430c8e209441187c31016536c4ef96bf227a251a056c3cf033202b450186a707fa273a353c67d2d8e576a056c3cf015a22b44ff96db064a1a0617194a48bbb02dc05a9712815b066401380190bba02b4052867da45e576a2eec5dd09ea140c1ab835b0cfa0fc42cb467d88c60d5c1ad83f70052008401380191396227493289be8bbb06641fec3cb09ea140c1ab835b0b2e54521e7c3fd25360f3a26bc35906ba25d462a89d0879f0f3c1ab835d09ae5b2c44244d7879e0d5c1ae84d72d96239a26bc4d70e421f6ca4d44d7879e0d5c1ac835d09ae315417196cb04020d5c1ae88d7028a53840b244d7930a08041ab835d088e044409d81650286231a1fec8b707fa283410083cf06ae0d742238111238a526a1fec35906ba05140a18988879f0d5c1ad85f5079e22dc50682010db60ff4b5d89f70bba135c25289cf07e2028499588808bbb1f6c40f82e30bb90ff61e78a0d116e17d41fe88ea8bbb1b6c1ac835d0bb90ff636d820106b20d7417183fd0bbb1924a13862713110ff641288270fbe1e1445183472a820c644d343cf8bea0f3c1fe85dd11760d6c1ae832529c612d446d82e30ca6195424d88a48bbb0d6c1ae88e7064a12d446d86530caa126c4f9449585c619221fec5f507fa1b54269835906b60d7425a96cf110a239c960849b0402077c35d846111ae18948b582e31b190ff61ad835d040e0c8c8e591d70fb21f8c3298655102e1e1424d867d11490f3e1e785f50daa0d5c1ad96bb07fa129c2ee89c113e62294100832322d60b8c3bf877d103e205c1f786490ada1a9c33f43fd8daa0ff426a96bb0daa1f643f188170f0a1254100867d864645acb8489f2892b5aec452865506461a021fed6bb02221b5428384f5004e140c27e801906b2542c48682010caa135c8eb87d9062a205c0e0867d0ada5b7cb6e80a912022454a2f820b120a06f41d3817b09290f3e1fe813b079e23524e0d6bb094e243246ad6bb0daa17d48d284a713e6229410082e306b20d749da953113c231544bd43cfad7617d419183ce8bbb129c25889c0879f1b5428384f50a060d5c27e835b2a1624341008655094e135c7898f1b1dde1f6437e8817079e19f21fec5f509a60d7422183fd062a0acc46a96d31e523bf407d88db0caa379c2ee48dbacc2475c100888491ab1b541ac835b06ba4b0424d81df0d76) (ReplayFast.packedGroup 6 0x4774687925f256a4834a79825f21be46021acc48d092a216cb75885b0506254c1ac835d18aa255442d81ff123e13544ae86e30752017c4a6448d805202b40ff815f0946123406b80290042006414289610dc2018c06f847f02b225743ee932a8947125425144d588ea00a2251c029123e128c37196fe894700a426a87dd094513560ac878689474cacb7f441782fe4f92056c2dd005202b4b5f8417016e25d42468952882f0b7405684170506217a244c665065a0a4220bc029091a0b74056828310b502b61ad802906b212243188417015a552448f885b018255a44a94417816200a4013850306b20d6c05a80b7123e24bcb3b8297082d02b624480b1094602b47c4828910ae030443540ad891202c401480270a060d641ad80ad09ae215c42d9677052e135420bc1df082e1af491844d780525bac26a84751275135601480c108ea2752251c029091a25b2056c4890052128c056848d12c1128e014863101620d641ad885710b621cc8d280c1062a21acb5c957c815b12241ae835b0946135449b84a72dd602b48e587dd101650cc47744d581825bdc24ac029091b0a5cb7e448986b20d6c49080b50182217cab48974883718c416d4405a03a3aa21e7c6652a410d3635d8698815b02b4b86892e857b1b6441140bf83fe32a205dc20529de022c97040ad8b42169c49f40298052141c27a850309fa02b405d8918815b00a415e88b3017e21f40fe80ad13b65afc4a196e1140a4834169c7830e221e1a056c029017e21f405b82d313fe00a415e88b3015a377c4f9835906ba1b8ca4589852aba31543d689e723a2239a05fc029069a02fc4ff434da4e602b205fc0290a0e13d428184fd017e246215ec0290a0e13d428184fd123200a423b89ff017f1b8cac187e30f0a081c1a480bb805202b419089630f5a239a014c02908d20b4c05f80bb015a0d3443789550f5a0af4484434d80ba00a61a684650052008400c828900c500a61ac835d069a315416980bf015a0d6c1e7957b0d4e1b6c6ef80290042009c00c84052936135445284a9094a2214b76889c880b1b6c2618ddf06b60d743ed87d70e42101420d88a5091222bc44f85430b42428c846848d0fd1106e6ef835b06ba4c644bd85ed2146423424390a8880b226498a8972879f11941a6c0bb069a279416980bf0a0613f427a85071142080420283cf137d10161ab835b07de15b448484052da22742202c35906b65afcab48933255e21ba1e7c0bb05a602fc28184fd09ea141c4508201015a377c4f0835906b6526c98a87dd02b24ccc26b956908224794437434d85a602fc05d80ad1bbe27841ad96e92dc226fc99989d085a702b423b86ae817f02ec056835906ba106c4f18c5508d225fc45682e105a602fcb6b89fb092a237c1e78723104a192c2a1834c879f11a445681f506b20d7462a92cb12fd02fe0ff835b017e275417081431bbe27b426283cf050e24ec06086ff02fe060c46f96f1133d0f3e3bd83cf133e101446f84958f5a2572202c3192ae50f3e28384f50a0613f41e7970b11bd0f3e197867c85a711a4456835906ba31544bf82e10286377c4f6887703fa0b4c38e9466869b11944d842d390ee177426287650dfe191c1698183051a47f44cf40bb815a377c1ac835b017611dc1a689ed079e5ba4b7089c513aa0e9c83b837908f626c21e7c0ad017611dc1a689fb2e2a5b5c6ef89ed0c4a131c1ad835d08f626c42a1908d21461234874434d869a009c1ab801906b61f14b6280ad01761a1436d84050f824cac3f187850fb6207c24a83cf0bea4cf42a191352466252c4b083150cf91f1636d87c126561f8c3c28495069a02ec013801901521fac3e2812f03820c5491947eb864248ca3e2c0ad01761a1446142bd8db64cac3f187850c3a04d489a913305be48cc18a8321057a232c14b88c68f830d3405680bb0d0a216a24ac0ad01761a144794405869a02b40148021004e0064202886511f653bc3f187850db6582c9199133131a0c8416f8665119a2534a908972880b11ec05d434d869a02b405d847706ae0d74202895c869b02ec0568685069a1f021e7c35706ba0f3a1a6cddf12b21b6cac187d70f521f6c3df8495123e5afc4a994cb069a16841d38826892b081c36d8359092a0ea44a9945f1ec625823e0c68508f625321a6c7d70f521f6c3df834c8d0b0d5c1ae84058c3a04d4223434da9a20de40e78404868f0d641ad971c817702b46ef80290042009c00c835906b61fac1a3888d114a221430e817f108e1ea43e28881115a1b6c25481fb0f821f6439387a50d0a059c448889d01765c7444f40bb907e141c27a8503069a13f405d950a91230d5c1ad835d088e0444b2690e68d0b221442588910a0e13d428184fd0d0922466ef88a5110a141c27a850309fa47e4190950a91031abc0564847815a377c45287d70f8222b4357c4730d5d1f0636d88a28c8f237c43b817f0bba1bfa1a3c3470e421dfc17186dd27150d1e05683470c3a05141ab835d05c65384a1c43478fd60064014813f068e2574aae87c0868f02b41ab835d0dd2111c23985f5129a0d1c8f7885a868f191c4a996bf2dc2247c1a389608fd702b43d6888d2aba1faa413c9512dd225823f5c0ad0f5a1f04649895c8f8305141ab835d0db608048ce940d0bea53823d6c35706ba1874b654733ad7e227a357c0210032))))) (q (q (q (ReplayFast.packedGroup 6 0x20fe2a195f09047088410f830b061a078435e96788f83076426f478d83ce0a02395c2032ba910e637486632292126c21c86948e3b21c401488608d5f0c6caf0467d81a616e4b3c4647898a05fc0fb9706847b191c11e93d88c8f23b433e823d0a0a13dc2c9872a847b1e341448855040608f49028938847b23b433e89290512215404586af0c8e21141108215043e1bbc38e86730f821a4c73c8e931d3a3a2476a84df0a3e17640ea8ed10c02583c2978813124608f43f247c191da1abc395471d8d5e19f4476821f2d065622357c67d05124baa33ec67d0e3a24e493986af05151c7638e878d24091abe33e86af11da087c2c595888f7b168466d472b843e562233ec7bd1272251433e89350052191c19a872b03161b5c3c6871d06921e0c3ef86af027606ec105932b10a91ef64a2867d126a208c395467d8e56251435788ed09ee141410f867d094e24e4949847508e624f42c88941124e15cc2a18ffe8cfb25143c6871d0e5623b49488573127a4a4c33e472b917a25143238337005224d4476878d0dae05fc257970510aa1c7494885730f791abe38e86470d5e1f043958029066d1f0600b80250d5e02943c6927312725c3c00b80250d5e02949398939117a020c38e86470f1a0884a1589350052248c199817d0346044430e82be8d5f191c35788ed01422154041871d0f1a251439586d72c1a1e0c388882312724cbc496828b0f82471a411c71d0f1a23b4949921d127a24b42b995d48e3b07fc103871d11151cae4a2893501061e34476872b0ae624f441196931179208e49a878d252624e43e2c4a723491cae36b80830f1a1cac45e80a12522129c49c87ada5260a2a357c3311239191e01280170f5a22f44118083014a191c35747ad8f8a1eb427b850510460284144859290471e34476821f2d4e208a413c5a1104b081ca9948238f1a3ac23e2c7ad0f1a23b414588550f8a162c49492eb0fd7022c75847c58f1a23b410f87c51eae1f1eacd8eb08f8b23b44a286d710aa58343c1871105161eb4b4192931272172c3c6808307d64cbc49687490f8302c492647ad8f1a1eb47ab46478f1a1b5cb4989350052248c8208647096a24e23dec28912791eb63c688ed0f5a096c82c47ad843e3f7c3c6c8ed062e0c8c49189450d4e24723b7c08320811d9e32b928c8ecb04ec15c4753895e5c22399c6d30ae619fa160c13b05811c8e09a82be8e3b11dc49c4029832a00a2357c945123a187411082ba8d4f088410f832d23451a161da8dfc8cfb469449c4647a70e250423b846311164fb44984507841a06ea281c1fb223110261bc87a90f7a1024355948e89fb005c00f806282cb189c0a187210ece207c0b294d50c92044499244f58306197417c826b0ea61dba26bc30f0616159c8bd44d58c9a193c366449589ce1e321d4ccfd171212bc679435b865e06f21abc52f0a2a152a070c03501c10726316853881c34fdc1b340ad9d6241540ce8f0a8053088410f866f0625009e25a8682804307fc8f494388033009c0108019092a135c01381c901c216f4056802906ae120443b8203195250dc3b289d486af03842de80ad1096080c654828b286e1cca013c0270a060a0c12880e10b7a03a432343478a3a0d9a0e4c0ad2b79038634281c9051200a4010801901c1072634288af03fe02b426a89fb0dc62be2070c47900c502b605680e103921c741a383570646481c02e88ac86af02b4014847d116d07263538395004200640e486af00c50726014846b01c21a9c056850709ea140c27e96eb0d5e222444f88a1116e0c8c14488af0b4215cca199533101e0724a8440e189aa0d5c07080290d4e02b41ad884b10f221dc23896e1040e1b8c437886b07520a1442b435b81c202b41ad8289115d0d6e144802908e25bac07086a713f6276414189e5040e1b8c1d4893e86af035c1a3c6a7072a00a4010801908fa018a070c34709aa080c33e93310fba05643918357010603821abc35706b60fc23b2d6bf05151c8e99887dd02b2080c90280d70b7a13d4013850306ae00641ad80a90b26452448089bd12562d3413480dc868f135437086a7015a00a428384f50a0613f41a388532a1624442388283040e242447783a92dd62412357c48100510d1e1a3867d815a1a1445643478b7a081c902825506421abc14186e12b061f8c3c28207240a0c5401486e5004e140c1288347258a199433e88c30b46184cb478b4c868f081c35380ad00522254492894b08e2059c4cb83470752264a357c0270a061abc43196ef109d1c76056871c8d5f5afc35380ad0052212c435887710f211c4afd94cf10de1abc42f471d805211f444446af94ce495a353c0ad092a2264342c47d005119f64779229117d1776375865084ab0c5c90240ad8bba02b4013850301d20a0c14482550c8f13d4281835706b6191c325c3f10b25191e1ab835b22920fccac489008bbb12542ee45ed8dca26ba2eec0210032135e0af8062891b1e1c933919086bb0c5416143598dd60a2a056c2dd015a0d641ae885f091a248426a897f09471b8c99585990f0d125623c8028891b5afc4ba848d050a2602246c85f03fe1b8424692f112fd123642f802908d625dc3e3837908fe25ca1aec2dd06b20b9c141892106ba0a244c0435dadd625d40ff802906ba11d44bf435d8dc2169c8f694cf0fae1f8c8aa87a90f0a) (ReplayFast.packedGroup 6 0x3a6c7438d4d058e216a27ec0d7004a005c0528530880f09c40fb80d701f2088410f800f234608f401280172216029420384fd05f2131c6df89950472241a27ec4fd0a62170648381450b4b11dc443453183ee08f405a821f010e39cc3a744fd801e088410f91a3132a051423b8892880f003c3748221043e468c0bd817d1332198c87884350d310be611e80b504421bfc0e9877b0eb2578435186dd04ea5bf429889a2859f1ba48a14273847a035c11640f981f209c6110821f001e468c42940f985f2243c45c81fb0442087c00791a311ee05f407c8faf0986088410f800f234623dc11e827304e2101c47a86e324660b3c3c181d30596400a203c23d04e2088426192330f06074c0a082d485f303e411e8025002e08e417c840704b2096c27e80a51d6113f61448221043e003c8d188c9047a088410f800f234649e44d044079eae0be6110821f001e468c11e8239109d08be11e822d84de0a2a0c0c00f043e3adc748858b0116233a07cc221043e003c8d188531fbd009e0478866801f08f41108025042a087c00b8753045e1cd401388831046101c2e080a51ce613f442b8885090a1b5c42282390bb6195c3bd877d1f963cec74891550ed6205c0178d0f25320be433f884111a6073407c81811c2e0ed413a822d1fba169400744fd8ea6170441184070e6a08bc27e823d047221143bd91550ed6343c91f929911b2487446944fd8ea61cd441185c1004e08bc11e886109fa1b5c92745c19046009c39a822f0ea608f43b7922f270e222411c88c91342268c0fc85a30ae6170423985431315222627b85050ea6164441180270e6a08bc10f8fe30ae62684470929725f620723b7c8231106009c1178753047a221411c82890edd221646484b51339101e41187350ea6087c8f184068edf208c0138735045e1d4c27b8505043e16447f185730ede27e2411c23d043e1d4c39a88310e6a222c4428753047a009c11786d711061cd427b850511121644949899d22e2208c3c1877b03161c448aa933b10c2223486191c71322343c99782591ead223611e8083249d22263a9823d004e08bc36b8735043e3adc0418888911708bc01386d70e6a1d4c11e821f289239cc2bb898f111302849278860910b5a0c82c48838e6a4152418c2391fbd19f614489c6804f1cd411787530442087c014830b0cfa06240138979118a07e4257969328924a42013c0270442087c18686b106160624014822f106247bc42bc88b096a2222418c221043e0c2c0c488850106009c11786d702f60c3432980290e6a4b7c418828910ad20c636b928d0d06081c0ff883111ba220c3c28481068a0b7c4724885910a009e3a9822f0dae088410f830b03aa0c343588653031200a439a8025002e02944228e730efa205c34184df004e222e46c84a711b9009e3418027111312bc4f548858e6a1d4c27b8505043e35ec75b4735845e0c8c3a9422f8ea6088410f822f062e0c844d296cd11d108be4b58221047a1d4c442823904760aec30b822105760ae44d2843d0cfa261c11e821514160b7c22290031e923e7c80a9011045e148439a48858442087c7cb8fcb1fa20b1c4c38843233e282c17188b490b74f8c1a1485592de210c4d14847a466578443a42d18ef645543c180b50406464416881d2908b1b5caf0881d10991d9616e82df11611d4e110891b0dae21143b288b903f220743c1877d0e52205c47882b9057604442fa8753121600a447b865702fa46a433f81a3096e15b4041896711fd1d9647882210ec92116110821f10b60c9418581891171210e11096fc9047269425389988e9b082447e472d8f5e4ad233ec221043e0c3418586bb29ad176e11e821f04720c747cb45318472245a27ec8c9010e2182203d6831d6d0bc618b885085d71874b0a423d85e208f417582830442101c4308029104621c418a91a50952129c42691fd10fd101e4288255840e0952176c5a10dbe08148f642eb85e2220411e84fd05ce0bb405b82ea85db19f442342eb847a0bc427e88450b420c5c37182050986088410f8843080e3e647e68f3d05d60bb43a681d3259245b4396880f005e14c42ed93270f791d361108141059a0b5447a440789fa0c5c11e82f1108a23c418d891b10aa168418a8221043e0ba47ce8f470e9a086c20387b10e2655bc99782810106430a3a6c74d21ca438439b92a3044a14548a7484585ce0a144228881840a481227ec2f1047a220427e831510460a144d044fd847a0bc44408885016e1b8c8d2924d01060a1427e822109ee141410f89a10052244c42f958923fa1642442c67d050a275a440c205240a19f418a8823132223dc10f887d25aa097c1328f3c90fb087c12e82631e790bc627e823d0cfa274c14289f9050621d448782f1062a0c5c411899c85e3080c2d0821f249655dca9942cf85e20b34167916c90f342ac7bd825b1fe121de9a292910e3921ceb07833290df1b5cb06486b8dce5952432c861063221323b7c6e3140e268448984f70a0a164410f833711c23adc25a876e90c704ec0dd485f997e27e242dc31b11ed13f611e84fd018e564cb3c485790ae2384503969313dd215e370885711d227d40bf92de90af15cc45c96931215215618a882310a7214c45c831911ed214e18b884f86422322425c2031951211e4818317132121164898317134113f623b847309f9)) (q (ReplayFast.packedGroup 6 0x1324007831511de23a436b88450caa1e0c3bd939122aa1fa40a08d0f0c460b4416d87ea91df080c11e80b5001e0c54110821f010e237cb8f8e9325923a7474486dd059a282c42187ea882f003c19b8029047a02d448588b91236240c262865502fe07dc40e85a70dae105c3bd81410fd2188c16882db11e923b619d800e8f5b08f413787ac91d7078c0ed95ea91a3062c46848e7809e511a471c4af2b95104e20983a12ad1104e06484132d1a1042470c0892289237e043924c91b722240dd48d7915e06ea1adc18906b50e9e05b820301164a3c1d380dd0d464adc38548d184164752466c0d10055232e19091a48e9b062c3a648c78a3e4f4471348c583f65a92461c6c30d6a194245fc4b12d6d153e0fe854da2c633021bfc37f29e513862a784e10a9922f629a95e48c1f062c94483b501460fc200cc0190c1d040e00c810291770064b2748b78032589a45ac0192bd9199e00c866691670064b2248b1803259ca457c019259922b600c91b2914b0064b0248a18032498244fc0192479227600c954a91330064a1a489580324cfa062c0190189224600c9320825700640954133803204ca447c01924e1223600c9130911700648c3414d80320532216c0190859222600c8bdc910b00648d0488380324592057c019015d220600c90d690fb006486a415580320552432c019219900ae00c802a8a170064285485b8a864cf2429c3d707ba3eca411c221233d1fae0078315047a08e44b78823065600a446287eb12f1213e12d82671d05210673682611e5d20c62548b6c9047003c4b7832d130d20467cd82591d151fae0fc84af2e3e0984948476f83fe567a3b2c21f2b1d1d8e24f968086c700c41b147538c2e0afa39ac5cb0b9a1bfe0f197008d5f080c1a546298dae1aba313c5a32e2d176e36c95d88b83198c34a44fd840e597a096c50902591366371958285fb042417e44078a42533217cc51527290bc610396688583054cb3a42a5865a5652138c0731e39033e00c826f047a033a049c02d012504b631a82a4804f07d488c400f847a0b040078239043e04b47ef400f84e204b4013800f0512324c487888110a109c6160812d004e08f428484f70a0a13fc11782f109fa244c47a85a30dc20be448784c324661dec203933b0316242c32e87e911e2189c138440789fa08bc489812d05f2243c91987830fbe081c27b85050b2623fc26c84a5080e242a27ec12d043e08f441882c085e3141427b822f004e0bc40508593001e1a7411092bf05b2110c7fe4407804e003c869818b0d3a10f4b4b42f1804e088486382d4858308f413782c10516003c17880270582087c11091a311ee04b475b9293133a020c430823d0dc6493a178c221043e003c8d188f705822184096858b25d61fac4c742c18442087c00791a311ee088410f800f23460b04939899d05e2268436f823d0b46009c050812d1ce61714408878524650bc601382c1014204b4110821f001e468c2c58eb711ed0b06110821f001e468c01382c1047a088410f800f23460a244d085a3131e04b410395330aea23da096c12d004e003c17880a10382101c2b692d8880f009c096800f05e24cec0508221043e468c27e88f7080e062c485865d24e6243c36f84c3218e08f42d1850909ee141427f92c70c460b6447a86290c4e241c233891885e313f447f850509ee101c2de8593004e04b4105800f05e2009488e427184e2246227ec4070b7a08f427b8505043e170411c84fd0b26322a27ec12d09fa009a2e0c12d004e170427ec0a109f9170620385bd0442087c00791a309ee14142c9898f0aea087c7bf82571fe9101e09680270442087c00791a3080e02842e085db047a13dc282821f1342164c11c8c8a8bb70a2409645c1825a16961448912880f04b4110821f001e468c144840689fb087c43e92151d25101e11e821f1226268411c887d1d250bc61e581c1037e431461f914884e703243a4412d84e60bc418b8407098a060c101823d016a0884478812d04e2221c48b86dd05c60d2c3c181d30286051447a910b120d101e1398317001e08bc373890b2356187447842f9801e324c01342f185e209ce110821f001e468c13989a304e22522139c221043e003c8d18273112604b44a44273804e088410f800f234609cc36d82c199262672139c2e30442087c00791a310c209cc4b78221043e003c8d1910b132a009c4a487630bea0b02139c221043e003c8d1886103fa0b841a5877f02ca2522138c00f0442184c15d4181a9360b840b287da825b009c110812d057103e644787651305009e07c800f24e609c411e826f0516009c4268221043e003c8d188c9047a009400b88b9014a08e40c0402784e6088410f800f234608f41378025002e0be4428886510c2029475b823905163a442c5802685f303e4939800e84e709c406b8221043e003c8d18025002e09cc20380a505f223dc75b858b1d66263a17cc40704e203e427e817f098a08f40fb80b50442087c00791a30a621bfc0e982f90ef61d643b888f52bc20d0c89786a3058e4642298c2210b4a23d488585c0880f09c406b80f9004a005c20380a50e6a14c42ed88f50b4b050c2d24735801e088410f91a312de23dc0438e9b1d0e0b1c74f45db89fa05f42038273047a09c40fb80b501ae03e40078221004a005c05288f512160b3c2c588ff0112) (q (ReplayFast.packedGroup 6 0x4ca05cc1010cb5023628e83d90cea1be41b44029855e0aac15993ea804f550c64084ab192d005e0078315047a009c014887f10b21a9c1988861109a21440fc817d002e1dc43c191f32515005e11e80c1017202f40148859001e009c43f8331109a1a9c430817d10a208e40fc8025002e029441e83150442085410f87290f8605040bd808d051e03ec42e910b1046210c4368849265221ea0bdc029004e21fc007885910a20cc4426808f10ce08f43538861047209bc110821f1e6e0a2c133858b1f9d023610a8029004e21fc007885910a20cc4426821f04420c5441e8025002e02940fc823d0d4e218411c817d018202f405c8141011a1bec3b087470de61cdc047886702f608bc11484e50526074cac682c71f35074e014802710fe08f413781d2845f00a442c802710fe214411e86a710c208e4137821f1e86074e2c5828a82f7087c2b682671e5e1d941638dd1046905067378e8d0346044401980f52b6a1bcc74b8737268d03060148859001e009c43f8331109a1a9c430817d10a20bcc11e823903f2088410f80c110ba05047c98db70595050610f81410592074a0a0c21f1b560b1c6dd40c180522164007802710fe0cc442686a710c205f442882f303f2088488582d510da050426381d28053009c060817b12d6003c00f80250a0a13fc11786e10dba1b8c4af896312b616b4649886b0666105c01483c6845f23c400783150442087caf087830ef61ca43b5822f11820ccc04380292c1e255c0ea942b250a256a117c8f1047a02d40078315065e252491f895725064a3c4a7417b847a02d4060800f062a08bc353833104ee22e4464823905a657843bd91550ed609d491f86a911b24a2c0bd8965251e233a169c00f06621b7437188e508ea2372166c239016a1d643c1850284ef003c11786a7040608f405a83150a1213dc28284ff059a23dc0be82d30eb21dc43c195e106861a8435186dd05ee09dc48c82c7108623d2169c203047a0304137828b0b5a0b4c044886b11fd0b4e388929f04790b3611786a704060b3432382d30f05191e00783152bc248cc1a186dd133a268c42a848105ba224a169c0872de608f2166c23d016a05f41798711105d08be1018027001e08bc4d28029065623a448d823d016a20bc4fa88e91236021c00783150e1a056439387812856578450086dd08ea282a117c027123608f405a80c104720b340be818311d227d411782d30e1605648aa87810a0709d4351960a85a708f405a85ad01b2020c04589cd076a1db2166c23d047202d410f82f31b9208840e98141059a0b544c342cd843e0b4c164c2c9059a3e52179c23d0472003c18a87590ee209d4354928a85a7003c18a8221043e0bcc7c987710597074c1658fc8804f0b4c11786730182009c323802710ce1b5c007831510ea211c25882070efa205c43b857710a1009e42c80c10b5a19cc00780270106140c38e887100520ed43b683368e3b003c18a87c510e9140e36b80c1001e0c54949921d0dde213442288710efa195425788170e59009e060802710ea4a4c90e884d2e3e21c2013c851018216b40078315047a1b548b882070f061df43ef8751102e009c281887b0dd644a42b6826b10ee08e4253871c8a0703040078315003e13fc8d28503094e21343ab8870804f214411e885922e21df43a887830fbe0304007831508f221ec23d836b1092009c42691a50656129c430887104720ed4712826a8edb1d240f081d910c51d5e1da818b093a109c1c8840e8e5b1a0c2b691288c8f5a0cb0e45a7810e4482245c4b1234910e637691ea882f103c23f846b07210e9e1e38748845b168c5a640c1847a03042de822c86ff050c0a2837e818308f432380b5082e122c21c80c1001e0c54012821f002e0e9c2d388b911921b8c8d2928f0052215c46788e90b165a7a2d3c205001e0c5411e85a7241e1cb21d3c23d016a003c18a89d3121e267446e802911be27ac36786d70dba0e9c50089fd138619942c5969a8e5b23dc014890a8c8f105c24580c1109a21d4430802910e2169e254800f0a630c548d24417882e122c060800f062a08f4426886910ea21440fd817d0472343c3ac87570fbe1db494586a109b5105e24580c1047a105c4e9890f11ba08e40fb80871a1e499c94f448b8182003c18a848b240e21d2245c00f047a0b4c20b8a0113a60cbc4ce890f047256ec68783a50eae56e43b6923f13d50b4e0078315047a1b5c16995e0887303044fc8417801e0b4618a9206818308bc3d682d1047a009410f8017014a0304ac488511206105c1fa83a5256a1ec43898786882f087c0128017014a0304ac48505078a10e2060c025002e0294377800f047a0884282821f0ada1a2c2c583c509be47dc0f981d50626105c24589bb10ce233c4c780c1010e1d3a245c23d09162134434959710c1122e0078315047a087c0458e93047226441d38998882f08f442888b911fe242c05a84168873009400b80a5047a214445c88ff016a10e448584178a62191a168c7ad05a2214442681f910fe003c18a8025043e005c0528337005221c432a84af24824a32168c7ad11da003c0128017014a0cdc01484170b4e087c92082d113ba234c36b88e285a3087c920800f062a08f410185a705a205fc474884525221e0c245872c8b4f08f405a800f062a27d446c86d711bd0b46101823d0b4e) (ReplayFast.packedGroup 6 0x368428a939526ba1cfc07787190bca377413a85e70a0509de71d8da10a2a051c1e58343099a044487c844705e609da266cd811c76368432d83430d8a1adc3288515028e0f2c26584cd05e638743228963026a04ec5588b3309522cda32dc34306e738ec6d08515028e0f2c6f48df5006e5314886879281730ac405c43439bde11046c0814706d638ec6d0851505f243e49ae873f0e7a03dc38c8803022e067472383430c8a38a4301867506e5183e35b86c5088619422e2c1470d6e132c26786c50ca24cb424145578dea1ecc7084503a61603bc6ee82b3055509d6985811701ee09d227ac2c72c351346b7d8736898300ec09f44978a263262227c035238110065eb8bd9094e2f7a1d8c3b1001a598a1b9c4cf099a37848ae8e4c86d30bcc70e4343828e0dac0198d4704524d7439e815f100610cc26584cf2782356a179d4c50f261d045f342878a2600d488b422fa20a00d46a741ef872e0dea0f2cbe70a4249bca6241dd8b421b7c8fd914d0b89060e05b85a124b9051e11781eb0996079436284cd03de0bcc6088d111902051c20c940303ba0c541b993e70c1e18740c18cd3172e0a1c1a182d91a3632e423e82dd16350a1e26586b70d8a0a1c3288d1a850f07e426584cd1a2219742688d07099e342c26086250dba55cc3c1877b0ef21dac3f48497247e100462788df050d0d0e0f584cb0d8a0b7c16c8cb883bb07740f2834325620da21a1c6bf0d6e4fea0a3c2f3099608bc64086bf0d6e0dcc9fd837305e6132c1178c81099a34442678d0b03d61b1418a818306622e5c1a18111026a0ac40a38b1b05b2051438f82dd19710d0e265822f05e60dcc35b86bf19020cc430e869503de161c5cb832d062a111c1a1844f045e132c2688d07099e342c670879d06f235dc0ce8d50889f132c179822f19020dcc30e83a3088d0d0e265834318210dce17984cb045e320460881ef03ba07941b4813b11aa06f40dd83150687020c2658cd3099a344436486b70b9e15b427a8239050a313a0c1c17f03062e5c1978cd2850f0a1c54342f386e60d0c1b984cd045e0bcc281836903de1afc35b861d0d320c54227948a8a074ffc555444f86d2187411782dd05c607ac36285dd05b632ea1b9c2f303de08bc36284cd089e196c1b9850305c6155c30b85dc8cb7113c179822f0c1e5a2c35b86c52b89113e22781dd03ca04ec32d81bc889f113c35f850312c60a4432dc3152915113e11782f30db607740f284cd089e04ec30781bd1a120dcc18a94fe889f08bc17981ef17a2113c28146478512290a227c22f099a31fc142822f0d7e1adc0ee8c3b089e47fc57f92c5065e463497c869a889f133c11786db09a2080463e8c7b0c4a051422791328c1f1afc35b94c885e70bcc3074557a646348a179c2f302be08bc0ee81e5099a13440979217037a456401c847b1ada03a4054948100ca36047118dcb1c3e155c3238331022e342438a86f526fa0ebc253837919cd191e26784d118fa31ec1bc8c6e8c1f0bcc11781eb0d8a11f45cd860f05be0b6c5b9460f86d21afc35b948b062a191c34c42f3845e133425482f308fa3452179c4cd181e0c840f586c529160b7c16d8cb683df07bc17981990c1e04d41a1460f85e607bc088822f099613343078c111a22346458d817f03ea48a419087830e52051c0d1460f85e608bc26684a903f6344c60794cf05ef1f8c3c2922885e707bc17982f70276140a17bc1ef088608bc0f782f302761afc35b86950d3215b418a82f686e7508c58c42f3845e0bcc5d18b9906e62aac23e8b9b1732202423d8b8486e708bc2658b970dbe0da417986bf0d6e080426d87dd10161ef4903856d2a2107be11781dd03ca07bc0dd860f06e62e6435f83690d6e0bcc2d0865b0d320c5434a856d10491a8623e8b9a8cb70da4323c61d06850dce0f783731b01183e6c081e503ba07bc0dd822f09962e5c1b9c19d1aad0da611784cb099a0b2c68e8d11095e2e5a165c509173a129c5ca41ef83de132c1b483730596457c72042cb8996133411781ef06d20dcc69084cd045e0b2c21a84cd045e142430785731cb619e4903460f83ba07945ce82d10379142625484b51a2d140e11784cb099a105e0138c8686e71afc35b927e86d30da426684d122b2388a1b4c1ef1c5e08bc26684871a26303c1b48d170ae639021b4c4cd045e1afc35b86950c3a31fa1a1c22f09961334a0542cb981e129c60b41ef845e1afc35b856d0b2a07bc34c831505960cc417bc4cb09a2320c640882718f50b2e0f78e59099a133c169843105950b4e28084f30b250b2e165844683df165426684d122b208bc36486bf03de133c0ee81e50a461a4c2c981bd0a02157c72c83110862360414082d31bf237140cf834285a70bdc35f81e5062208bc16984870952373c1a1cb7d169208e45ac42f78d7e0794188822f099a2e546078cd1189a067c11c8dc085e708bc26584cd09a2341468384a917210b4e11784cb099a34445cb848704eb067c6ff422f845e388c1e68e0f04ea08bc71183d51aae0b2e1d18e28845f4fcc11742c980224e8a147c5110a2a36a213bd4031bb109d61178e4107a6388a117c4cd09a2456472083df1aad085619e84cb0dd2199445e41d38daa49f20bdc18b25120dcc30741418b9a58e2099c5830b12142a07dc5850b1a2292060c6150c0e142a05ec0cd01a2)))) (q (q (ReplayFast.packedGroup 6 0x98673f82611e8127ae12688c10e5927a676c8f8304b23fe24f3d2071901279619f815b0fd6442a4f1d58d13c60984ad649e39ce2096c74749c3849e093427889c28dff0c849b0430986121bfa4f0c31706462e0a4efc323062e333a4ecc9d916220b7c57745ef8bde0aea4eec5810b0e02bc4ca49db9972342c62795011a0d276616e82e31965275eaaf8b0893ab56f467049d395e24e4a4e8c55d0e91273e2ad8670939b01eca4949cb8c6a0b624e4c4690c7a25fe37c897e938f008c126466d80f6094a334c3130cd219b24e2c249066d270e009837493830a5c19b49bf977212d42538baa931317944c449bd825200aa2b5c6bb0ad5256e4ad872c9377407c322906e93732454a3e49b79e0640c4752902b0aae40ca4dac7590b2115ae2b5863493634ddc22349af8cde3dd24d6d4fd1bd625da4d5c523275e16424d4c58d0b0a18d24d3c6f925d9269628284f70b21268e877807306560932460c01b11812686189833687730ee43a4499f8662162c055499d828e0e424cdd36b071d26663ce9148932f14549ad49958c6a14ca4c9c0c10ca1264631885ec931f1b94366498d9cf20dec75d498b8ab62626334850a8c6718cc31b850a930f12d45b1498594260b7452b49838be6041c214815c9303091c015497f8bd2111a4bdc019118519b6336850a92f34c0c22549778ee20e3a31ac6390c6a142a4bac66712e722cc250496f84a625b628082ae8acb1594299496bab5252620b5c569231603040b549699d823aec1cb8ed092cf157c28548c180460572081c103118125960f8874302ba041c22349618a660c4c2f5863c8d8b1b140d981ad12412576180807b1b09256e18081f092b30dec75e49578d161a442994955919207c24a9c1672a45254603b80d4929f56dc241494d841206e24a5cc4305ba2b624a4c0311231251e8239057072e41324a2d4df1fe5250e2cb865f0a152506229838c927f2294328493d811e022c517493ba9d23a92382c6450a221c1249cc6990d7614e40574937a1d64522497c92f0d7617b226bc07309ae093249ac071014924ce31886509227244c75a49318c1e1642497c6130dca1a5a496c1e1125707640de49298d761ac4328492786460c845c7492580e615a48c593370791248e1908b8a924305740f8491f8a5a2462307c8a50c1d1d5e43e8756923b1a3437c491b80820fb405449198a2651ca48ac17102f207c2489c6451d71244656882e31891243637d80a892175a545bd49098dd619942c388a50a6616ac45649079cfe19147404905915e07c2481c101005503ae07580e303e1240602394e691fb082c0c481ba91f707840f3810e91f31b9447bc0af0d2923ce30b931e91e329ac16f8a7e91df22bc0de48ed979623a616f896291cf28f416f8a4c91cb0ceca5482be91a7234c39f48e382aa118246ec8b3093d236e333849a91b30074087814b14dd234e01687190e0e51ba467c04300c52326082815c91834ddc15f48bda706088a449ccc32ace2cea446c2dd1979222637784829107147c9ca4095805e378c04a487f85be32ba04ac02f012921ee2eb935090ef00bc1338f7104550dce133837290eb154c88348718bd60aaa431c33510c60cda436c565079121a618482528aaf03dc0ce802d0aae1c5408d43b1a21e1c948ae41198a2e154c1a984870bae1f9c276879f0f6e0ec2062c02d0232361a04dc0c5005610c404d88b3077a0202433ce711e9e06747744861877a127242ec4b5094e2e1a42cc191031a00aa42bc07d078d215616e82e31975109e213933690a31484a62484d911621260678280908f07848ab90c50b621052422c511277920f6016819d2201209628890da8feb03b40f847eb860a07c23e2c51d23851ef60d581f08f5b01ec0f8479d878a0f0c2b2849e8f2b1d049ca47878a3608920a3c14711cd1dc60a388bc8edb051c46d4141828e050226ac14709a91d960a38f148ec3051ca824759828e55b23abc1472d651d0e0a394c08e5b051caa6471f828e5a6238ec1472cad039e0a380e68e03051ca1e46fb828e554a2f4c1470bd11be60a396108d9b051cb0b4173828e05ca364c147224d17ae0a385ea8d8b051c98046bf828e4c1a35bc1471119041e0a381068d4f051c44446a3828e31aa32ec1472375196e0a387948c1f051c44145e5828e44b207ec14701f917160a387428a67051c36641f1828e07c2281d0c912d10b2e5d782ca899f00bc0168ee8899b0b8cade44cb8bce35e21b9c22b005e4db21b4c47912c50d8e29987e4868705fc8d342f38e0253ca147c26707ba2eda13bc02304a509d63c7836283d7004493141479c6a09d422182750c1e07ac0af8e3b028e0f2c26584cf051e110421b8483072a0d0c13b8d971b4636a42eb91b884ef0d0c0f5815f099609d430784cf09060e5421b84411c760a3c6d6814707960bcc70e8e130c8a175c13b434384ea11041b942778a9638ec147814707961fdc3fa879110060d847138e1c84eb07ac0af82750b8a500c36286b70ca237bc71d814707960afc14789630c8a36a4219836884eb07ac6c08def087e09d41708d6d1c1e38ec0a383cb0a260a1c179878b26aa366213ac43f1c7636d46c082751b2e14549ca8d6d0e6e5bec70342759c7636d46c081470796144c14382f30f1243746b694f31b3107ae13b90ed0d8a07ac13b82db1c76) (q (ReplayFast.packedGroup 6 0x19941994d1ba60a4facae443c3a31e4fac1e148c9a542346a3f5c8c90fd53c364b182e315cd3c262179450923310dc21a82c3038512561b28495123107de0fb8a229a6312bc6984af1a03e27d69e28f4c84bf27d412f8af09e0f2c5492f8ad299a7334c1614efd8c1218642854eef85764edc1614ed987be3a92769d02b206e0f4c8194ec5a6e243026a6cd4d203d3af61eb902a8ce3159c3384b7996f23aaa75bcd0905553ad605b88de9d6715546ab424b84960a02758c5b91e7e034caf14ead836e02aa751c63505b53a6eadb838b289e14dc16d4e979bae54641404e958b72034c1404e9186460c5c5824e6d8a661dc431e49ff8c6a0b5a12fc25f04ca3ce24fac9ff1ea517f62fe8e6d13ea3d4a4f9cb0f0ae62c4a301cd09055d17f673689f32cfd139630184e50bf90f961d283e49d1f57f48a69430937b1e044058e728b8b04f44de40e381c61712746c0731d0f09ecaa74e839faa40dc12d8f4c9ce715cc2e1410982120c42737cd09055939b674f8f4904ce40625b6cb6d203d398644c840e9cb73b441cb8ec09cb332a41a586dd1a7139361ee8e3c9c8f00041cd4e4184c63b8a71dd009200e0e5c8054db7a406417a66ac5011b6d2e7666a83191739389671283909c2f145429793f89a4334846f3ce171bcd38d629782309c6341a45db8f7a947b3df47688267215d282e51e8a0b04ce09a47ab4e2f9ede0f5c7bf49f993f23d1a5f9ce7317e506960d285ce9c4b45dc3b84e238d1a1a1c4ca4e1f9b86432270ed3e91edd385e1ed8ec49c270e0c1db850a9b33077c6cc4e118c62310a0dac221115d06be0da81af03e1383e19f8d0925c515ae361856a9c0f13bc8de4dff805634260828d089bfb368c2ca4df9826637d62d585388ca31b1c35c86509bbb062caf74405a03a10146ee83cd1d45158629187590d0e16421e0c561078137be7b087031cf137a637286508acb1b0c35a93568ac315842b24de79d760f548324d91a0de2edc7c0435786ae14546c84de3a7de4dfc2da82729bc30b8c4b14ddf867e18c43ac4dc19b825a8a6eed01d1d4136fe01b8dbe971f12cc5c74dd98d524a3249fc6e5127d37463728698932b0cfc4ca4dcfa0aa3b3c0cd8f209b974c0c49b4dc5a7c236fc1114dc1a60643aa4e0c2c313820afa5c3c031170d36fe01780331cc136f660a8abf099a30426ddd6a307e536de27985909b6b18346d6d63b07e136ae44c84149b531aec35e85389b47148c34687590b25365e36e8d969b43059c4ab4d9983ae06e24dfc4d3137d237e19088de9b2f0b8ca7f4d6d83fe35b2073c06f01cd22c600788b09b1b54e4a484c6b9b024a224a9cc6b2a5d21861448952908b00d4422450989661422014c5e70051216e36c885a8327064c4304d8782a648ea099c1331b030a2400b4d7b80b6015402f8017005535e62c385810512005c2854d778a3a46e26b6c5a32d41039e00d80e69ab70c84b824d5784ce4492448d51d1121354644285389a9f14bc7d04937879624da6a6d3d3206d351e15f82fd05850b6616c951d11012536007812b129934868458ecf07a241a268bcf4d25ae407a450d51d1141345668182e3162523a64748c589a2740dc80f83d920652bee17182df15f507be7a79021205207bc81d4d1195ce0b7462d4d09821207c2682d08b1ef641a476783d103c9219602b886502aa041c2304cf7980e0b7c5f04917910e0b8c48b4cf3a9f2258a673cac505c630ba319c6330a65333e6678bde99b756f46014cd3857e0cb415743c380fa0f0a04cc099013e00aa62ac483086e3152668cb53064a30da5fdc31917f5333e1928b40998756f46174cbf8d7a1a6a497cacb09622afa456c8ad125d2aee565831b157532160a28c84997b2b2c1928aa2826330241928b46824304c4090802a9977481c608487390e60cea65bc519222215f2659c6350a7128364578a0c995f481c60148ad915a18b42f640c18b5216ac06088c2993356f45ec4081a89a04e40404c97835e03aa4cec771133923f647e833490bb0f9c9d243a9875221745c784a919ed322e459849c8103077c040888098ff0c8c5b74c0fa6ca303a634c02300fa24825bec31706422df2185c2970615319e6f28db904ae364a632cc6718c631a49998c6498d70c5c1908b5e989f3a7c7a482591fa131362c385810b9a229449f868702810c36188818d10e20c32621c33f110200ac0f8810905b130fe1d081c8981f36546a582591b792f76459885697af4eac3ea4bb982861dba4aac2fd12a92ebe75d82591fcd2eae6e382591b39248632e892097470a5c9294b959fe209647bd4b9187b638c25c3c0351cb92e0e8f784828c6f18dc29c4b6dab4a40ca5accfd31d4209647a54b3b8a4a4dca599c6112be926860db89a106752be635c86cb0b9d280e501825b04ca3f7a578cfd11e92096c80c481190223cd256cc6b324f52ac619b833b052e0c4a535c25b04ce3a52136c32304d9299e159941e93430ac44d04a3d9da63dfc1319058941b216419b4a0b9cf209947584a09a0fe41b41cb90ae86eb0fd41ba4a0787ea4dca502cff504ae4162501cf3d04be3d5a500c5190cea56aa4ffcfdb04ae40624fecfe71ec2096c83649fb8ace093a4f0c32113c127e62ec8f8093ef159c29949f584c63ab24f9c26504ce3a7a4f8cf4d1d4a099c81b49efa34a31d24f6c52706e9) (ReplayFast.packedGroup 6 0x10dc74f83cb072a005c6e782bb15e2097455c8825213a453c14b8bb713762e02412cf611efa3e043228824917b00bc45e4e9f955a1062718d047278a3d5a20cc4730e120dac20c4d878f1a0b6a69bcbdf168212d45ec41399d0e14ca093c139024e00aa20cc4191a6e361ca0c95249b0f106469b870907e20f2c1ca898d15e238c412e918b15b6361c2604e31968238c40d091109a6f10643848d37013a049c6bd4d3788321c241f883cb072a005c21b8139024e34dc6e7d18b00fe5a8c99b95e700560e149814d3784ba33cc5a44d319a6212d42548d3688331c241b5841882130aac08482a8815b02b46e748ef8abe46da20cc56d002e0a2c02a805b07424c0c20c81f311de562a5beceff202e067474f441996fa10625bfcf15203d2df64b18f0d227a5b447894b499e9a2edc80f470988f61c22495cb7d16fd1c2623987088f8f43241454709874224ac01d80550f8e16541ca951b218610dc05584410b2a005c09485c5224a46c486d898d1a0a34843848b492086481c266832115552d265a481a12139458e5a78b5109fa28aa87ac55f12fa4542861c92b02761f1a749d5bd15892fa6ade8be89c3f4f0c05592c5055d323e13b85329303387c74a49598dd21a62495c2c30f8f11ec23989630dba457c647958b0f8e04444958adb22c643d2495d15f191e1f1c19f821301560b4c2ca83950882430c1a6855f13020b5a3e3c47b12b214946eb8c8f01564eec2ca80171256457c12ec25d1d261f1a8b6c08717a125662398c8f015625648af516b811628b28b2cea106f639c24acd58b12c60e5420c8f0d2d165604552808b096625624c0c01700aa016c14591b71a12260473750c384ba0dec5d7427f84fe540a794c27d0515215e42b8f292d09323e8618c8f007e52042ca803f2a364f0c865c8490515323e14590c3191e16548fe95ff2786432c29280412a322122865d0c3191e0a2c2ca91fd2bfe4f0c16984472a36119421895b90aba432a647d0c327860b4c2ca82ad258a016ca40441992c6111c20c84652b7a2b9c6478e592a7a4ca2861c1c1025e430a8afd15f12c5430e23990c2a2c756f41a58ae714c61dfc3c1808b0e421c44b489438a2bf2adc2668bd8a1870a2c0e082d30b2a430c863951b069a0b6ca468adb23fa43d41408e97231614942024e9384c6095c749425d9cf23cf412e8f56904b39e47bc80312851152e322882489a3453ca2d84d10c8a152c3f787f921ba1d041128f3129e63daa268cf811f8e42042688224a29f41ac96b8f7c959b2b344b150518d6641428a6c98b062145164dd906aa2871b0c4244acd85c62b32552c2e3154944f61718ae8895b555425641ed83da1b2c3a4499d83b2267289bc3830b6a103a217c023021e10bc1e3513591321d22898d49d037541d628a8f69833a53da7b2cf65005a00cc73c4f659dda00bc732492b8dd24312056c92b015902f605e84149b4b06cc0d6865c974f0f2c37e4ba1a20a3c5a5bbc0152969101e83a84071ed214447b24b5b96b62ddc5d39501174135966d2819d1ac944b62978496a24f10bc6bd5125919a1052890cecf1ef64dbc7f85119867a0a9a888d0470dfa3d5a1dcc02b119a0ee2883d37b044934ce3b8937e895b34742568d329257067c0d08e64908f1054423892a9a6334c469e50f983f6136a0c0c2010301192636d8648a1eb320c52e84fd190143ce0f081d9037143b603c8dcca1cf34041928b8aa1bf3c4496b8eec8fdb168c3f648cd819a2332845c415019a5a1261ed5bd193a422c61e434d8d660d3286dd4d327e1435e1c38636a1ab066c6be50cd8a3e4dec860434f869e0d5483350c5815e1a6285ad5f1017d41d6203851f0a2a41d284ecf5725ae411a84cc0d7012141c68388ca8a117168ca8f5087804e3282426c29d109941c68f885c2a0bf00c473c50518d761b0c363863290af157442b504d9b9a3482789c96305c62b82486c1b1121924262c0890890d301ec43442778ace0c1c13b871e90ff21fc67d499d83c207b44ce4a499e26481c5244b7196e20b7c5c64a49949202245a75043950e021c5cb45a7840a169a62dc96305be316a820c5770c0140fe61782df17d11a5e0578696a07b32ac16f8ce4935f0cdc15889ae8f5b01dc3d64c5798ae258a81dc83317a140a612d8ef898af0b7c62b501dab1232ea80ad1890e7540267858f57208e04748295003aa06256a7fcc0a3013a21f20b7c16f0df6329a62fc93d18bd2ace1908ab29fc71e3420d4f2b93be2fc418d8c088263249c098493d927a3caa7efc2e318293f7655f8b1f15a62aac36e8fdb816a237a7e9d29301553f469038d10989b313430886508dff1bfcae641d38d920a2400b85a90b5625ea0a1c14303a53f3e06085ce9f9b544c5654fcb95460b745a14fc9a78e28427d9cabf17c70b745f14fafab7a30c27d0d03f208619e481e4f9f96260b7465a4f9d8dae59427cacf9515893e6eb5183f095670c8c5594671860e19c27cbd1232a6a037a7cac2dd17d13e4ea868abc9f130a2400b80c12c6517be2f78eee9eeb15549e64f7188ce25fc9674f43aab6258a4fbd36913ee50ba7a0ca7f05c6286279fc087154d3ceeade8a489cab155472a4f3980f20f1a79bc1e51e9925664ac8e7c9e5f29341718a109e5301e40f84f1b923a1a1c3b88d789e2b0dec7a64f138116023c9038a329e1f))) (q (ReplayFast.packedGroup 6 0x2d5436a8c7f0fc61e140c08b430d5e0b7c23e8b5283033f2c551805d1456081434b8b5518fe1f8c3c284d316820604314920283030c540c046978d2e47b45a946979f962a8c42d8b512b7a134c0c0831505be2d045a186970c36521a34bc6e711723f2c551814f16623a8c27c861d0d2d2cc62c085871d45216e42d91ed16a63f2c551805d14560814a6787dd101616f426988b922c6060416f831516822d0c0a78b312be6170c2fa856d05b6351435986390d2d2cc67e58aa30a86478a42dd1f716863f2c551805d14560814a6787e30f0a1b7c42d8b4b0c762d1242dcb5523da2d4c7e58aa300ba28ac10294cf0fb6207c2699205168e216c2a181810cee19e459852059f9611ec55151f7a3da2d4c7e58aa300ba28ac10294cf0fb6207c8fb8b4b05be3f2c55185db23c547de7e5846915452d167e58aa300ba28ac5a295e0a3db3f2c8f64b459f962a8c02e8a2b16aa2ed43148ba316893f2e5a091f7169e483c5aa86d5240a2d44a4c87e30f0a02fc8fb920f16aa057c0c08fcb062a0c6c9015205a3ee2d3cade8b4123ee2d3c9078b550daa080426d87e30f0a0a24515920f16aa47dc5a7820102be48147e5470f8fba073c387520fa3ee2d3cade815f05c63f2c5a989911681481636b83490c520c54901d695168947e60ff862505c64ae28fbd1f708ea2d4a8fbc46327da2d2a8f9c0b50b46153a85ac2e3216947c60fe86dd05c6448eb019334881302dc89184090e1547b623e8aa2a2eb02d4102917529dd4796b33848ea3c711ec5a351d79ae233e28eac55d2d61382615382a90046382209fc0fd027e1d0a8e8c2671e9904e678e8138994700c465192a4970f36fc5c346278be2189a883c20703fe2c6a810d379086e0afa471c51f220d18be31788e29e9f3d3c37e9020a39756dc4e951c58c3a170262cc2dd18b11a0e36b8682a38741b483283d320d147061ec96d4a37b084c3a14cbf8d6a32fa8ddc0b1082916662cc80daa3730f640f24857881e10540f38856a36729fc0438b8ca363540c3a445e98bd218cc21842cba54e0b2a027c459009d46a60ea9284a34f011c06a50c583c2043a5f7c6e90b1a431215ec2bd17dd468e1e88fb6a343116424148979ada225a071c05d01c5464610381ff15cd049e0078126a313150c66151878ace09428bbc00f0dd21a5a8b8c6ab281d45be2d19532a29f5a8c1fa514d87da1a5288cd5d3184a2eb243bc8771da1430e348868b0b0a18ca659ccb307e921de7be8877215d42e65c58cf52e3e3402771d0c321713a2e7c090b304ce3b52027c04f02b939668558ecf04ce3dea691c3cd03c92fa6011829d1b0906069038b4e82cb01741448be91d2607fc66186dd030205943bf8e58995b59f469185731a3d19c62f586710a652bbe745852f1dc5046610c8118829332b4585814915dd44462978234a1af099c7e250cb8ee20e4243bc877211932d668182df1969430e7c3825b1ff542f67fb825b1f01313ea87949511312eb6007914c9227258c6278bad12253fa69038cf89eb3481c67e4669856619a25d6cc4f1eb219145d64e5f976a2f6469b91a492df01ec684830512dd321e12e80ad1681261e12b82651fd119ae308869c8923124472f866a8923321c4c38c80871712441c54ccf87e645245e84bb5976a333a84ec9c10675421e1408e952ac5248e4918c04a0030a0cb5145618d761ac42b04cd188d24fba5ddccd106460c845dd496d85f625b4a784f8f9ffe3e3428b8f8e9fff1454288850f1f2119ae5b784b31941126e99b918b04a619ac24d4a6b84d239fa130cfff04c229ac7ff48c58b4623127f2cf7d215e096c7f94f15a17a096c8004eff86760ccc33295f49d6f303460a8bfd182620246054d259d6e540c08441f78e4248aa087c1e7021e23320fac1f503ed32ceb51958898ff1b5426d4c2b8b0e16046598992976b0c8463f4b919722354a548c4a5185529b6536925515212ebe191928c90e34464438490d815600fc486413f835a04fa5d4cbaf1ec12a2e31c871c804f009c84344c78986131c2648d24946f12d42598a8a895b28cc51884b1146d105e05b96e4804f105c01384a519350b2e25682cb172e2ed42558ba89d3f080caef4e5f896212dc5b446678a6614e43334aa5954a258a4eec8a50bb923ee14088fb1091264e19f89dc911b210c4c9411987a60462284c2e31119060e3698182895b14242564d1ba1d6346a1e1d0eb078536062db81c882f736040bd4dcf8b6a435a698c6d722dd092e065824a84ff158c13f49038442240a4b3c21f12cd257e00b828912bd19f633e80169367005c14489b28b4b169400b49c98d6627224c1c1e71305258619e896082d7087c0b549ad872a26b20b2c2e102c902060f3808093330f2c4cc49dd8dce27724c9c631132522ee29188ba94030f645004bb985ba2ee2456c00f1159267e144899e92130cf44844c8f88f604f22cfc59d0b3e1f925d9ce87191d2eb67f282591eb92e066988bb31776129c5d6482593164c1209ec47302790e161c2912489a341bc9e28f80883341a49e28f7a827b0e8420c813d086e0b0a09ec4650e120f2c20c882507da3a7c996813d0252329c03789352326501c0418213072a0aec2e48743058a0a5c865951b080e2bc426889e11c6126ee5be81a1033e397a426c29f10992096384836b08320fc41618129027a) (q (ReplayFast.packedGroup 6 0x12fe2c585cb0d92454425f814112ae17be34385ef04ba23b225fce0b1722354c5d5966e874f161c14480170b0218d419f858b0b9605044c986630a723a8c91a8e9b28fa079c1d342a782ba05bc13a85810b0e17a4373858b0512005c14285cb054e12fc6908635132a48d4331947d2d0917a61448017114a18442ee44bf93b2315c09a861d057e0b0c223832d26ed0a9e2c385810dce162c2b68289002e2ff453c8c45016a080c1538c5f0e9e331c4848665132a40f2153c58b054e4c5c63742a78b0e16043738289002e1a2c3498331132a277462b427596da09d41428f4d054e106637e901e854f3a94a7e804b0dce098c12c90131faa1a2c8e789ac84eb2db480f858b17fa0a2453c856d050a311405a8203054e324c67091330ef645543b5841904e90a9e1448c5f22c909d60cc92c5054e331c3e882750e9d10666228237239e343c66f42a78ce64b146638239247e12fc7eb416f82ba161c2c086e70512005c2de8395074611e414285cb083201840b7868b0d2626542038adb16da0e842f48ea1204a3d2c811802f054e44343fc45e986c21e2c41585e9054e47d47d645e9a78a3d420b7c28908e6160400b85870dce11e42c5816f0bd21a1c7038adb20262db427d83a1088614e40e086c7173a084c692897c8833172c30e84190bd3161c3738289002e0e8449c44198b0e16043738289002e172c3458995065a187423d8473074611e40ae8465083248e41d0805b224a008c0948103088d106614483310426161c2c086e7002e172c3458995072a162c02a805b083234841e28bdd21da436c0119021124110664e98af0854f14442708549279219146a741bd8382321a0aec58b051202ac0ae86c70d960a9c4758e29037a0e7429c41bd82ba0a9c144858b0156078c0ed81bd066223ac36586e7067e4f0c43886930d821b1cac88d7882bb172c20c83a3083211e4232847b0512009c2c580ab05924f0c2c385810dce005c4bf85e90862111c2fa8e230d0e18740ae853315b6188c6bd86fb03e64ae44b145e98512005c45b95b888330a24013858b01560b249e185870b021b9c00b8e2908321a2c34984470bd222dc913441988320a242c580ab004e0b2400b81bd007222ba268c6111ee11066144858b059202ac1048a6e83df112c03983f0837f07840ec81ba82df0a2400b8efd0b16411205ccea5033a3c0a026ce95009a421a013c02701561104653807507de02e42c585c902de10dc0c983cb08862434a3e839508f207ba05cc027194e17240b7890d09a2009c0558441194e01d41f784190b1a16140df806f007e17240b79407126a110c00b8483027a02e44ff91bc8833009c65385c902de1064486c47328f910660138ca70b9205bc20c84d188ca51f220cc1bf004e02ac2208ca70b9205bc21b81930886120c0558395079607be578841909a22e04322914503ca3df20dfc027194e17240b7847928f902ee2c48d510265009e2e481b10356005c013809d036e4b0c3534027807e02a4097947d025e11e401f80a900ea520409d81b7088611040df82c90362172409781ab121a079c232874308f211cc01f80a900ea005c21b8c8b290204ec0db8443088204f42e583a1050230ac4b18b31004e07bcac0968b1e1a02ec566425f937e34ea0dfc69d04be33cc0df968a84bf35347d0825f182d055e0ab82d495773a4455d499f89621bf22e4d3db054f0a2419e833f01062be44cf81010b92366c153499f95f20a242219163133e05dc5e6499fa6d2110c36081e3133e0aea5e6d369067a0cfc80b8adb1ba637946dc8c671799405e9b481e3036e21ca7d0cfa12036405c33a9018a2f32be49e5411b806a046c8bc911698c309546304411979e2f4c51d8bcb17b6541c5ea431788222f7c18b8c6c882319cc19195cc84ff103c13f8410a2c71b1c2ee93ca95eb404c75282631e9912a657b8aa709522bd24f5d01320ae191482d47eb801e27ac63188590fd64e9a351c00f10b21a8a7e5c55d1f9537fe110939b00fe37fa1abc02f06ad381e27c84ef1c46381a598c96317b22cc45ea4ebda06e3af4752514b9fde091c14b86c30d7a549a898c50b1116092a61fc6bd187d318e46087ac973b44c45ce861d16c60c646315131864a55c24a1c52312861352845d08b27e141164a186990b2d250e2ad8942933f267c4d04fef8046004c12388488cf319e42724b41805e2d04275921a9fb30664a32439f80960e7c0314fcb8a4a0f9c2c94f5fad5a0b5a05ec017007602f4762cb77224905be0ba816e8f2f18c46f440e3836e038c3cb416f80ba05ba6cdc3ed1b351fd607287f49b4700f4025846708fa378c0314d458a1e1524922911498ff01f44dc414397962f7c5ec8a3b02862ada5ffd20910952d5637385ce96a7316ca59957e81bb0bc406e411f823e51a2423c84722952d4610180d8837f06fc8224b4f8a363b124c3c66529611a7e89881c0837f3d7c4c3869f04ae09941e68fee830f222c1454127837e061c0934b4b92521a525a3c6c30d96546c6d18cbe968b00bc9c28dda96872ffc520872b18092d0628f937b04512cc655b86db29f249da567cacf09c92a8e4b18ab717b62f3c5de91f3147528ae12c8fd8917308e4631485b9d620a2a357c1c3266e4b9a2d7c5af2a4506067e58aa308ee06045a74697907e212a0c0cfcb1546017451582050d2e) (ReplayFast.packedGroup 6 0x146c3dd87b30e82204c3e390c0909b0acc1ff47c78aee4e823dfd08d07a642a23dec5170bae43f43dd87b30e82204c82087f08e9f01745c142cb8d260b2a39ac02522610d7628d835c8a331464b7a43858a2655e200fc01f070909de35882768d93017c6f140e78b92039a35bc5c90d6d0e7e8c39242829700f41cf411f8296047a35fc35f170d07d60fd81f4849716cc125404f8512013a325c03f014a17be0d885c90f7917a623e89c88b7707a44c14559887e36d2250c35f174112562878494893b08844264455935e0cea186c33d06190e16008838484ef1af413b440f956632f21d5c5231c450e1e00c95f4868b1bec5e741ef8db21b4c6814165a8325a02027c283009d027eaff95a2809f0d1497c809f00ba157c9b2825122a25a8c011807b00be0e1c9398483009e53c4196910b09822b6c3fa8455136d013e02e805f070e059493984830abe09440f7915100f6008cb51936525f2027c10f90f5009e1304adb8adb038626da027d51b00ba017c93984832b6e0a7c285805d00be120c31b804f0fe905962c6852509e60e1c02e805f0abe0944b5181ef22a21994011950325f2027c1d590f50d321ba4241840f052e34844e98af502c9103e15580ed13c90eae292855f04a201ec8a8802326ca017419684c100be01743fa9273261e120a1c3c05d0abe094403d81ef00464d9437287972c2654ec3fa415593762df4754819b1e09031e82888a50905027e1058387013e4be48a8832f2319027e0aa80c700ba0e1c9b28c930416157c04f868b139a07c40ad805f090609ec4c74155870e031c02e93650416157c04f89cd065e07c46c28c6308b609ec4ab409f818e01741c38c93041607bc2af821f261a57fc039809f0cca1afc0aa8dd10713017c241438785060d1697c8595184a5a8c29283f085eb157c9b2900283df506c291855f043e375c8db9365184a1a1c34682cb12ce1dc46d5828304a24acc21f81ee85974d9448e85e704f643d214ec23725f908e62ac85ba845f28ac7a841ed807a0e8c03141a58412235a0c7c52510b905ee5ca8ece824742f48594119879a0a1a087c6dd0dc633ea06ec20524d6037205ec5b5081e44dc05e8da3021e04642da8749019a09cc27c84ef024605ea010c2dd004105ee977864a824704642da8749019a09cc09192ef07e1048e0f6810f0b6a02f420784ff09de13e42e689dd1e36165a08cc5b5081e0e2489b8273021e02f408c8122825704ac7be85131ec104ae28a852120d5048e2da840f071244dc1398749019a07640f0853703da13fc27c84ef0e6a255c4478596821f02f42da840f071209cc89b810f023311f4537410f817a11f489b85b504e6103c1c48749019a048c05e83870a6e07b49728b7708ea5aac277937309f213fc0ec81e109f61db40878929086a12741658d04821f07844ce84a10862193c22340bda19217bc36485b50e9203340f381e10162103c1c3838906ee09cc89b852b09fe13e427783fb1d4602f40878123010629bc977803902be00ac09583ef125a10fc219831511b20a3414581a52b862d5436781192bd24934abf83450efe1efc530925514ad04660c780ef0332020c08c924d068a05ec3bf87bf14d905ee85f91330ef61dac0bd8a73094e29da0bdd12f148e08e417a8a988233020c08c817b045e29d454b8a5523fe2a72117d4af18a233745a88711059905ee4738c371c962fe208cc0830232239ca59903e823304647ff8f8f0a3e3c5208cc17b0c8a3b8c08c935d1e5a096c77d41199e663e347c181191ee505ee79390fb022e3e447c58f771f0a1c5437a83aa824713bc50383f2821f16d48648273051613bc27c84ff0b6a432420781ed226e09cc1c48537070e1d2406686c90bde078405e85cd0282162c0bd803d1c5217a4635802b00c63894091843f0866043c14e82ff176a244c72f417b89de13e427d84ff0b6a432420781ed226e09cc1c483870e92076406686c90bde079c75180b1017a162c2e683cb0e9e020c53792ef0072057c095802b01de05ec71288d50c42101c4b18b530f8e3ba47a5822f1ea91f1e9ae81e51e011d3e27784f90b6a432489b82730e92033436485ef07e202f239ac94d25ca06e205ed373223a1cd42c980bd0b2d1cd68a4958914861c8e5e084a318211bee52d808716c1106620c8f4c8d970b0c090c12125c91b262da874903b24a542da82730f8d188e23b8a6e8bdf16d427c96a3236117a671484ff007a22bc90b839e8b03148c2c844bf807210be074962a878b165416993c31ae602aa1d3c08f15710d761eb8069045621d42a983d704ce2d14257921a854f00e4b14427584ea12dc2588b8884eb2e3c67e416f8b1605bc2c39373017908e6539823914a505760448319147d02f60b785810b0e17a41d385cb050a057413a82a7239e02f4364835d0d1617ba1aec58b0b961b240a087351c162e444e98177242e24ac6fd86930666357439140bd82de1b9c2c085870bd2172c14480170d761b1c82880bd081e240486540bd8512005c2c0858720a21b1c35d816f0dce34cc14480170b02161c82886c70d76162c2e5816f017a53b420a848303c207640f3807901a2016442b802b11ba043421742a782de16042c585870bd20a9c1d3828502ba09d41448017097e1b1c828835d1a420f148768c7e86bb274c23b817713b623a4903861d06b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183e4bd860e905b14cc33183c08f7315cc19195328e8f15cc41647158a3648648604187887e061a300ca470d3917b64ca8870830f11dc0c34371957207b679f8a14830f061c0f68371233617b21b8c1ed030e49cc00b823381f617b20f6c6e909be076443589cb030e0dc49398017192619cc529858507ce0fb41458939065a295451f850b0ba20a2c13781ed029610cc220804314ae08cc38a8737102618047938a61287e1d1c3dc8a6d1db63b2c7278ee094db00b43ea8f8094c3427c77290bb0aae42da300c6010a22147c7c38e7f1de220f47c14233a1ba1bd4a1f82332546139c84290791d86386c8414a5794ae2ae450a8aa7010e3a2252bcfa71d0a3bd47d185571f5129562c2927304a60e8ca3e4a538dd2137c0ec886b030e0dc493980170d3a1a5447b832d0cc22944129827100fe0fd23e0c7c11b55294651f828a93971ba426f81d7139521aeaa2886a9397272c8cd82da93974a1493981d706e2005c2c28ea28df71bec4e54a479e1e1a524e5ca5b18ee492c6384187948e294437484df03ae49cc00b858b0b0a0dc46498a530d32265419989cb0546061a529c68b1271294637486950cca1a746498332948f324c37489390666199434a914d07ce10cc23a844115b626da51fc5b7050124e61b89273002e1ba4a8d814b127128ae6c3828a940b07e40c049e5a46a018a4f0c0bd26fe5af24eec3a31675240674483dd1f89047608e89008c07047430147eb823a1faa268c11d09a126e608e89b893b7047463449c9823a3692071c11d01c526fe08e8c7e8f5b04743d6413f823a04fa3fac11d0fe9250e08e89428273047409c49bb823a430a42bc11d10ad26d608e90ca92df04744b74671823a19c2333c11d0ccd26be08e8bb284ef047413b49ad823a39b24d3c11d1cdd267608e8d08932704744da4561823a15820d7c11d035d0f0608e83c0931304746fe4957823a255a4c1c11d1b41219608e88648c670474319495b823a256a4aac11d12a9248608e892092ff047464b497d823a25fa4b2c11d12c917a608e85e892f304744d346c5823a1b1248ac11d122925de08e89768c1f04743074931823a24c2075c11d01d5051e08e81468ee304743b8476d823a1db20a0c11d0281135608e84d48ecb04743b24761823a1d823acc11d0eb11d0e08e87428e5b0474396471f823a1c7a380c11d0e011be608e86f8929b0474a1d4831823a438a0b9c11d02e517ae08e85ea820f047408346a7823a1a9a32ec11d0cb9196e08e865a81fb047407e4533823a14ca0f8c11d03e105260bf8830804305246718cab00422c1a48ecac90a862b1a486c963179e2f6c5e9880917a92426528808716ad218e4f08862920b07fcb4e486397f606023bcc6bb13111dd67b1854322e11dce08e89430bb9186e17195728c17182c30d850a8d8f0474104890485b3005415082d889c7384c89a422583320382111c7730eee439439e82250446138c00182448d8300cc3ba46b9809e02aa334c669066d1a0e8e191c1211e0f34855427fa6065a8c13f458187d258a2284c25b2771124ea5c8384875705bc2cb433f8756160219ec61715590bd65e7832116c1069e0d382f51eba099c83042f584c609a47c841a79d023b9c1328eb8818b12bc32a817f03f21e0c3be87290ef2205c0d381a92442124c34180f70ae603120b4c1fd23d205a210ec05300b221620f1c2f90e7a200c322867509c9076e3228f26823b087408e833d03b6078c17a805d087e110428482c3067e218c71491788a13047421f86c7067a0cfc19a83171c0a37949d88e00867f0bd402e93cb023a10fc36086b902de1a5217ac33f043a047471482f4867f04742198441087e1b1c0ed81e3067e06ec4848aa7129a359448e8509005e3944729890d1c9125366a18d5f1a8235646b182f9126b175c9a78e26923b35940ce8509005e362c7938d83121b08a4322887a9213364c6a48d6f1be637c42848f688d8f4d6408e457f95d650e2284c515271d0d062848af3164d0bd60749178844f05bc0c7421d874604720f4c05300b200aa08ece371bd636c42978e0b0a2608740f481db068215fc0af805d12121b1c17a93cb0b7a36746e382270e7220ac2a3864502ee390c6be811d086a38aa363c57f00ba45e22bfc21d1c1607a40ed83410afe242448682f51b3a00c46d8852f0a260cf419f86c70faa1ce44158dc700ce096455c863f0bda151c19b85bd033242649e5490d9b3a382c4848e4d03c919462898c9e8aff0cfc56d8651043a0cf43088334843b37ac10e856d123a24242bf81771219247610e856d123a24242bf8935121b076c0f180830372243249ac4430ca1247610e856d067e24242bf8ab8921b37ec86a8180900307fc8b745c995b60174abf457f810624346ce421d8afe087404185c9121a369a2e4c26904ce365210ecd9d043a17246a582651ac115fe4848dfb1c7a0cf41a0857f0aa215541278dc68aff382c0188e370afe20043a08dd51b3915fe7058e370a260f7419e857f0afa19cc2de947f2796035c041833d068236741f9842b2732371a484c9091aa5244e07a8112921b098c6078e029213172410e49018a46221426a48eb85023a547f048e9a8da045246ccebb0336411a45bc1f91cad223e0cf819b1dc121d68c596a32c9625e21b1c35106c521765028f7e8f8f3c948148eec8f77) (ReplayFast.packedGroup 6 0x179c15980d528320ab206ac5e70332324c308835b06620cbc0c29413055a0aa40778023003a054c0d2918b04fa4f0c0d783e90796035425c863b0c722b6414595f922b60f242a8856b0906057c9d986030e6203844fe8bce8ad70664339839508f615ac34f80350e631f1c86f469fa7660d9434f87931efe1e54792469fa1fe046c3e3456ba03e27f4679427d86b60cbc0d2918b0bce0cc415680232826061434f81d904fa0a045aa828a84fb179c11091cd2896149c44c40d584fa035479441a58bce0d6c198832f05520ab40a982db06b60cbc2f38331055a008c1548153034a06bc12682210c3215aa126c279049906961ad85e706620cbc1568015003a504c11081a50e6248dc5bb473186b60cbca0985e706620ab400a801d04420694308843f22925a2c8198ea51e9a40dc1ae902a86b718641ad40d58b5a03521adc35b0dce261c39895c126c51cc61ad86e7130e504c7fe92bf05b5180ea72935b1e2d0d6e1ad843f0c060fbc14580a3013a32fc3088c930bce08843d092c504f2465c3ab87312606591c1c184828f43504c8c5892d05011cc621a89248c074afc2f38603258a520400a803f1ffa570416d82aa8c074afc2f394131ffa180ca40801505b60aba301ccbf257e180a06ec0b501b9180e2f38a2b1c3d10f6349835b0d0e1a3413985330282148ca8c80a10d26003c44a828a84e709cc349835b88860702139c4430c0610f4361852302de0d6c6eb92c50c22324c14193dd04e601742b6861d2322319461e915f04aa3c32301c16f06b6148c349892d1d2e0a2a29bcaa3187231d452d92af18ed0d6e349892d087a05bc2f086c3001e148c2c289a90142028c828850b0a6e1cc41ad8603285e23ec14547318d26003c2f089a90d0e10ec1f683cb0412184430e8adb0e5f53f45784537a2ba47f4a178a50887b17843618693001e56e4869963b0aba14dc21e81c107d6211a37bc289002e221235cd63d148d1ab6442828a8d4b09bc11e888a8c0b09eca9f45ef9ffa24b44e5406d80da1fb2264c06d2cb1131e03692c6898b01b487444c380da1cba25ec06d0e6112ee03687e889731a3c344853289270cc444e4421841206eca2681e113950ea6332941686fb1b945a5436380924b9213ac9291ba1089eade890e8053530c19d40078aba0e840c7802905120a9c003893b1d823b4473c93a91d7500a62919652800f001c7be85bd02563daca728f61070a00c46c440079b820a2415382270b7a0e940178029175209647f58ff3128a09d47cc87ef0926011400395bb06f900a614482a71b8204ac0178217044e005c6ed87370e7e1ce486e8791105609d47f9907d20d617342e5806706a23f0c81a804529e61bcc16282c701de402c2f582ab055e4b5c1ca89bf1b9a5a1489280290cde00ec02c94432bd23f242508089030109d6095855d0b7a516c2a494fd147e537429183aa844f16f4ac48227215e3dfc75f907f20da37549548384844f562409582271efa520ca728f6128b62522113cddb0e7220ac1138f991fe62514b3642279bb61ce4415873b0ffe1cdc86e90e5005e085c03385551ad64ee417395af0cb20f74480945b0a92418c02294f306c60d4437982c5058e174407782af1c750476098828904ea0ea408e8cfd14f62e246018ce1010e1b5c92680b1016e471c674411d8262481a05dc289002e089c05d86050d0e047205dc2270a461bac32687590b2e10841448017044e193408e813307d602ec61f80bd27de012c2388a6e8843089c32683d58bc60502113c92905120504315862d0266447423c807080db38e40368d9f044e35fc17c87370f6610841ea40a9815201c60378071137110ee291868d0b0a1dc4285441f80964b921eac4351c590f460458180844f110c03641d18092011c2f7406d9c8a01b471f8e3303a238341ec96230fa21e3c35241d19c6601b471f8e45044e35fc2628d9f07a21ef40e843d1a0920742113c2271aaa0104719806d1c7e391433a84c5098610ec7169049083e0f2c1e987b51c421f3c03a87e10979089e722806d1c7e38cc1138d9e875b06744698e18844f089c3e9874104550d1e3228b40844f0f7cb1141d1886638b2036c347044e01b47228d551c42383428e81d0868f089c0368e451aaa388471984c509860f541a383ac844f01b47228d5507a238341138fca87a338e471980312c7e1e4c3a087d51b3d0d1e3d087b70fa2107c25d8e2d033a10ec6bf41d187a250241d641cb8a3a0d1c37b914080db03a426384c9010615b426284c3097e07443568673039602ac1e58dc91c66388403687cd09711ab62ca83cb1b92388403686f50f121a964288d9e83a3020c2b681d1039616541f68e0c83a3587c70641cb8d5a13140e581d10d4a130c64995b91a5e459c54944c78512172c35c8e29123611ccb108465098d1ae66cf8e0d0b7a37b401b8e451c72144451f852f1b65132697c82850ada020c02786b9099201cc2af91b7097e140a264c6ad0992072c0e886a509862a3c8b38d2a8d734be402780830ada1ab426484c5039607443528a610d720fac8648a57151a459c6944a61850a4be235cc6b91926165252bc7252bfd26fe03c89be920324047da4a558b2a26246f446ff9dde1bfa529ca0b1b0a0972523d303051528fe3228bd69397017400b8059137b014c3634939937a21ba435c5a124e9)) (q (ReplayFast.packedGroup 6 0x5862380c2bf12c519c627590cc881306b40d981f0820b2f6c57495b7192204149f68962820b04145b5828314ca021c574836908ea32721b4c6e324d904161418ae92b6e32445ed8105028a56f43b78c9d0646324c652410597b62994adb8c9115d205140ff913d0102258c65286312dfa106c36b8d3106d204143c18c770fbe4cac2048c9d19121bb42dc8e950d9a19c4337870086d30da457491e508e632722e0c6e50b8122a647e81c091331b7436b8d3e912b3aa47538eaf0c7239c2445c3a30711213e1d18070908f14cc17f87008f7703a40554449890e3c62211c16f0b2502e64ee80b8875b10cc7bc40b981723dfc42380b988820e7444a803d00964dcc27b843f1116118c23380e904160eb4234844908460d2c12680b888473d9444c8f7b215a175c3dd8422875b10cc220843f109e3b3445490a11e3e3de41d690a6915342841ef8ecc91330f7c7328ed50c7239e2211c42301ee3c8244ac39d029611a4445420b8416235a445d373110b13bc9bf485184b63dd2427c39d21ee13bc9bf846901d2052a1d6c2670759211e21f90b3215610cc22090a50c723c9241bc5610d1a1be421d44058fa62ae45538893118a2bda110c405044117fe2ca95d319aa36b22c0c4b11521010602085808a2f145c27285ff0cea175c850478d8e0e1c640ce83df11d11ade05a80df23c24ad231dc84f1021134628d826716890e2607480a886b715842c882eb8d1a14ca169d38d25d909d612e804f141509ce0998d79000d08860aa834a82b730741718ac081430a2400b860d0c3e2212040c0a10c2202041448017027f31341be4081814211e4040813782b604dc05086110dca1e5cb09892911862ccc198820b0dca039402b805101d2277409f92d31bba13420adc15301410206050808102a7184413a408186620c5464981370142054c7e88331065e0a2c00b86e50c620b6c16989812dfa075c1e0815b0101054e1648a6e826f04dc2c685850142184449f81370b1615b40508c93044208f400788a92dfa0cc4688822d18b904de05081278c220df2050c837024e04dc051809d0142005c440815304e64afc8cd80e105a909ce051809d1141054e00b89a9114104de41b8127026e324c139831502a509ce13990c705b504de198813704e65184448809d262d0b4e86995b9221e462c16b82d50d861e32093c127062a324c1988153a40e3c32093c127106e0b4c1458b4702a609ce95f82730699054ea30815285a705bc34e92bf06b60b5a0a9c2db1b0e075c0f390c70d6e3ff2093c2d305d6015c16988372d16049c0a9883702ae0a0c5668cf319263c3410582d705aa4b8c8cd81df0712110c0dd438999260264454918312bd049e09392bf28c1054e11080e1233651840da838912fe054c04c4389841606ec220883285a720dc14493bb05a6211c31d8c930711211e141843d108e0cc402792c504160a244ab82390192269c16b4847869a5184093c20b2586003c04c8127038120de56d87ed8c3a2b523f4c33102de57023e9c83712951f360a281fd08111a860b7889f08df05bc5aa434b88de0d2cade8b9686970d2c23b8aaa86971a841a593ed172511be35082df05c62dcc5558b6308de11dc5cb446fa40e0c54b4a892a86971a841a582e30f9a2aaa1a5c6a1069656fc5cb434b86960a2451886a108da47c4555434b8d4211b455582e30dba07fc1a5846f170a20fc5cc446f8d4211cc5cb846f099a2aaa350c6a115561f4c3f48b7305ba56f23f4c7d3240e0c54495969516c51f862978a3e8fa72e5c23a8b9a8fa31aa4a9947cf8ae62eba3e6c471173611b416f8b9716e62d8c31d8ba31256481a071c03b01c603a49ce948900de05ca307c58d0b0a183a2d7c5b30b6e09bc11e88c312f6148c2d747bda40e30b216cc0a3013a0b622ccc59929dd15ae9c480490ad51e768ab879c8f6f009c22342d985b200aa3dac32b262d192ea3e836325ca011c32547a18a36220c33a90148ec30f647bd4735a0aa416c82986391ead1cc6ac488e514151ab61448017066a1de4a2c4639806618e234fd6371c9d1a3e47392351e5d18e6441873f0e321cdc3d9966521fa12bc88044ad895a28dcac28a9e8bd32ed498283168b5751f401c8a6f291203fc32e456b808e06ba25cc8af0ec102a601c80a8849b472c24141a594762f648ba8bbc82b718143808023049a2672075c07325dd03862f382b3293a1a3c3498689062a08840d280e100ba47bc2b586190b5618ec0ad84b901d610fc1fc931d106656c42b1901c8b572ccc241456b80be03821e4c28b00b22122070c69301aa0acc0708332878f02e40c040e18d2610fc07082b307f220cc17d958917a1069634983c9034a0f1a1e4c3c905664d8c17d86930ad6278c21f83f9207515ae159805d0d261a245998ada8793179c159947b293a1a4c07580e0878f179c1108619078e225435643c7878e0f24159936305f612e41408ad905150f262f382b3293a03841558023038610fc4cc936305f61a3c18a81d909be40721e3c5e705660aac011936305f61abc3fd843f293a1a3c34482210c32184444c84b904fa39841e384f912c217a42328b7684fb115c4d641a5887e03841fc40b9817240ca0c2ca8b0e6903862f382b301aa5064155868f0d1203841458a8b25de186439a40e181c21a3c1108ad9097217942d58efc81c3) (q (ReplayFast.packedGroup 6 0x13c14480d70ada00acaf39575134a43c44ab81df05aa1cbc07c845511fa5394215894488ab08f44b88897294d108e03c80c30aba05dc972947d086e05b402389c90846273413f8f1d0ec5108e211828b0b9605bc20a84552bcd108e15b828126061b0c35e88c32896118424f84552352120a0e8c07907963484061cdc102ee074492480c302ce1a4434592730d9a31520e8c17725ca51f421b89c92d0a373499b845503a257e2061c42309ee157401d817700a2030c076924917ba1d0c0f8845b130513460bb82d718aa0b5435991ef02d901e60bb82b1062a0e5402a805f002e04ec23c84650b8a11cc01380791492263203cc05f072a134403c807f0ef219f421184ef09e6274c13982d7253a0a2a3f4c6451f011de61ca8af08cfb01f403f801704261fa416b89a90d762ac2268c31507e219f457843d787ae1342284c51b0a111afe3588778805b1afc01648ad89fe27f22e0c6110b8115ae074856a913f038453340d5887a035230dc1ff0c351cc60f08730803f007400f45bb83ae16ea254c63f0951226e4798efe8a27144c9eb4825852e0b5a090c01702411fa603c89da8f8716344dd4799801e2fba3a3c00f10491cc60ea896e8c8f0a5c16a462986760cdc17f82be8bc3249453f43d58bc20f52117d39705f1046e08d822e89771be4b1d4451a2da29721fdc29d11d10de61e88a4d011e28d214ec3d1011e28ea0fdcc3b11722f420e9ccad1829071e6ec9532831712c4ab541698daa551a0a3d71b039e05a204cc09916360a7459092ad157d032619381fb096a15cc3a386a923b102661fd806d853a2c840e98b1d00da286c55f89390a8611d458f406d853a2c840e98b1d08ea2c7c2a1806d069620743c0880b1ce62afa036c1d3163a11d458f81470422226c23191ef162e1ac435a8809162a032420a8377013201b20a3c29d0e622c8204cc18b28a23c244a68147086e0264a26406d963e18940e98b1d053a2c843698b1913021954569806d0b461f0c25d84510ef6071c44c429d957e074c58e837919260d2c914878110161dfc40f832103f218a4583847508c62c7c58b85430bb6202466085c30c4e5a2c58a86a90b3615b456995c1065a034c140829d15fd18a6239837986f20d2c58d8abf0b1f0c8490343799926020431441d38c8e074c23c968b0512286c1bc87e9050a3f721bccabf16420de458d82890b1e286a323c3790c5356f458d41d386f22c6cade86470512286c1bc8b1b2662481c3f183150f0a18a43988b2103a622b43188a308e630c8c55f46478512286c1bc8b1b163e56fca7792072d16274c3f187850c5253ac241462995fe24ac314808116410de61448a1b06f22c541428ad3016a587455f91cf08ea2c7c36e86471fa60974391c3152499191e55f82891436021c949834a86f30de41fdc473160d0de61fd837908c62c5a1fdcabf0512286c05b83fb08ea2c7c36e88df0696324c590886f0f061ebc1428f068143222c32380a1053227746de8723062a17f4b458441087e0b0a391c64701420a64445828513ba11042198dbd2b125a8c4db867da40e2322323c88b01422774220843f0842191c0e887308c8f32ec18a948717a10e1e39186468143222c23b89dd050a16f433e8799070e562437785cf252616a444f833b29e2028422082be8f3316f414c8abf182a191c10182e31cae1dfc390922b08c630321c3c6ef053227742fe8bf32d16274c1c386050b9d0e1eb648297088a0ae214cc4790532110421f838705a20b0a1c3c29908fa119c9b984f7007a10fc46180b913ba0d7cb198c7d15be31bc6418201299e1f6c3cc839906f231ecb1e8ec4853311d4640846708ea342c23e8b1b13ba4dcc27784f7087e24a401e83871a3a3384461844101720d7c15f82c3062a58cc68c86d3220e0d245dc877f19721e6414c8399224a0de468340ad815a070412e818092ff07044bf4a0380be2cea42eca0310b91a8628f851b2165074614480170d4106ae01c80eb283a07440d54a6d8abe51ac1274a6baba6218ca3a894694c33ed452bd4f320c529468338bb71ef1293e6f08ae891330d249068898946f20cc9ba8d209463316456f49338dda24ca4fec4ef09f227fa15eca4f1596302461a82bd186d269e4d38037005e3aea316c62d1be9269e82f8f6086c71b9407d853282db05b41b1495581a2103405e8390853f269c4e082bf0586255414f8336934f2ed419d8734805b36fc73a802d1dd526662968650884715742118596930f1934327899292ff02b41a544cf8c62228207fc01b002203fc07494890cb9046e2678f030a260a1c3c987410faa3d1443380f50235191e3238c1292f71b5cb2497088e6b11047858433087e1cd24b0cc231592293460387cd1839135e4f58962836333440a541ab801e464c03981ab0362240c01584d704f203f24afc96315d2365c648487b90f6220a005c75b21ba0b1ca12800b2221252e6db894b1c823e324a5c26514d506960d28962924b340c67d8b8d24b633fa48dced9206d243e32294c68eb319140e545058a0a13dc2c942eb8d0e0baa184c759236e1eb46c2827b061207c247ecebb1da20e5cb548ec087a302241e848e9869645ac0c048d7872a51d4a7e438789e20e1a469c5950c6226243cb48c595da23141918ab6918b26143718aed1ad2122c8d28ae115be1f2c572476fac02) (ReplayFast.packedGroup 6 0x212422188c28473539431f839500322ddc137803304721bb4a72863f04de064c4a2812b045a08a439b90e521ba4a8c83e8ec128b60964414823f0462282417382c70b5e1c7c71d4239a9ca064c00c82f1128a04ac11682290e6e1ce487290dd10564a8c83e8ec128b6096441480670a8e3e54121859d169908b67e18fb527523ee20c9c019072a0dcc78b8395003201c401c80a50152064c21c823906e60f2c0cc808329fa08b4a72812b099e2ddc2d5808100664e544a3873f0e321e441df818906d2537416189290942440418781c320cd0da614584cf0c9a193c24789851a220da4462448f899e0ae430a89af09390efe18b82c30572181c1574193832608b60af839500320dcc0388039014a066400b80530459064ea7e8239072a00641b98071007202940418b770b560204a728947077e4c0c0c981892cb6120cadb8ab9142a2bdc449834104ca4b520c9c31705860ae42f382af032656dc35991eb09050efe00c828b04730e5400c837304723c5a116c02b01de08b21b9c1770c9508e61ca801901520f2c11c812b29ca00cc1ca82290e7e1c6400c8071007202942de819920d6418ca7e8fb5091e045a11cc1e529c907aeb16817703d508b60958602827324545bb401981d208e41fc8018804b23941614019847203a4419801901d2035c01290eb080d00960748025134e08e49d994e5141208b431f80d7045221dc39d87ff027253741b983151976099c1df4373934e53945048947141645a433b86708273035c0748025080e0dcc116864d0c9e04e410f80ed01ca017402b80510506219470887ea86e708e40128a0901d208b431f80d700ca5394282914906e621dc1dfc3bf1d75141607480190472035c8758833080d009600c8475004908e607480d7009e08e41e58407a9ca04ac4a2842b12d108e600c80250c7e03a414194e5009e0a2406b93bb2a5214144a18239080e157469085b084730064012863f29ca03a414482392492164c339850d0a4653744d38ace84730064012863f29ca013c074828901ae0f2c11c800f27aa101c2d84239879603a41418289003208e4012863f29ca013c06b89310a1a16c64a2842b1d763b441dfd3a91d81006607482892c7a1b0c35a85b50b6200648f7822d1186148c4c493d50b22003c307401981d20fe400c429b97960b7455b409b91ea0b744434019851203a413f9589032a014402b963d0b6216d4361956901da0394a7e805d0136230c41988ff1412313c00c8d8c8137245c55c8cf318860b5c1df829b297e22d2012c0e929ca08b4a7e82890136013c4649273249226941e580250bfe258c0f291449193539402e874f9572074e4a28ba904b2396a04dc0e9045a49cc1fc809b0512074c504409b87f20174419809905c653f2012c22d072a56dc939821101ca383c02880570512013cae98cd524921d3c2ac809b0d660fc422382d7004a04ec14b8a6a845b017414494fd119223842b6828315ee224c3e9820704592386464805d29fa0e541418ab92b1209fc49b96a307e60932464c05d072a253a434d00706f63d1a2b3c56710d1218e5bb92e513921302154ceef05510c2e431830b176908860e082208f7b0c446d48bac8f6f1b9434587712b4119be3db83f08b7f0b8c67f45a580ba2b6a202c05d051210144e9448f8a5a1cdc39c90dd105653cc170854684030cacb4a4195918230b40ca821d158e08042d28c2105c6123c0fbc1f70efd06566198195118230b410e8ac70b7e0c543378d7101020b7461a8bdb17d60c6cb4a8bf68cdf16fc18a81950f7a309c4648c3506362fdc5ed866f266e592ca90891891931b9430891aa8f7b06544608c2d043a129c61a80812b7916fe46087bc832b2304616818117b6065425a8c35091216fc3de41958b4a30848d281951ae1230610e8ac70b4a30849f68475186522e625b88e0843b11dc10e44e389c636aa10ecc2d117248cc3c187df00ba292ca77821c91730c5445c8c2d0b4a3084ade85ef032922e609a8bda8b4b16942348ac68b4b118c6168467099a30ca228c61d12b106565ed85bf2a2e060422881d503be065456393ed05ba30ccb3b8bea88a353645f582dd05be2b1c10ec47d18650656371805d149608142d281df032a309c45187dd02b2087406f80b103e10fee47483fb08a11d2e7bf8e791e7a3dec7c094570e9620d244bd5a7169122461e5859510651d8e1e580ab1a41074eb3e81d2827f184409f42d38b2a02ec169474382220c54b2e472f856626c225cc01709711c1609784208cfb0a24550808b05122a84102828518a64b8426c44d18a5e000432844a985ae0a6c6fc449f8386523422341cd81620734889828088c34b6c91a445b9cfa3b84734887b1dad11560778b7702be4d72211c2db1571074614480170dd602ec7e74193a8c22242061c7d315ee285437180dc811b2804275808c80f33cc47be8f470e0a3e02012c079018600ec211805101da039407e802528aa58f401584f710c1009621180e501da014403c82b1056e074403e81930049074621180e501da03f4028828303a201e415b8177080e0ac401d843708a9009603c8423009e035c141845b01ca03b4061807d03e204ec012445b8512555c430419382ee11d423184d112c900960bb84370326074403c82b122421cbc01296fd18a9009601288c10952119c3e18b8088ab)))) (q (q (ReplayFast.packedGroup 6 0x175c78f4069870e116c28f89dd08820e8c219850d07ce10940348353007a0fb41e588830e6e1cfc39e87390dea1c643838803105614c4850819d01262d14a20811701ae098c0af947d0e6a14f41d789b68a7b27a438b900e875f147c2b68e270c8a13ac27485d30baa151c27283af0da61684263453191061cf440187370a3e00bc10b85d70c7203dc9ae86f302be010c03180d7009e4dbc7eb8e271ff5116e4ee8441074610cc28684251e4e42b42ab90a6870f14344ee8441074610cc2128441070e3bb2212c3ed084a39fc7388e5d120e39f47408e7b0a2211342eb869e884b0fb41e584251dc23c9c76d8ee5090e03dc28a82f921f64d7439b888f02be1bd43d9873526fa4f7c74c900d009e157c17d947d04a510961f6851f08b639ac7818e691cce19142eb8487089a204c40d87b30e82109400287d488b7147c1f688950a623b74322845a8a630fb413b450d886611044ee83e707da14347658ec91cee3b1c31c8e628a1b10cc22089dd07ce3dbc2868f190a3e220c39e88030a62424c8168d75212d14c631c90888a1b3c9c84d909f20ea4252282c3a91e4504f630e813d0d390f5697683d51355130e42e917b141512f633192b2844f40dc7a68e8304ce01cc752409b8136089a256c807102e1cca254d0c522a512865db8f4c893b3d240f29010891f3c0c433819d0dfa3a82237ca3712fd108e2218f10882306bc34e440f840a5264387896a880f1b5425892f487cb020c92843c9a92a1a921dfc6bd08161f244bb43ad87d602aa1d4cf7d2162428c31c90a8872f165421e80aa870f3dec2ab83ac8623216418843698a5e1942187d2730b290a761f290c884ef18e47664259809626d209fc13f0c2224a46e8828b04de049c19887b70dca0ea431f88c3131e1d9423e8673010240d481c9005204e14442ec85f9102643749518fa4827f005c09f423f8222020c0e0423998e627ba10dc1bb244607020f5c1790f5a07a20e9c0e901d506a6164862282bb03bc9ad40f38c5617ca078c4f10a02157473040d981224c0c10d94ed00320e540489303043616b420a80472c5a3c5c06c94fd02ba53940e996bd01e203cc2ae8f3903ce02c423785970a1a148c9ca94dd09321cf440181a90c7e106c2728fc91f2a1b5497941d3812209fc0e941a9872a120c12694f515ee514c9b38a150fa62a9c8ba85a70cf903ce00c801702ba0e54048930304365af41db94ed0b12031c2d68415008e58b46fc85cd12f903660ae8019072a0244981821b0b5a1054023962d03b25af400b80f10b9a157406c84df0b12031c4be8df881e353f40489303043616b420a815d03ce09fc0c9958915b258cc21140d982ba00640489303043653b417880990b5a11bc1ca8415008e5394a7e962d1e2e07640f080b12d7a09fc00b8857271a4efc9d2963b0a1a12649ca935d0e7e03c40798719022e066425e84c3081e05643938947156206a40ce80d9095906a60d49341011e3f220cdd3eb06161bfa0aed4e501224c0c10d85ad0032005c02c9125072a1054023962d1e2e04ac22a409183d60a140f5819300320e54a7e80912d460304a3e92f71d0e24dc1f996330b9e472c44440c1802e05c40bc805900a61cb442c895112290246048801929fa074c10e8181018208e41e88a49053a0c540cd815d1e2e5a540bb8fc8847303040f5809103a628140c08193134e2514a7285bd070e101c7ba8f97141205642c587dd0f024cc440e8c30818307ac048801903a628140c08193134e251410e94fd29ca16f400b80c1080e3dd47cb8a090e1605643d48781047211d423b85890b06005c67983710c6a12a211ccc0b17822074b8c8c17181a313423691ca81830064a7e8181043a005c1e583d1053a08e41bc848101823e2431687730c623f2211cc3d10c7e11dc797409183d64a4c0cc8395003253f4a72819303a608744a2812b00ce024445e823f04720964b16801b045a20ca12cd0f31b32272c1788f9702b21f748d68ce708363e5211fd1391bce26fc1164239862a14c45ec8c1b178a080c19583310d6e2fd4618913f0ecd07ae0f5821a845b0f2c826421b80320a2a0f5d4e5043609bc0c98019072a09e413d94fd03d604ac4d3821d04521cdc39f90dd0f2208e483e90631f72516ca1f823100860b14163962d1c7609dc39889b9122a08b46e58a090942099ca6e84d5157108b613b8d852d6a0bec26a81c106e107aea7e821b04f65394137812b043a07ac11f863f04b23c5c9ca8737045a4374951907d28b608c416282c71c7609dc0e184d520f621eca6e42598032005c1ca962d02ee00ec43184370036133c4a3862f04c6104211fc395047e3c5c0bb8c5515b507ae0c9812b29ca00641ca8475047e3c5cb16817710c607ac00d8cf3041a4634529423fa72a1cdc4b190dd047241f47dc853d05be08c211cd2a31f860e5c7da421d832625a210dc1d3047205dca7e94e5032609bc00c8dc5128a1cdc872821b08fa08741ca823f11ce09648fd87a90fae57dc81f846d016e16841ca87ab0406153212ccbe505be307211fd2352b6e1b0c48682c1079108e600c839529fa08e411f95b703a625840ca8f2f0a8647c48ed8ac083a753940c981d2847f5394a7e81930e9d08e61ca801916ee064c11f8f17047218c46c08d872b6e1ad42d985af111a562455b8bd314761f345ea423f8076) (ReplayFast.packedGroup 6 0x51f41c78e9b02e613ec1c395d2812f00040018fe7033e45144b181d12bfe00048358f61203e067c8a280031fce41bc4b181d10256068427789a70faa1ce441580970386027c2ca41d1860e0c0c15d41c38abe16f48c2828509c2006c8e78395071e036204bcf6120d6407c0cf906f134e1f5439f87071d76000c7f3812b03421af435d89570b1a198c83490471b86098c04b9064834306844d381c31bae571c332809e8387087c2de8285147e454429586be8343159c2af80732bfe09c48c286652231067e35e86b10d7600040018fe7009e0bac37c92ed033e57fc138830703560ae20cfcf6102563aec21a844320ce3c447b49068800341ac7b080031fce04ac31f819f000224a42b085e30a4616f44b3852b0a8e1fe43a093950845067e3618e870b963a34461898900fe0fc2000d06b1ec2407c0018fe711de157c027821f00020d6497c92f72d4614cc4d3801b0e9222941c9852320c60364487906e8003000426a906e8003000c7f38fb50c7e23bc2af804f20d63d8400095ff1b0a19b44d3839b072a26e2000d01f1ec241ac7da852f0c7e04ac7f7819f0002269c3ea839b147e1cf406c85bd1006574c226938120cd00067b080031fce3ed431f906b11de02ecae9859507d6140c00081a1073500067da826f025641ac00081a1872a51d406c419fa03e17d47da863f20d6000c7f3812b0ce61b94298900705f61a62006d06f20da411c33b84e48007000c8368f6120d604ac0d0863f001a41bc0e88f1105f221ec39b906721ba067c16287970c621774ae9938114c1067e0cf906b1ec2074478882f90e7a200c0d0863f02560034837887b20ce070c9a69006833f41ac7b081d11e220be439c882b001a067a0e8c43720ce00340e8901f1ec241ac83789350fa907464d380f581d2009a006c443001a411c001906d01ea401c1598f611e221a4c095833b086a167a07ac003203e41ac7b08f1105f21ce4415873d0ed21cdc3ad90dd21ca068431f812b001a411c11b80f503a20a4c17284eb09d2169c0ff85471d762ea48b7963483a3407c1638fb48343000c836901f1ec2003482381a10a46227c803906b0256085c7da852f058e10d41a790670bbe586c3ae875f21c21cf4276823104765a220d0d01f1ec241ac095800d208e41bc8a289631f6a067c3f787f900161d0480393950a19067e837800320da45147da819f20ce41ac297901f02560034823854b0a8e0e5406c85bd00960684348868b065a25dc4da95f908ba260a0d0d06b1f6a41bc001906d203e152c06c804b228a04ac29785470b7a0e540cf9067001a411c11b8cd52ba64dfc1c7845f2b6e3a540d090070016204c9a641a185fa1fd4145419fa0d6407c7b0812b001a411c43d8f110562401c00588130899058602f8c8e801b3d8483582572d121cf4401800d228a41bc33c9068801b0c5411b800d014f110c056406b9ec241acb44873d0eee19cc19481a120d10036001906d1ec2407c83582572d121cdc37a90e5062a03a401c84bf20ca50548c0900705ce504c788800d20d224b47fe806b07964df424385b080d710f42918315001e16549df82d30592074494989750d8e51fc2c08ce6801b067c0c040039ec2096c2aa81fb001a411c03580e920d65a24111873721ca0914001806520d219ec38a832907960664053406b83f63d8412d851b00d500360fd8f6104b6146c006806b9d76269c70a400d801a3d8412d80e3203e0ac415b8557200d00367b08f11006607ec2aa825b0a36407c86087370e7e439486e87191ad609141208ebb00120034032806b01d2090c83582dd208e519414a819914764d6c0fe816109910b7678882dd033f067c83442dd9ec23c4401990c10e6e43749ad82dd22223ed214acf611e2200cc1599465200e06642d38912848703a400b80391ec23c4401990c10e6e1d6c86e906f04860a548339007021a00ac0258a61058a070c07f82c283f73d8412d851b05ce14f475d82e9067207ec1219067221e4ddc16282c31ec241bc78887f10e7a1da439b90dd203e4514172815f01d216ac1d08a6084873d848378f110fe21cf4401854c83f70ce48378f61203e0ba4173855504b6146c10b810103f64b449bb82af05620d3c2e8904705de19dc3c388e30e6e1cec3ff84c50af507ee17481010a7a3aec01f83391ec20b9c2aa825b0ada1e1c39b90e50b6a359c0968065048609bc0fd8d8f029e11820fdc075013a1a0c0fd45b59ec21e1c39e88030562411c8378f61086e41a4b20906686733d84174851b06720c6417482e728263c447b0851b29ee16c621a906686730b9ca098f111ec2411c42682b301c2043419c859fa0ce0664a7b42e98a7a3aec7b0825b0a36401c17490470b3e3c4401990c10e6e43748bf85a7a03e057c07485ab1f6a0e841638a568b3f14f475d82e9208e3d8412d80e3056e407c2abd06f0bb2155a262c59f0989164e07790fa8a7b14f42c98f1100ce3d8412d856d04561cfc3838f61005e020c83488332211164e221906e898b190432186450989155e463906a8a7b3d84017825b0a3614f4860454da28a113229ec73b0ffe20d483445318bb2002c2fd450d85623c4222dc84f25dd109633b9206875f336c654883f19850e1e15795b481274be47cd406993ba11041d184330a1a10941c3802f08b601a47818f230a3e08a439e88031c4e)) (q (ReplayFast.packedGroup 6 0xc0c6810b0512005c1e585890b16160c17383f1137e17342e591852d02199c31a88a50266095c0bd95a7023a11dc4ec418d82160a4c06c41438aba0eaa099c3cb0b7a1be409981e50a56144c7be411ba78a247c7b5410b874205bc0859475277e0f2c9f784f900960a2474d81b108d2118c233947d14de0a148c283f1074a0bbcad3841882170a24025962f074216b40b780170ada173414291cf04b21aec2ad8293044222141c889e112aa165c27d89bf097e0f2c8e389cf0216111c09c81e9023625e441287b505f2285455c87d3154e0dc405a8321105e000c38681e522c1046e35d828908ea185c0c6944d03825abc18a88471fa2050c5ac811b03ca39c20c6c61708ea23cc12e8e5e82732ddc0c68914821710c4085813884430ca46e795b70b5a173412c855b0d760a24025962f02de005c19c9643019a23340f480391a420fc40df85970ee6274c11085230c510ce62e68dcf08a616b4144804b2c5e005c25d844686530a241d0846916ed09661d0853308ae0962189c39506f6000a186d62128ed0c0e00181e51ef50bf628a8bd685f3569c0c0848f1e9d0ba62318cf085cf0e8417484fb00c20b9c1b58285072a160c2c483cb0512005c3168df90c6a0be4181929302760bf40e042f985f20c0e1b58289002e16242c182e909f637e431a862d00c20a14239830306e2030a181c3cb0ef10be62c485830512005c17484fb06d637e431a862d00b601841738285072a0f2c949832b22a204ec39782bf086a12a417c82fd8106030c57842f987960fc41d282ef112d046e08d8b5885df0bc417742e980c20b9c1b582850b9a172c2c1858b0b120a2400b850b0bd61be415f82bb00aa016c506813b05d10bbe3e983410d6e2852174c3371316024c18942e78b06162414480170b9a172c17385eb05d218d41d08df885d316242c5858306d6172c2e68289002e11e44bc82e705d2016c02a876510e22164011918507421ef2174c5eb0512005c19a82ff132a127a173c36b00b601542c185890512005c23c85cd0b96162c14283cb13fe2b6c174850b05ce024c35642e78d460b9a174c3a10b061624144801708f227fc56d85cd0b96162c1b58285079614e435d82e914da0c3417342e98b960e8429c86bb06d60a142c5809328b10b9e19a831709390b960c389dc81e703cc210808085bb3c848568f7b21420b4e28f887a852b58f42b280d8852710fc034427dad463fca138c35f0011098e8ca90de84af0d7c06c8d91176e3df47a68f6b0c8a2662122c0032b5e1282121c05d2292026404b81ff0512338c001824319be4324622916f0c4e143c122841308d652ac05f4245a40e3382121c05d013207fc1448ce3241a1e04405877b22aa1e0c3d786e10b42171c1418c4524be4774296824319c2133424b424380ba026423a8ce506fe1a02120c1e50005025e04b914901b21b2407280ed08b20a0c65d901d12b6282a04bd149012e118c20940bf81ae3d3475290372056099c04a40978422036412080d91d3601744e9901311ae4fbc07284f908b207c404b80be848311ac9f7423b913619aa118cbb503120c5a115d5b70f2e120a111c5f10b8507ee22696372cc5074615f96b5138e25b20e1c3a7154d02fe02e8099051230540ca883f017d06ae02e8f9283431efca56419f902218ec4204141819e22bc0f840f3825e020204fc0e90355025e4e6958880d703cc8cb400d8a1e3dfa004c441000700048368f61012e3aec0cf800900063f9c8c582fb200e050480f4009800241b47b080971d7608ac39f87070e6e43740358267032a04ac83580031fce411c0068f1111b20f5c83296a3231609bc7da82e7287e1b0400485712ce10036000906d1ec2025c75d901f001a027c8038141033f41941ae9068828300048368f61012e3aec115873721ba41ac0018fe72d4609bc7da852f1a69027e000906d1ec2025c75d822b0e6e437413380031fce504c18287fb056a04041628ccf2d4601fc13c828314c205cc6bd841e801b00048368f61012e3aec115873d10064514006409780063f9c039800101d203aca3b81ab03323c4404b904707de3d84000906d04ca04ac0018fe7231641a4173867b0d81025e0018fe701d206ac78880eb033201cc01c812b043e3d8407f8593005501ae00082890b7a000c7f382852d4601ac03983ef28ed01ae000906d20ca154c7b08ebb2292355a000d06b00063f9c10f8f610abe000404b81c3033e45142918fb500d616f42e585cd0282265437c827d01b2385a035c19f228a148c0018fe7009e3d84a0d8dd7184a411c21e80eb013e3aec173826300d5067e7b081a1208e074475d8263203e067c000896320d6070c0018fe711de013c7da969507362fb41ca82c7200e1cc45f481fb13724bda0fdc21f04f63fbc0f48ab883a3067c0e8873721ba41ac7b081c300063f9c477804f043e01cc97c826f1f6a00e4075839b287e1d5c1ca88ce8387000c7f3804f1ec200cc0e141d19ec2000c7f3804f02564e5411481c39e2206ac4d341a19ec2000c7f3804f025606849ca82291e2250744d341a180063f9c0cf82fb200e41ac09587370e7220ac0d085bd038614ac2a341a1a03e000c7f3906b283641bc0058fb4833f00048358f6100063f9c477855f009e57fc8a8918b0c0a361433689a7050a1d247da80230036258c1cd839501b2) (q (ReplayFast.packedGroup 6 0x63e00385bd001656240cd802f1efa063c79e419b83363cf47fa8ff30a2a37549cf8d568337063c7be8eb3215d063e0c78f7f1a8a14bc798418f8a2a376c39d87390ffe20ac88a966d1f89063621f8e8a82e7474481b416f887e23920a7c0070b7a40dc7a688511fa904ce1df82588237004c078811a8017002c0998e7906be07941e588331a42001c8ea400b9276002c7688e890a5e3b4473c813306be269c0f282fd079620cc69085bd23a9002e7688ea51cf204cc76a851d06be00dc3ea93a90e6e1cfc39e87391d821e44401882b0742053c9c084531d1213bc295853527de002c21b854712aa3a7473285bd22ba441486784e50ce628da0a7ced5089a3b32099cebb087e39e476a8ebb0882399475d843304ee3b3a087c0070b29042e21b9450819b033406e80bb1e86208c5b0847718ea042c1fe40bb802603741fe8013122233240b2810f029e345404080bb02660b8c57e8aa924d2481c7a09273161902ee0a78d150176004c0668297054a0cb4aa48a6d257d053e66480bb02ca15cc009810f1222479c06682e3064649e457e95211551043e48881650b462c440ff810f0f723452087cb1103fe0374aac816501022e3408792290f061f7c93994cf161902ee00980cd0d7602ec412814e82cb0374ab2414f9222332432980dd02860b8c67f8c4925fe33320a1cb0f25fe2bf2099cb7b0102277a087ca7f18923f6c5c640bb802603741fe4013819a02ec09982c104de03c411e810f03d22c340a1969504a6004a087c28304de08f4087947c82670b04141816d00760b6c32380cf0d860a04129866d02e651f205dc0cd05820a0cadb826f01e208f427c84f10b66092c09981e902da00ec9bf864b161a332416a864710920ac415a8eb11b0a45dc0d389d71296345432280bb14fd04ce066824b058209bc078823d03d22c340a181330cc21142009c0cd04de08f4009814f028604cc30e82c2829f0b0414192e50076450ca304133819a050cb4a826f026608f400982832b6e037468a8cc9029e04745888a19161e2bf44f982031272195c3228f9c829f03742df8d15019a5a54664811d0ae6053c4eb85b91d2a3ac4129918b02af13e4ae7414f8e563d020a1c0cd04de04cc11e80130506050ca51803d0b5651840ab80470d860a5c1408d852316094c2788374828709bc099823d019a004c14185ab02860a5c0a7816f05b6077c0eb816482df1b0c14081e103b205962839285066d053e6c2918b22920fdca55414385ae0b5415f86c303be079c30f861d0a0e0a044e289fe826708f4078811b019a0a0ca3e80138582053c91a820f0d8604cc00987ad109104ce16081e882373d0c23b8c7481e308f4078811b02160bd4903410b823603347a18bcf233e053c08582a118c1046e06684d3021e332408d8081023a4ab47ac411d862a5a544ef411b819a481c18a890a821f03340a782c1246a1b0c02c81eb1091042e4e580cb03d103c64888c39240e0c5444e8b5706422efa06ec0cd01ba042c08780f1050a08140a7828909b21f740ac80df01b602c44e58909177d03c608780f1050a311a087c10b01e2043c06e80b50236080c46f90d102b21f743c08349062a0474092c12f0bdd047626c8b88823703c406e8bcf195e001c18a889d2b8204c2085c0f10512033453d8a5b1482481c12a8323064229c454083cf145d03c623b80dd851203747a08cc9010e03c494991b305c62aa2078c0f1090503767a18007051203347a080dd050a1bbc4888ad90b9e518c05a8cc90b521c4426182cd062a493436e82d7052e333206ec2891e82043c58680dd050a2442078d5b7019b033462b89d901e2124c5b840f193b211dc67b858f10fd033665a89d9019a03c494d8b7081e3276438289d908ee21fc02e8017021603c44e5410b8106276410486d700ba23c400b8c57016201bc0f48723024903c67fc903d19ee0346191848a819b11dc43f40c3896e3b7a04ec523000e1a4ca0d95d30cd1009e0118164800f009c0859303239e042c01396bd0b7a001c1e583e707d6036400189a70235001e0b78027023a042c2d6841501a203340ec81e10512005c07896bd018602742cb818f0a4600ec353890325c62dfcb16800700c2097415d829a823b16b4144830c8187042cb5e818f01b102767b2802702165af42d684150186148c04e81bf0512317c1fd80070585030e08580270512005c07885968177080ca1b886e80ff01fc7be409d9d4a3b047688e79121e3b5203fc7591f01009e149812b0006063408582890b7a01fc949809d023a020c05d841d01520184142813301860b1401381432b32046c1b383cd0f263c843ca8f7a828741dc8468fbd05e63c62099cf4d206a409c819902b006e0f3448f411d80fe0a240c69293013a1c1408e8293134e000c08585bd02362db46908081000e0704a4b8d1b02760c5a08ec29328fa08b46708cdf14f202ae3718d68813b4a4c149810b0512005c2c4858305ce17342e58285013a1c14a3e80c70cce5a0204ec2e70b061624149810b0512005c01c809d06e625f48d38df9018e05c44de407f851201fc0558039014a0b9c038407f823a0a4c4d38003031a042c14485bd0b9604cc27784f30b0e148c08d822d0ec601fc03e908b137e09cc0cd94968267047414989a70006063408585bd0286348408dd3c502363df208ec293134e) (ReplayFast.packedGroup 6 0x94474140c181763d0a055c0e9018102a6392839f13f64a1a04fc203044501be00b803921de0c42020c171139500fe09d82c3057e0cac397403583a20b0a017c035005e001c51e803f006a00bc0038ad9215e3f947be90351d1a0994b19905700e60a2401c88a1050a268c56d403f806a00bc003803f006a00bc0038a3d02be00d40178289000e42bc7f28f7d283a146c7918073002e00e407f80eb005606640ae403fa15e3df41329056806b0a1401a403787d2000a01ac007005e42bc01b803f006a00bc7be8007215e16f49e7403f800e00bc85787bf000e00bc857828907be0f647688041000500de01790a8806b154c2aa827d211900be142802f00de00dc0018035051202a435a803f174e0c3201fc0a90dce1bbc367808300de00dc00185bd006a4f8439c882b007e1cec3ff8519051202ac04f8bc5179228e44cf8416813f00d401f8007001a0a242de809e81572f0c5228c1b183e02d44cf96e4815301bc01b80030b7a00d49f087391056001c00682890b9e44a42cd80a917862914246966d072a58940c940a9800e173c2cd8037000616f4037803527c21ce44158385007e1cec3ff85190106003414484030f621c4c06d8a39013f56eca1085092cda0f2c1ca80a880df027c01a803f04b63fc401f8035006e46e40014037887e027c01a803f051216f401b804100de096c2aa80ab279d01be1af8035007e16f400480e2806f01bc04f8035007e16f4001803701ce096c06e40e7800600d40038289176e0f2c153868281c73be47fb8ff11fda154c1e987a081bb3fdc7f883d90cea1252055c3cb111501be04f806f06be00241448041006a00fc003800d0b7a02ac06e8f271dee3c0c29793ac81bb00d401f8007001a16f401980e301ba3fdc84890ad07a62142071c0071da6053a06ec03303c628fc2978fc081571f1c0918e8303c621e2037c193072a00d40018037007e0a2400b85bd007258940258a6f17ce057c39f8719015603040cc88af00de447401583cb01de21440898ef880df0824037962110624fba060c07125dd02ae097816d01ce4bba04fc02f000e01cc746963315b245ec32d850109e21544b518035007e0a242de809f0c4200e488e89a307960fbc9e782650e69027e017935f22f6001c56c8e8d2c660a24039809f01560e542f286ef2d4600d401f80172d6a00e4075911d12c6069413289eb01fe0bec2d583ef005610cc08f40ab805e001c039935f15b245ec2f286ef0cb61544b518035007e570c14485bd01d644741e580ab244e4f3c132873506560e8c11c40ab800e0fba050d3c5000500d6017803f000e16f405580351dda027c79e85550142217406e40a1815600d47768f4d01c6002415b82b101823e044fc8d76811b46fc21a8f78806b16f4055808d000600d401f8761014102367bd843f015600fc003800d051216f47c0808d000601040c78f6e811b3e0401a808c831f19d42a983d3034e15e2055c0ab072a0a2401c804b050a018c038817902e2029425c89cb08d22552055c083007e001c56c95c30512087402096bd111610fc22d8f4d031e3e047bd952b252619d43228d2d154202ac69e40dd801232dc060c761007f001c7bf8007206e00fc00185150b7a00247928033087e42cc3f08fc4807f00fc0178289002e001c01c804b074201c4537802b2c5e02940af80ef1e4a06644cb403f800e41fc296835f1efe00bc041821d006e003414485bd045e247c9e48f2507961fe401f94811d5a1d0442e93e081430f84798402f800e002c0608003001200bc0cd8007147a0034005817301ba0282006c5150019028629780070b7a151c3fc8741014205667bf93951e49028614280072b125a8c00582671c5e32cc05040dd800e28f4322818c805f00bc06080091eca000c14280070b7a002c06e8159206a3d3481b902728b6085c28a8dd506a210fc39b873d0e7240e4401882b036251c45a741b1887e40e427588392065056601780c1072a001c56c8003051200f40ac946113c905660038ad9005e0304001818f050a00240058f6501ba056423b8ab882b3001c56c828903621a3c0ac903f246a339a0acc20529de1f740ac8f9701be16b48dd41b1949a06c4617418f8dd64d5a06ec3950512000c01e8009000e2b641bb804b029658944f2815f0b9e58cc37780dd11ce40fc0c781b189462f1a0c7c3990f3653ba06ed0351e9a40dc7818dd50e7e1e3481940c1800e002c1af80c102e656bc20c40c1850a00bc1af80d9000e0e54b1285cf0dde58cc14480dd2b125a8c8a483f3049a030423489e081bb0374003800b00620a142de818f1efe395479e96a31c39063e37e80dd800e0d7c419402f800e16f4005802f031e03741af94bd0e065a1c9f08739105659b448040dd805e001c06e891b20650376001800715b20e8c21f85dd01b9063e0178285000e002cac48a3d2d46451c0cd80090a5e06c4717402f800e2b6414285bd0016063c0178a3d02e65a8c0cd82190a5e25240018009014206c47bf8f6f0a1e0d4c2a9966d0fde1f942e881e12c660dac06e41e18d6a1bdc9ab836d01b906c600385bd0a2a099c1178f248337435c798402f800e16f40178f7d215e355c2a996a3211900be0cd8515005e375439d87390ffe20acb36854909ce15f47e2419b9efe143c0cd81a78ffa20acb368f3083373dfc88f96a31edd))))) (q (q (q (ReplayFast.packedGroup 6 0xd607482830062453c02f800f01d20df407680e500ca014401a805d1d3656dc20d80d903be1104075405d80620f2c074800b00da562402e800f00360df403e8f951f9a3dfc2128f80806b003c49488c300be006c074804f01da0394032803100a2015c14a83b92d5237a401a407d80360174074958900620f2c005806d1f2a035c350842b1fe63fd47fb8425068d01b606b90371e9a40d47ea850f0855013e02e821f1086562404d403581fa267415f945917e64c4c72f403181d200c4007805100ae017c02e806501ca03b400c835f14064dcc00484f70a4e119c1be820b053d00c607480310512003c02f96a914aa02e402b801b00ba0a0c0548275006a5a8c4198cbb009e133c03e800f2d564ce4185404f813230445f19606806b00c407482750512003c02f96a914aa02e49d9805d0d92452405f95b71f6500c6144800f00be5aa452a80e9006202e44194031862a003c02f82990486400480e801b88ea003e00780350062006c032403185120c3a00dc05f01d2003c141801b006a01b402795af006101b613a9589062a5a8c04b404f80ba20cc7ef806c806b019402f800f0036006402591df001e006c93980e90512574c1fc40318512065400d80e9001e035c141927301ce3d4475590230a4210ac04a8fd52d4640ba007c05f00ba003c24195b701d2006c06e8030801f003c02e81370036017c0748283006a2ae407c85a5080a09d40b3804f0f8636ecac4404f80ba120a01ac05f00ba253a007c05f00ba253c02f80e90036017402b8051001e006406e80f9157209d450691a10fe9006e027805f00ba253c074801b06be017456d8ab900120a0c01a404f88c6039421f805124e60844074803d00ba110414f88a92bde06d415f401b81d2006c81a806501ba49cc02780e78a861504141805d0512035c48e8bc703fe168c7a68ea52a3e15b498880bf08565a8c7ea40dd8152013c8c4903480cb003c1af803d00be002407680e900a2019439a8275116206040988b7b05ea055424480ba80cb017c007828300a203a407680e506be002402e831500ca18fc06e80e701f64d4c01ac43f052600d4ac440fb883656dcb7e863103be4d5c37280eb0566086c47940eb80ba57bc14f40e7862a017c1af8009179e06ac4c8843f213a10e465740dd8016013c7a6903506ae3e92032c05f01d20174060804f157a301c6cb8c012b6e2ee45f0400f801e00c2027c04f001500c6032805f01d2002c001828301ba00c4027c173009e569a018c03100ba4d4c4ec80e70c7e4f14071cf3106d23df206ec05f0506019418a80e9015201740d580e30ada0912032c05f01d202a402e828304ea06ac5f08abd177e09142b68d6c801f0374075800f00be03a4005800301520174141805700a20b04b4a802b04ea04ac5f88065157a2efc2d181ff01f60f74071951f16f60c6c0408c0881f7000c7188319194503ae001805f01d2002c01880eb07964f147988af11efa0da431f80ba81d7000c02f80e9001600c402e828301ce4f1457880991e623df4171836881cf0c54054805d05120f741ed80e3011e039c0ff8b7515a20cac198814315fa195c58940e7862a039c5ab81c70662312a073c31522dd038e55e8801177d037602f80e9134e0374001805d0512038c7988f7d1e9a3d0c31f83690796234c6f740e380be0a0c074800b062a000c054805d051e2b744008c3881bb017c0748275179d02a6144819500ba02a407480dd009e569c040805104ea015c4d28a0d0fea574c00d8439062a017c149949f01b23fa206ec0dd051206540748283196502a606e83cb05120654074827500160a0c00d863f0152562451e819b001a5a8c29783f30a8e0d7c3fc87f300121d043ff815904ce3dbc2a985790ce605ba054c289032a03a413a805f00a2015c00d805d009e569c054833b134a574c50687f5013a24a45588293293e0364a5340a9809e03740548289032a03a413a80ed00361a4c9428de902f6217c07d40dd803611d406e80a9051206540748275062a017c00d88f31fd2039c372859504be396206ec289032a03a402e80dd009e165409b95a681bb0a240ca80e904ea002c02f828300360174ac4817301c6270c19582fb2dfa3172054c289032a03a413a805101ca006c02e80a901ba377423380090d8a0d7c46980e281bb0a240ca80a901d209d4141801b11a20eec65993d51252042a054c0a901ba0a240ca80e904ea0c5402f80510506006c4798929118632cc233868505263fa41c680d881530374144819501d209d418a805f0506006c4798fe901ce1b942ca95892d4602a2073c289032a006c461892901d2002c02f80510506584c4da86cd2c7a2d6c06c808f0531038e144819501d209d418a805f05065624b51824281bb11d400dc0dd00360a240ca80e300be03a41418cb326e5038e02e828901c6224c06e819500be059414195b701d20064ac496a30d91038e06e8289032a03a44f840dd8512065402780dd01d2569a06ec2930512017c00d805d11260594527886101d2013c06e801900ae014427f93bb1d360b041dc401b89de006c02f804f0a4a03a406ec289032a0174ad3889302ca0064adb937e803713c414481950506038c128801b0986093c277805d01ba293c449832b065a53ac1b78165072203641af852700124272071c289032a03a4ac440dd844e) (ReplayFast.packedGroup 6 0xa4c087800100160dec0d78f4d01e6039617c834b182a021c072412999ca301c04580be8233001c1a34117825200a2048c0070b22548c4e8407b80f60a6a021d303012100de39a9008806700dc0888033000900de1668358806706bc01990b10866147c01c800306f60ca406c804b00e200aa019c0371f8e14bc81c80330faa1cfc3c887190e6e4374038851500720ca40158043009608d484082e1174a045c0018199051d00de01987d50e7e1e4428a807100721914194802b0096409c4228433000500160028505035e08840ed4005800a04647bd8f811ef23df4288844d06aa175c07b8813103220540fd87190f2220ac2428487107a3dbc00593dd1efe3cc410c852f0a8e1f942b78551050e00dc89d4119800a0ea428a800505ba067401987d50e7a200c39f87910a2a0b4c28b90a50232002c9fe82930005046601c8e29085e000c08c9088800b3c9c7908f231e3e3bb4288844d1026206c3d987410faa1d140028f650006598c00d844886b3076c79141af835e3df2110c5050a2a067432290310c7240ca0ced0a7215a53dc0cc819d0156002a0edc1db1e0506be3f48f4c812b06bc110405d84060252028c56b2cd5005e00b8050801f003c02e406f801e01ba1abc00f0759009e00780268273003c09c409d802e02720a0c017028104f6007813c86a7003c2f041eb802e07aa1a8c00f2c5d07a600b81e8869f003ca5141a9801e06a21a3c00f072d0d160078536827f003c09f433f802e23da19cc0170bfd0cbe00788628653003c22a431f802e12ea18dc017067d0c6600783448623005c305430f801e1d8a186c00f0cdd0c2e00b836285fb003c4b042f9801e0de215ec00f05790bd600783fa85e3005c41b42ef801e291a173c00f2c3d0b6600b82d8859b003c1b942cb801e16aa06ac00f01a905b6007816c83db003c0f642c9801e0dc215bc0170bd90ad600786fa80e3003c03842b3802e10ea119c01704650ac600b87c0854f003c51542a5802e1b1a150c01709c50a7e007904e818f005c0634121801e048214dc00f13710a66007962c852f003c1e24295801e4b92148c00f002e1b2a147c00f2aa10a2e00789be8297003c0a54289802e24fa142c00f10b50a0e0078b4284fb005c47c4277801e0bc20fac00f03e909d600b897284e7005c4ff4267802e2372132c00f0e11097e0078b7684b7005c2e24251801e24f2127c00f18bd093600794188497003c8214243801e3cba11ec0171df908e600782c8845f003c7e44227801e3cea110c00f280d087e00b8994843b005c2ac421b802e18ca10bc0171419084e00b89a88207005c0814211802e236a105c00f290107de00b876c83cf003c1ac41e3802e22ea0f0c0171165074600b963a838f003c9e141b5801e57e20d8c00f2b0106ae0078a14834f003ca3e41a5802e10b20c9c0170d4d02be00b80ae831f005c440417f802e21f20bdc00f051505be007821282cf003c5124165801e29620acc00f14d105560078a5a829f003c531414d801e284a031c00f00c500ae00b802a8287003c51d4137801e2842091c00f1499047e0078a168227005c285410b801e2a3a07fc00f143903f60078a2881f7003c54040f9801e2862076c00f148103ae0078a7a81d3003c54d40e7801e2a1a072c00f151103760078a5e81af003c53240cd801e2a0a05fc00f14fd02e60078a2c8153003c51140a5801e287a04dc00f144d025e0078a0e812b003c5194089801e290a03ec00f152901b60078a2080d3003c5424017801e005a032d42f0ac627da02fc1af0666199419d4057801e01c405240518ac20b2c21d404f805e00d2022c2c7008a444201ac03519f2013c67a8065094a338c02f91330efe1c8402b800f00a204fc67f8a7d0dc626cc0348b0f09064c64adb8cb080d3053438289cb010602c474f4065806a475c02fc057001e014409f8199019901768fe832f01aa1a7202bc03519f2013c67a8d01094e301419191a480a3003c53e803519f21b8c0278cf5171656cc0bf8d5b032900d623a8cff006a2e2c23b8165116e1dfc3908b0f03f2118c9158cee809f015c23a8057009e34043318065161e118c6778cff18ee114418a8d96809f019402b846319de01440278475161e33fc368814505c601743a1857e809f0194587805f19c601445c58089009d019623b805680bf015c02f80691a02439c032406980d2017c02b846319de198c0c3847708a20a4417a806c80d3015c2318cef062a01a4680818708ee11d4036cb0f028a33fc0b2955923f2186c2bf85f50efe0444a96844680d30c5402b806588ee014402b846319de11d402e405f806a015a02eccff0da22c3c0fe816503ee578201acc931a0211dc01a8b0e80af3fa402b8d010646065202bcfe9062a33e4331829119fe1334587874d124501460078a7c809f2e2c0ff86d70ce6439c1a48783015229f445c8ce3249a013c05b8cea809f07fc36b867321ce0d243c18729171642e490e8cf9096a0c7c3e58cca806b30140ff8d310efe1c842318cef08ea16fc915403186f63cc200dc3e9111500662398abc801f017c144800f00ca006c018806900325aa46f495d32b4100c600d82930036148c03280e90062003c02f828900325aa41f8855d2b3a0d6a00dc0e900620fe4141803101d200d41fa96a3001e006c027805100ae1114056820b11e5)) (q (ReplayFast.packedGroup 6 0x1c01a803708ea000201bc03700f202740874079821e005429283ed088206fc04840578796090201bc1b112c500d6291898707a900ce003868d0d221b940b040278bce1a1c159401580660e5402b8015006e1a2c3488079006a024c05682e523d6009c46180a6815b00cc1ca8000814f16142f5821b0616087c4d680d88067015c00a80370d161a4403c80930b0a00cc17d8e090c0a087a019c079002a00dc04983cb0066324c07180a715e232641f695a6814f11ec0404033806e01e400a8093079600d401982e700ff03d40019599278a01fc578403380f2005401b80930796002c18c8033112e569c22083c6806711e4003800b00f2005401b809308f605ec01982c88127001c034829719260672037c175036605ba02bc015006e01e4003858d012601a414b8c93001611cc127403780f2005401a806f0a4a000c01b95990126043c1e580568127149427984ef00f20e5406c8e9b133500de037801500f213cca4e8101291a359c17d82ff0a4a001c2b6817b0676268438281b3020a064c32e803b00c63fbc23c8473072a166c01b8277169a3c32037c29300f2005401a8007184a043c2c8855d067601bc0bd952307e2028c223810d109101be22081b707e100d634981fa804f005418a80070ada037200ac01500d2043c64987bb033900560138007002a005e23c8160802b005400b85250006001c66a95d3079601e401a82ab003a0e3c0ed4035802e14940138e9b01b2038c49995d709ad005e0038cd5004e01e4a9185912b8e30940848035002e110471481bc806b001c0b08ddf0c62361c0f34017800e335403c95c7184a04240138e9b01b22f3c0aa8c7101c600d412e80b7126607bc04185e9249900560138079069a005c32f866505520ab400a80231141005e01380071ba21a643748161002d009e03c85230bce07ec053843f0886009c3528093015a01bc07b402783f6161421e868d000e1584291831b056e1abc01341fb800e1584291952309aa561a037c0070ac211e402a89ab087a093403783fe81ef001c1a383ed00060f2c03c80f703b70364071847708ea03044fa40f7800e15842f385231d360acc612810880f303dc23b807883632ed419d89ea80f30a4c0ed81b100f2000c1098f4d03f60dec06c804b0531084e56d8f431d3603620fdc003207240147a690331e062084005841d1a4640aa0edc47501ed06c607b847501ee01e4003917d135610f434684df08ee07548958953202606c4885846d15b503764b181db01ba150c15a8bce83b723045b580d719121b7475a40dd813e02e443580dc8363258c0608a4f03623c4c2d080b71012153c57140f780f20002071c0070ada00d40aa8c7505da31c203cc079087e04ac00180c707960e5421a83610f122bc49e288690eb63cc427a8f78818f11cc0344079872a0e8c03c83cb00d2043c23f8c9312c61eec17a893a80f3000c57893c500f1010e0038cd4806f569c68b403386660cec15186650b1a161410986910e3a044a018c16f1241000601880170526001cae9817b0002010c9c080048003000414c40318066005c0038523130d0006019863f052601a41e5804b000203649e28031225a3df2019c033034e097c1498069090656dc01b80c701c60b0c14882bb086e011c02594a10d661b0c38f8415084e579c18640e3818e00cc01b84832b6e097c00b80070a46110c3068c2505720abcae98747002e001c01981a7018e574c03494650439031e00b800713560a4c034809d8796258c0ed8000806f00dc149806907960c0a01bc0370066120cadb80170526001c04e82bd018e111c14c804b1392060425a80d91805031e2418007018d027601b80070066120c149809d018f10dc229804302f5027601b8017052601a41e58007088e0a6402589c9000203640f281af06a500de00b800700660b2c1498338806711f400380170066148c612805902e205dc0298435006e0a94496889f2a4623ec0bd403780660164029801707aa00dc10b809c806f0a4c00b8033086a05dc0af80690796031c6688001006e04ac06c892714a2437c07b8262818f005c0198523000e309474a817a806705e40b88177002e0a4c00395d30066010c9bf947508ae11c474a86f10611010e03483cb00860004acc8057a78a06bc0714033800e05ea00bc0690b0a16341498007002e097c0638033051208ac2418057086e114c2148cd301b2044c31b85b70689015e22394a1053100ce034858d0b0a005c06381a704be10f4349861d05d651942608e870159005e034829300a605dc02c8179006610f4349805707e202b434980690b0a001c00b91b71bfe21d2019c05902ee01a42c2858d05260a240fd83eb00ae124c2238469076200cc38041fb80d216142c6828902ee0a4c1e583f1051607a40008005021a1c040edc1e5035d01a60348389000e002c08780a705264eec0ed824f01b24dfc9c0804b08d20a5422341db800e4eec0348389021e0a4c09f817b0e0a120c040920113022db446b89d4814f001c29181191bae1a4c05340698526043c003806902321a4c8ea8d21088625fa0cec2f5001501a6003805b00aa0e841ca8293021e11e423282650d16067413a800100d2111c8ae837b035e1c02034c315022203d4690800b134e095c034833113cd01a6072834b0496021c36d834300d1067623c84bf072a) (q (ReplayFast.packedGroup 6 0xc3a59589176d010e007918a803f03142dc81eb073a0314021801f0b7207ac1c180330a5201a4649803304fa1c1441980f313c636f200fc01f0086006c0198528803f007c021c0d523fa06d200fcad5018a034c03c81d700ea007c4ce8d7a803f03142dc81eb070600cc19f86b301a601e40578075003e00dc88d818f02fe16ec1504037814647f48c5801b192600cc34e942d23360c5409380c51b0e481c4f38c5b1a2500c60408af0800f00042398293000201540188007006e043c06c83cb15e238c405d8439026100de0038055018a4c0c01880d902a600cc05d901315e22dec1e583c3061d00c60038030806b019c79e400780020154062803500661ba400390c908160d5c005803700860c7c02d82f48087000402a8035000e00dc06290c90aba0c440384037842a06d2003c01528ea3f8401f800703de0b0a01ac037006a51d401b804300aa031486481d100e300fc1614055800211cc038808d00aa00cc000869108ee137c0ec80c50156069c4758e950502036400a822d0b5e004c44b408d80e2031418a856d021e00dc1e582931d2a000ca3a80d9278a06fc015810080e3000423a88ef0526257448a82cb000601c45b68f3680e32574000829b122a361406082cb05f60364005803f1ebe141c164404780560e847b580bd01c604ac001839502f23d3479880450796046410f40459efa14b432883650f12437402294f31e8e0b1417087fb011a3bb2015c0bd08863df4776802b008e0452015c04b2cd6057c07495991dda0d7c095803900e200ac0778095222e1e4c38d8106812b0f2c88e40479dda01c479880e906be04ac7be80391ed603640e580630092011c04a8f4d05e60b1416382e11e8e46fc48c8f7883973bb4074835f0256057c0f480ef044a51920bcc0bd0886566208ac0bd01c6000c088959901b23dac29681151efe1d8432841158ca20f2c08c41079fb2045205ec21b1f0203d47be8511043a3bb401c835f2b32072c1ca94450a8601c4025802b2cd6057c0bc91b51ef24e044a08107081a02f20e5c0f51f023df40d781ca843f1d847bf41cbab32072a10ec21d0437086c001421d9f023df42888eed06be087c3e2878f0f16200c415821d1e99087e01c839501b2012c038966b005611f42348179035e1c049f789551339087671386450a89086e22084330746001210cc21902e9019695f92bb00c908660ac8ca10f46323210bc0fd0ae6059a109c0fb0ae6013a07dc0fb1626047423b8cfc81f703ec0af811d19fa11d468a40fb81f607f408e8cfd009e1b8464282e8823b56f41098c0909a63e7c63c811d1eb1084e23e80fb1a0653bc3f18785226603ec02780f1255e3022108c1ff224503de08780330f7500be01780f681bb00bc06e420b805e11ba103c02f11210656017819483f700bc44c41f9805e293a0f8c02f12bd07be01782f083d700bc35c41e7805e0a9a0f1c02f12390086017802083b700bc14241bf805e0a0a0dec02f112506d601781b4836700bc3784167805e059a0d8c02f16d506960178b02834700bc56b419d805e2c920c8c02f1669035e01780d6830b00bc574417d805e32720bdc02f155d05d60178ca482c300bc68f413d805e320a08bc02f1a31044e0178b3c821b063c16a410b887e1802084c85323463efa081c3150205041618081f08207054c5da4101800211d401a80bb2b4d03de0f681ab2692224a074c00301c710cc22083a3087e001206ed5891d6d032e08982a304e50316017817a816302c4b6140238c4a58640e78022815b1eec00540a78f760f44005409d88ea024e308800106f9024605d8bce80ff082ca3c407d82e207aa03cc033082101a601983f880b71e64000405585ca0002007c033001d00fe0258350800f001c9dd4037800e574a019cc930001005e19280c48003000423280168063005400382ee802f005c019807880475b04b734017800e05ec00084790066001c3788001002e3354ae985230ac2264c31e82c1030a35ea00bc0070066574c66a86f10062005c6bd82c10c7a264c2928eef007e0cda00bc031000e00cc66a801700d2008c2188161066e04ec9964031806e008c0c88fef0196091c8a586bd2bd201840184037800e00cc0b08d7b0656045a019c033006e0002019c0150c3a00cc02a94870029015603485850b1a00540198055000e04f424140558c260a22019c069002a001c18a83310466017402d8195000e00cc90383490f061f7c00b800700aa2ec202ec1f900b9016e18a80150662016c00b856d0dc248343c1877b0f021ca43b5880b240e57f400a8331065a0c545cf8cd70216349c0be8087225e068c14681112b69016e00b856d030228143709533241a16843c18c192e22306a02ac05500fa228c0744055810e237c05b8d29029234aa019c6dd0dc634e200bc00100aa00cc00380168067000402a80690066001cae98cd50a46074421a82108067016c00a80330349016e30e8663000e37440b0405580020e84048800100d2016c02a807f2566449c133407f800e574c66a800100b601540f081e305de0054034836b00fe0fc41de825b093101fe00080072ba6335402d805503c2078c034836b072a0f2c03f4091800201a4349869101220cb425e86631af6016c02a82c10206099a048c069034a005202ec20700b901e601a8015006f001c1d082ee806b) (ReplayFast.packedGroup 6 0xd400a810f01fa059c04c81370aea0c8c09d965d20ba12ac0364043806a005407e832b023e195c09b80c5062a059c36980990aea11d404d8463014a1894263859b0b4203fc23980d301f2150c2e18223050220140e2921e806b04dc04c80a9006a0cc406880fc806b000401a95c101f900d604c80a901a204da019c03308e600cc01a847512c500d60198015008e00d48f8804315d9011e023803500aa47c42a1893900862ada02ac03308ee2b7431f8f43008e1b841088034808f011c021805503e200cc00a81750646065202ac463006500d601a804788ea00ca01ac033006a258c06b804702aa150c85a404788e600ca021c4770067011c000804322be0154019823b1a6d00ce02a805b008e050c021915f156e00cc000812717be12c45e884fd240e52ec18a83170c62518416d82d9218d015602d80470286010c55b80330dbe0154088840e80ab00cc0238043156e016c0a1915f1ae252ec31882db03ae4664081808104620c540dc80831b5d010e02381430066000402191991ae20c540928103176a0154476404380ce0004021869d0bea4afc23e89630066011c0a1820508d22f548ce923511d9019e0238033080234dc168874c80b70654023c0330086011c02d84cd12c6054c956817480b7011c019805b0b1e06c202dc047030a010c092404780b6010c0238153006656f4903832100d1019600f894e80b7010c023815312c60194019805b00ce166202dc05b08f6055202dc0330dbe016c03880b905ee43e2038c05b0066011c007825502c9016e0198043008e054c4b18543000257cc2fa869c808f019402d803300860564a9c8047024a056436f8aed24da019e134920680cb019423d803300b6019c0ac82052da232345a686ab255e31045768065070232540a2876e80cf010c000869d0bea4afc019815312c6019c26695bd029a48d42e4406782a6258c10294ef169a1f6c3f186ab103e1e14324815312c60b7c914806700d302045524067a46a04945ae4065808600cc000806502a61a744b185f500ce055410294ef255e2d343ed86ab103e03c4324406782a6258c2a185c3101e1f7c26c406580ca01a402d80330dbe010c033406980b60564023849080cf05640928aed24da08fc2074065800242aa030c01b2b71017e36f90d880b715cc021800106464162023c033040a00040238b6f0ae6016c5b2818307ca077202dc04716de016c2b9804300021f2c5af831d20b1016e0238b6f0ae600cc1028b67176a4c6a023c033010e496c02381491935011e023803324b60ed402d872518d9016e023803324b649a49098c40808f00cc92d80870431010e18a92070067016c0238ca1008a010c5738001012600cc62d405b808e3284022804315ce00040a98c5b00ab4afc91a4047808a010c573814f040605f43708bd912720c8c2b98d312a661df435488170cfe191423e8962808b053c0be804315ce01144b1869708f631d2022c04308fa2b9a021c17d0dc2053c0fe815f23e2258c04e8ca117b248b46988b690efe1e0c390871101be036c0e78083028e058c68881110c62513416d403588ee0532019d19f246a03848cd4027813202248f88c14802b1ba40198035030e4a140eb81d9004e00541fc8043006a118c2398187002a0fe41f78075004e4a140ea86e9086a1a2487880450ee20e2c1db823c808b1ba40138035030e00541f7928503aa10d487886090c32038464980330562112c439404380be1a5200ac02700661ba400a40378b72031200ac68b002a031498185b904b1009e01a928503aa00cc3748037002a010c332918f22561a64013827e808706d400a4037806a061c37483ef07f20b3c34d92bb00ea06d44364035806a324c01b80430f7620ca021c03500661ba4649810a806f00cc94281f3041e026423a847308c65a2c021877f006e34348f880cc8087395c6548160806f207c09e8c6f0bb6258a01ac0c700661ba400a80c513023a5486493030cc615a40994033800e118c01a8c930f761ba423b803308ea00dc239861d285a466c06281e7009a07ac1e080dd1d7a070c005403788e61ba426f81d903aa1874ae0869505363c7201ac18707de0fe43748c9301ea093401b861d006900de374918b065a019201ad42d23361a5415f81e7235d00ce3748007238900c657d8cc4803f00c400f83cb07460e540504031803e0f2c1d083a3072a3df400180471ed63d344d3812b0a5a19440d780451e61007e030803300160e841d18395000e03149818035006205cc04c82e3003d00d6001800b072a091423c81952cf61b84121922502b500ce1d180f7072a58c43418003278a011a018c3cb00625624b18868280630f2c6e0914900e6447200fc0030016269c51e83690335006e0198043003e006c8ab92c5006a2b5403a81c722b2446c881803680370e541e58035003601840184033806a010c00f803300ea10d43ce4033806a006c1ca83cb0066000c5db8046806700d41e5803300364ecc308804303320e54001885d036e0cc43e38af112c60b8c22740358086007c019839500aa00d490586110086324c019844522ae07040dd95890662016a01ac033033220cc9d98003001656245db803519450156062826f0086007c019839500aa0d7c9058ad50066466ca1680431926455c416958900121b940dd805b8412457a02ac0331066)))) (q (q (ReplayFast.packedGroup 6 0x5622017c02f035602dc1a040318022008c008800f018a001cac48279003a0c0448a401d80160394003918b07e900460068011003a1c14010c20900b2014c097815f03320314003802b036a038c9d980d928ea4fbc27c8151285e05040ae87c6803b00a40074011801e003400e8011007a0084014c32b0065008616581a7000e036401089e304a613e40da838e804302040da83771d3606f401881ab006a0d0200ec00f0596069c18a800d000e018c02589c9003a011408685f52b123c7401983310656076c8c59227004206f401883410b420142010c00701d22de41af94fa803b018c00782cb000e0074010832b05f62b6c4f140218096003c16581a704be0c5415781db0a02094cad381bd035657741a0401d80c6012400780c504be033c4e481a72b6e0b6c09686bb0d860a042658df7244e10c4002400f801e00740928022803b003cb35804b001a038c06c401980a6016448a817703c2065c023400f800e282a006c00d001e001c00c81a91415006600680c504de003c00a80fb04260f2c19180071eb6415c7d887350a2a1344825400d801e0c5400c848105960314137800f002a084c0038f7f147a00347238fc48033031400780150426013c00380bf040607ec395877d19da1d4474a823704d6020c094930308ee052c1fc400f803200cc09d800f003200cc19e800f08fa007400c800f027e00cc1958213000e0b2c7b280212556531c3ea839b0a562bbc39f819f1f7605ac3c8814b021251747db4021834e001c130918b04a613c4503907303424f1200ec019001e04fc0198213000e3e34779847d000e3d4c79a80c504de007430b90b2803b152c3f787f721ba1e4495187c51eda052c7b34019801e006430880fb042617d4098804f00ba1f447ce40198032003c4618023003a3d9404980c50046001c1098033058600a44728261033e21241b4839b007a3d9a00ec0c50046230c4948019000e044401f8299007605dc0b68437039200740b7841b08ce212432e844100421cc4294806b07ed00661e582510159003e05f8cfb009e001c007857519ca031413780f101d22ffc1af808307f1003e02a804f19f61b7c05f800f245a2e32007c04f0dbe02fc003800f199a010c00c80f1013e2ffc7d580e9011602141b44055809e02fc67d820501f6084c41d800701e240da028ccd9095a50ca023c2b90065011615f8032802f005c04c40358da615cc7474023803e02aa00dc2c30065006618a95c10065005e00c80170226006c0c88195004612cc0bd800f04aa0692011c019002e044c00d8191004602046b840238032006c0c88195119605ea00bc0170032006c0c88205032a022c0b484b10aee101c3ec80b5016e1e940d1829d0339006e00c8195002a044c2bb8017011603141018d3106461e0c3be87110ea24b74135819d046e3a5200cc017006a006c00c8023001e0114106803302762352022c017011609dc0238b388047006400b808b004602045ff402380320314011801700362aec0228051160224e42a1847315f9014600d80190046031455d80450db215d400b808b0cae014445388ab04ee060c95e8d31127209b498495331f3a02cc3c1853b0a8614fc1bd859d0bee1e9c1f187e70f3e0eca028c0190796043c55d8575002e022c239800b00a24162022c6d90aea005c5828203251e5784a99877b0d52166c3b581cc80874d2c3aa91728047006c011805500862ce404083310089010e00d805508ea010a02ac0170032022c1018047a41234c2011c01b0046010c0a984751671010e59f8015166d008e1e58673021e00642ba90590646006600d8ac5003211d456440198066008c31f83cb00362b1400a810f159615c400b820320b22aec021801920e1010eb4a8ab8804718fc00d8ac5002a2b2c2b88017062a080c111801983c6006200dc0170036022c0418043040a008c56588bf0d52062c18a93170065008e00b801b0116010c2698001040a02046b884a507be2b0c83880610b82078c55e401b818a011c0118043008e006c02a80170aea4b5459480611646129402f40558aea005c96a8205161203445948081027e1dd459340238aea134c00084b12155006e1e5801b08ca015200dc0470086005c102801b01a22cbc0408023027e2c2c3ba8b2c8047011c00b80430dbe018459584a521b1006e1e58055002e011c021805f0962432400d9601002e08140118479167d011e00b83cb008e24bc6d74055801608e4b3540478086005c1028081008e04fc55e87751591011e02186df002e018400d8ac3094a4724b728ab5016e43245604043802e00d61e580a6802f005c07e80150085005e0b38035008e01b404b80171039011e0b38043008e487407f85a1006a025c09b801501fa0c9c10b829f2a65011e09b8043002a085c07e8035012e02643dd810f011e030a021c0a9026e00d404b81670086032407e40438066000401a809702ce187434e831524221e0c3ef816701521b7c01a809703ea136a01ac03302ce00d409b87ed01fa085c19180430ca6195432b806d023e4a0419580ff104e04ecb2e80a8808704dc3f680fd0646085c062803502ce010c0548277104e1f3c07f84a7242601b2021c04708ea010c07f8167013606acadb80a5101211cc07c404782ce010c07f85a1026e1fb407e8323042e491a021c20d027623540da40358086) (q (ReplayFast.packedGroup 5 0x760018f7c800f031400f8006801309dc00e40038066000c09a800308820c4c0018295009603641bd8008803b0ebc0ca4003803e038c00140178022191c0ed401180162ae2001c00308ee000c02b8475002a043c9d981a9005a08a439b90dd0016009c0088ab92b5d0046062826f08ea002c01381a9002a043c16289011c6a1962001c011000600f44f6800480270c540058cba800700441c48003000220cc0f2401180ae10fc02b800588660012007c195044e3a4c0a38fae801b543c1e4400b818a001e006800b0046002c16580330656002c01080068017002c01a400d80160072003c011001a18fc007804f0db2001c1098575002a2754ade8ce901d6080c8e9884a8023002c74a4007801a18fc0078007206d003e137811a8017002c0078011059a05dc009401184f2003c09c800b008e0c1c1828915002600e4406801100fd004e006863f000e17f44a580c10a8606f4b4a81f88023002c00d802f00224c0c22584350935004621f800707dd003e005802f04f2003431f80072316094c27885010022011c00d800f087e245412f82ad055e019430e80132cb6074c1fb4013a23a082a008c007059a282a007c1df03aa002c13c800d0c7e011c398899d05b61acc03e84df00c9002e0178279001e002c008918b04a614040208315001a18fc165825f00ca0abc009804513920a52009c00d0c7e001c21f914907ee274c903811719c21a5c07340118052003a005c00f005e11dc10682cb04be002c0c481f68017003c23b825f05960834017918b04a6140400581930a0d002e00a833508ee0b2c106800d0c7e001c0ef81ad09be1acc16d83f51a8e10fc00b800b040e21540b9400f806600bc13c800d0c7e003c3598011139a094c48a832d05f604e40d982d709ba118c490401183a60c5400384f10ad2092419b801500220fdc8a492070496002a008c007140d003e0e9802f1e3a09ec006863f000e096451e800b02e6004c322818d01b10036006847500210036006847d002100360078011001a0b2c12f81a7006a010c01f82fb04a613e428082af2b6e18c4a30937f069e0362021c0c504f20044049800f02da10240378105066d00fe0088753018a003c008803f0596069c01a827b1e3a010c26a80448087003c0089405027e500201fc32f001d00eeae880d88063185c019402f80ee01ea00ec00710b90046017803b001e00c41658011018a001c00e800b26060bec0b98f5f03d900be01d800f00620b2c008802f003a0cb4019402f818a00ec00780310596069c0088315000e0cec19b82fb049200bc08688ad019600f4a5f402f800e00bc4f8403b801e00c41658035800e) (ReplayFast.packedGroup 3 0x2c0ca8543034e56dc17e8035006e006c2fa800b032a150c17e80350246080c0d38435093630a401280410369009661b8181177612bc4bd401b803601140168df704a6055c0ed4009801600240328010801b00340d3803f009609c406c400d88ea002c049800f0062024c005800d034e006c18a80250052009c9038f94804f003426794b7005600f4129918b09f200ea012c195004a00bc013822f01623e52015cfe301890036062800d0065005e00b80328007000c0154025804a00ca020c201006500fe09080328073013406240359d2a0312017c9c1006500b6b5a8032804f0a04062402384f20312010c00b195d))) (q (ReplayFast.packedGroup 2 0x24234803901b1002e23e8009803e002c0ca800901da2af40ff800d0122212c3bf872124563004adb890517c1003600484750016024c0068f93001d00360058c03023a4a6c0c080411e560082004c01d001606542a1800d0246078c0048015186e051c00895b700360bf40b696af002d006e0068009002a) (q (ReplayFast.packedGroup 1 0x2423b800902ee000421f80048003002c003800100060034419800e800f001c0488cda801f00240b88001004601f44e581390032462c1fb8012801b) (ReplayFast.packedGroup 0 0x908f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34370 : (runProg 6 (evenMask 217) (s34370,get4 s34370 0) p34370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h40 h68 h82 h84 h86 h88 h96 h104 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R Z7487 u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),Z4718,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1993,(R Z5376 u86 86),Z1993,Z1993⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6522 u116 116),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z244,Z4048,(R (R Z7781 u40 40) u104 104),Z244⟩,⟨(R Z1181 u83 83),Z4867,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u108 Z2287 108),(R Z5555 u26 26),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3200,(R Z6916 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z440 65),(R Z4280 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1481,Z4998,Z1481,Z1481⟩,⟨(R u113 Z2534 113),Z5787,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,(R Z7108 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z632 15),Z4460,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1796,Z5136,Z1796,Z1796⟩,⟨Z2781,(R (R Z6144 u40 40) u104 104),Z2781,Z2781⟩,⟨Z3617,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R (R Z7648 u92 92) u110 110),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4746,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2105 u42 42),(R Z5405 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3013,(R (R Z6603 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨Z288,Z4098,(R (R (R Z7819 u40 40) u104 104) u110 110),Z288⟩,⟨Z1273,Z4903,Z1273,Z1273⟩,⟨(R Z2345 u110 110),(R Z5583 u26 26),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3232 63),(R Z6972 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z488,Z4320,Z488,Z488⟩,⟨(R u32 Z1514 32),Z5028,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2551 49),Z5815,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,(R (R (R Z7154 u40 40) u104 104) u110 110),Z3434,Z3434⟩⟩,⟨⟨Z691,Z4502,Z691,Z691⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5169,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u63 Z2814 63),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3666,(R (R Z7334 u83 83) u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3903,(R (R Z7685 u92 92) u116 116),(R u65 Z68 65)⟩,⟨Z1045,(R Z4789 u86 86),Z1045,Z1045⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5430 u26 26),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3075,(R (R Z6648 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z320 15),(R Z4134 u26 26),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1339 u82 82),(R Z4944 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2401,Z5648,Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5074 u26 26) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2659,Z6030,Z2659,Z2659⟩,⟨Z3496,(R (R Z7199 u82 82) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R Z722 u110 110),Z4604,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1918,(R Z5318 u86 86),Z1918,Z1918⟩,⟨(R Z2881 u24 24),Z6308,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3721,(R (R (R (R Z7379 u40 40) u83 83) u104 104) u110 110),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4002,Z7732,(R u84 (R u68 Z187 68) 84)⟩,⟨Z1086,(R Z4820 u26 26),Z1086,Z1086⟩,⟨Z2241,(R Z5522 u26 26),Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6891,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4178,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1404,(R Z4971 u26 26),Z1404,Z1404⟩,⟨(R u49 Z2509 49),Z5757,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7033 u110 110),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z568,(R Z4412 u26 26),Z568,Z568⟩,⟨(R Z1733 u42 42),(R Z5105 u26 26),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2738 113),Z6094,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z748 79),Z4676,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1946 u40 40),(R Z5342 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2940 113),Z6444,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3763,(R Z7441 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3828,(R (R Z7598 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z785 79),Z4728,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2002 u40 40),(R Z5381 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z2997 106),Z6538,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z262,(R Z4060 u86 86),(R (R Z7797 u40 40) u104 104),Z262⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4874,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2302,(R Z5563 u26 26),Z2302,Z2302⟩,⟨Z3210,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z449 65),(R Z4292 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,Z5013,Z1493,Z1493⟩,⟨(R u113 Z2538 113),Z5802,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,Z7120,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z647 79),Z4468,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1810,Z5153,Z1810,Z1810⟩,⟨Z2791,(R Z6156 u110 110),Z2791,Z2791⟩,⟨Z3632,(R (R Z7288 u82 82) u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R (R Z7656 u92 92) u110 110),(R u65 Z32 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4750,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u106 Z2112 106),(R Z5410 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3037 63),Z6628,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z296 u86 86),Z4106,(R (R (R (R Z7827 u40 40) u104 104) u110 110) u116 116),(R Z296 u86 86)⟩,⟨Z1283,Z4911,Z1283,Z1283⟩,⟨Z2352,Z5594,Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R (R Z6978 u92 92) u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4334,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1525 u26 26),Z5035,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R (R Z2593 u82 82) u116 116),Z5829,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3456,(R Z7159 u110 110),Z3456,Z3456⟩⟩,⟨⟨Z695,Z4556,Z695,Z695⟩,⟨Z1879,Z5183,Z1879,Z1879⟩,⟨(R u127 Z2834 127),(R Z6232 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,(R (R (R Z7339 u83 83) u92 92) u110 110),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3974,(R Z7693 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1064,(R Z4795 u86 86),Z1064,Z1064⟩,⟨Z2189,Z5471,Z2189,Z2189⟩,⟨(R Z3094 u44 44),(R Z6658 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),Z4142,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1344,(R Z4950 u86 86),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5668,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7012 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4374 u26 26),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z5079 u86 86),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R Z2670 u20 20),(R Z6054 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3506,(R (R Z7227 u82 82) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z728 15),Z4612,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R Z5326 u86 86),Z1923,Z1923⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6323 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3739,(R Z7411 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4018,(R (R (R Z7750 u40 40) u104 104) u110 110),(R u1 Z201 1)⟩,⟨Z1096,(R Z4825 u26 26),Z1096,Z1096⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5528 u26 26),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3163 127),(R Z6897 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4186,(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1452,(R Z4976 u26 26),Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z5764,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4416 u26 26),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1737 u42 42),(R Z5111 u26 26),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2745 113),Z6112,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,(R Z7256 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z752 79),Z4692,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1957,(R Z5348 u86 86),Z1957,Z1957⟩,⟨(R u113 Z2952 113),(R Z6456 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3771,Z7451,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R Z7633 u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R Z4735 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2025 u104 104),(R Z5386 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3003 106),Z6546,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z268,Z4072,(R (R Z7802 u40 40) u104 104),Z268⟩,⟨(R Z1256 u26 26),Z4890,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2317,(R Z5574 u26 26),Z2317,Z2317⟩,⟨Z3218,Z6935,Z3218,Z3218⟩⟩,⟨⟨Z459,(R Z4300 u86 86),Z459,Z459⟩,⟨Z1497,Z5019,Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z5807,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R (R Z7130 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),Z4482,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1815,Z5157,Z1815,Z1815⟩,⟨(R Z2801 u86 86),Z6166,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3639,(R Z7292 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u1 Z42 1)⟩,⟨(R Z939 u20 20),Z4759,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2135,(R Z5414 u86 86),Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R (R (R Z6638 u40 40) u104 104) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z300,Z4114,(R (R (R Z7831 u40 40) u104 104) u116 116),Z300⟩,⟨Z1320,Z4919,Z1320,Z1320⟩,⟨Z2362,Z5614,Z2362,Z2362⟩,⟨(R u127 Z3248 127),(R (R Z6985 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z499,Z4346,Z499,Z499⟩,⟨Z1545,Z5047,Z1545,Z1545⟩,⟨(R u49 Z2609 49),Z5864,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3464,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3464,Z3464⟩⟩,⟨⟨Z708,Z4576,Z708,Z708⟩,⟨Z1896,Z5187,Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,(R Z7351 u83 83),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R Z3986 u86 86),Z7710,(R u84 (R u68 Z173 68) 84)⟩,⟨(R Z1072 u86 86),Z4803,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2214 u44 44),Z5504,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6690 u110 110) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),Z4156,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1361,Z4956,Z1361,Z1361⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5675,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4388 u26 26),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5085 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6068,Z2700,Z2700⟩,⟨Z3528,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z739 15),Z4628,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1931,(R (R Z5331 u26 26) u86 86),Z1931,Z1931⟩,⟨Z2912,(R Z6334 u110 110),Z2912,Z2912⟩,⟨Z3746,(R Z7423 u92 92),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4030,(R Z7764 u110 110),(R u65 Z225 65)⟩,⟨Z1141,Z4839,Z1141,Z1141⟩,⟨(R u108 Z2278 108),(R Z5543 u26 26),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3175,(R (R Z6905 u82 82) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4258 u26 26) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1465,Z4982,Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z5778,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3316 u96 96),(R (R Z7050 u82 82) u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4430,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u106 Z1755 106),Z5117,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2767,Z6128,Z2767,Z2767⟩,⟨Z3595,(R (R Z7268 u82 82) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z757 79),Z4700,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5353 u86 86),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u113 Z2958 113),(R Z6470 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3794,(R (R (R Z7470 u40 40) u104 104) u110 110),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R Z7641 u92 92),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4741,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z5392 u86 86),Z2083,Z2083⟩,⟨(R u106 Z3008 106),Z6562,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z275,Z4084,(R Z7813 u110 110),Z275⟩,⟨Z1264,Z4897,Z1264,Z1264⟩,⟨Z2338,(R Z5579 u26 26),Z2338,Z2338⟩,⟨(R Z3226 u110 110),Z6945,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4308 u86 86),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u32 Z1503 32),Z5024,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2547 49),Z5811,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R (R Z7145 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z671,Z4494,Z671,Z671⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),Z5162,(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨(R Z2805 u86 86),(R Z6200 u82 82),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3654,(R (R (R Z7300 u40 40) u83 83) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3885,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1025,(R Z4784 u86 86),Z1025,Z1025⟩,⟨(R u106 Z2170 106),(R Z5421 u26 26),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3062 127),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4126 u86 86),(R (R Z7849 u110 110) u116 116),(R u15 Z314 15)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4939 u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R Z2369 u42 42),Z5621,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3252 127),Z6991,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4354,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1551 u86 86),Z5053,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2645 u83 83) u116 116),Z5869,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3489,(R (R Z7190 u82 82) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z718,Z4588,Z718,Z718⟩,⟨Z1901,Z5191,Z1901,Z1901⟩,⟨(R u127 Z2852 127),(R Z6302 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3704,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z3994 u26 26),(R (R Z7716 u40 40) u104 104),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1082,(R Z4814 u26 26),Z1082,Z1082⟩,⟨(R u108 Z2224 108),(R Z5512 u26 26),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3136 63),Z6710,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4170,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R Z1390 u92 92),Z4964,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2478 u40 40),Z5700,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3269 63),(R Z7024 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4404 u26 26),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5093,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z6078,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R (R Z7245 u82 82) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z744 79),Z4640,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1941,(R (R Z5336 u26 26) u86 86),Z1941,Z1941⟩,⟨(R u49 Z2921 49),Z6412,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3759,(R (R Z7431 u92 92) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4040,(R Z7773 u116 116),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),Z4859,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5550 u26 26),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3196,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z423 1),(R Z4268 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1471 u31 31),Z4988,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2530 113),Z5783,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R (R Z7075 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4450,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1770,Z5125,Z1770,Z1770⟩,⟨Z2774,Z6138,Z2774,Z2774⟩,⟨Z3613,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4710,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5361 u86 86),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z2986 u42 42),Z6504,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3800,(R Z7476 u116 116),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R Z7567 u92 92),(R u1 Z4 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4720,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1998 u40 40),(R Z5378 u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6526,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z247,Z4050,(R Z7784 u116 116),Z247⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4870,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2293 108),(R Z5556 u26 26),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3201,(R Z6917 u83 83),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z441 65),(R Z4282 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1482,Z4999,Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z5788,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z634 15),Z4462,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1797,Z5137,Z1797,Z1797⟩,⟨Z2782,Z6146,Z2782,Z2782⟩,⟨Z3618,(R (R Z7280 u82 82) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R (R Z7649 u92 92) u116 116),(R u65 Z28 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4747,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z2107 u42 42),(R Z5406 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,(R (R Z6604 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z291,Z4100,(R (R (R Z7820 u40 40) u104 104) u116 116),Z291⟩,⟨Z1274,(R Z4905 u86 86),Z1274,Z1274⟩,⟨Z2347,(R Z5584 u26 26),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R Z6974 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4322,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u32 Z1515 32),Z5031,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2572 113),Z5816,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3437,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z692,Z4506,Z692,Z692⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5178,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u63 Z2815 63),(R Z6212 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3670,(R (R Z7335 u83 83) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R Z3911 u86 86),(R Z7687 u92 92),Z88⟩,⟨Z1046,(R Z4790 u86 86),Z1046,Z1046⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5441,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3084,(R (R Z6650 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z328 79),(R Z4136 u26 26),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z4947 u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5650,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7006 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4364,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z5075 u86 86),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨Z2664,(R Z6034 u82 82),Z2664,Z2664⟩,⟨Z3498,(R Z7200 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R Z723 u110 110),Z4606,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1919,(R Z5319 u86 86),Z1919,Z1919⟩,⟨(R (R Z2882 u24 24) u40 40),Z6310,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3722,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4004,(R (R Z7734 u40 40) u104 104),(R u68 Z189 68)⟩,⟨Z1093,(R Z4822 u26 26),Z1093,Z1093⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5523 u26 26),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3153 127),Z6893,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4180,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u32 Z1413 32),(R Z4973 u26 26),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2510 49),Z5758,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7034 u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4413 u26 26),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1734 u42 42),(R Z5106 u26 26),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2739 113),Z6098,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,(R (R Z7253 u82 82) u110 110),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z749 79),Z4680,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1947 u40 40),(R Z5343 u86 86),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2943 113),Z6446,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3764,Z7442,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),Z4730,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,(R Z5382 u86 86),Z2015,Z2015⟩,⟨Z2998,(R (R Z6542 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z263,Z4062,(R (R (R Z7799 u40 40) u104 104) u110 110),Z263⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4875,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2304,(R Z5564 u26 26),Z2304,Z2304⟩,⟨Z3212,(R Z6930 u83 83),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z450 65),(R Z4294 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,Z5015,Z1494,Z1494⟩,⟨(R u113 Z2540 113),Z5803,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,(R (R Z7121 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),Z4474,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1812,Z5154,Z1812,Z1812⟩,⟨Z2793,(R Z6158 u116 116),Z2793,Z2793⟩,⟨Z3633,(R (R Z7289 u82 82) u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u65 Z34 65)⟩,⟨(R Z889 u26 26),(R Z4752 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u106 Z2113 106),(R Z5411 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3045 127),(R (R Z6630 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4107,(R (R (R Z7828 u40 40) u104 104) u110 110),(R Z297 u86 86)⟩,⟨Z1285,Z4912,Z1285,Z1285⟩,⟨Z2356,Z5608,Z2356,Z2356⟩,⟨(R u63 Z3241 63),(R (R Z6979 u92 92) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z496,Z4336,Z496,Z496⟩,⟨Z1532,Z5042,Z1532,Z1532⟩,⟨Z2594,Z5832,Z2594,Z2594⟩,⟨Z3458,(R Z7168 u110 110),Z3458,Z3458⟩⟩,⟨⟨Z702,Z4568,Z702,Z702⟩,⟨Z1892,Z5184,Z1892,Z1892⟩,⟨(R u127 Z2837 127),(R Z6235 u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3683,(R (R Z7341 u83 83) u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3976,Z7695,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1065,(R Z4796 u86 86),Z1065,Z1065⟩,⟨Z2203,Z5472,Z2203,Z2203⟩,⟨(R Z3096 u44 44),(R Z6662 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),Z4144,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1349,(R Z4951 u86 86),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5669,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z7015,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4376 u26 26),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R Z5082 u86 86),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R Z2671 u20 20),Z6058,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3517,(R (R Z7228 u82 82) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z730 15),Z4616,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1924,(R (R Z5327 u26 26) u86 86),Z1924,Z1924⟩,⟨(R u88 Z2889 88),(R (R Z6324 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3741,Z7412,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4020,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u1 Z211 1)⟩,⟨(R Z1100 u24 24),Z4828,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2274 108),(R Z5530 u26 26),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3164 127),(R Z6898 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4188,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1453,(R Z4977 u26 26),Z1453,Z1453⟩,⟨(R u49 Z2518 49),Z5765,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z7043 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4418 u26 26),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u106 Z1749 106),(R Z5112 u26 26),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2750,Z6118,Z2750,Z2750⟩,⟨Z3589,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z753 79),Z4694,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1960,(R Z5349 u86 86),Z1960,Z1960⟩,⟨(R u113 Z2953 113),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3773,(R (R Z7454 u40 40) u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u65 Z20 65)⟩,⟨(R Z810 u96 96),(R Z4737 u26 26),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z2027 u104 104),(R Z5387 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3004,Z6548,Z3004,Z3004⟩⟩,⟨⟨Z269,Z4074,(R Z7804 u110 110),Z269⟩,⟨(R Z1259 u26 26),Z4894,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,(R Z5575 u26 26),Z2318,Z2318⟩,⟨Z3221,(R (R Z6939 u40 40) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R Z480 u26 26),(R Z4302 u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1499,Z5020,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z5808,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R Z7133 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z659 79),Z4484,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z5159,Z1817,Z1817⟩,⟨(R Z2802 u86 86),(R (R Z6186 u82 82) u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3641,(R Z7294 u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R (R (R (R Z7669 u40 40) u92 92) u104 104) u110 110),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z4764,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5415 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z6639 u40 40) u104 104) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4116,(R (R Z7832 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1321,Z4920,Z1321,Z1321⟩,⟨Z2363,Z5615,Z2363,Z2363⟩,⟨(R u127 Z3249 127),(R Z6988 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4348,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5049,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2610 49),Z5865,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z709,Z4578,Z709,Z709⟩,⟨Z1897,Z5188,Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R (R (R Z6267 u40 40) u83 83) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R Z7354 u83 83),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R Z3988 u86 86),(R (R Z7712 u40 40) u104 104),(R u84 (R u68 Z175 68) 84)⟩,⟨(R Z1074 u86 86),Z4808,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2217 108),Z5508,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3124,(R Z6698 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),Z4158,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1364 u31 31),Z4957,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2454,Z5676,Z2454,Z2454⟩,⟨(R u63 Z3266 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4392 u26 26),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5086 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3531,(R (R Z7236 u82 82) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4634,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1932,(R (R Z5332 u26 26) u86 86),Z1932,Z1932⟩,⟨(R u49 Z2914 49),(R Z6402 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3749,(R Z7424 u92 92),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,(R Z7766 u116 116),(R u65 Z226 65)⟩,⟨Z1142,Z4844,Z1142,Z1142⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5546 u26 26),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3177,(R Z6906 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4260 u26 26) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1468 u31 31),Z4983,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2527 113),Z5779,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z7051 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z602 68),Z4432,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u106 Z1756 106),Z5118,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2768,Z6130,Z2768,Z2768⟩,⟨Z3598,(R (R Z7269 u82 82) u116 116),Z3598,Z3598⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨(R Z1973 u104 104),(R Z5354 u86 86),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2961,(R (R Z6478 u92 92) u110 110),Z2961,Z2961⟩,⟨Z3795,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R Z7642 u92 92),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4742,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,(R Z5393 u86 86),Z2095,Z2095⟩,⟨Z3009,Z6566,Z3009,Z3009⟩⟩,⟨⟨Z277,Z4086,(R Z7814 u110 110),Z277⟩,⟨Z1265,Z4898,Z1265,Z1265⟩,⟨(R Z2342 u110 110),(R Z5580 u26 26),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3227 u110 110),Z6960,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4310 u86 86),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u32 Z1504 32),Z5025,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2548 49),Z5812,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R Z7148 u110 110),Z3420,Z3420⟩⟩,⟨⟨Z688,Z4496,Z688,Z688⟩,⟨(R (R Z1842 u4 4) u44 44),Z5163,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2806,(R Z6204 u82 82),Z2806,Z2806⟩,⟨Z3656,(R Z7305 u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3886,(R (R (R Z7682 u92 92) u110 110) u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1027,(R (R Z4785 u26 26) u86 86),Z1027,Z1027⟩,⟨(R u106 Z2171 106),(R Z5422 u26 26),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3063 127),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4128 u86 86),(R (R Z7850 u110 110) u116 116),(R u15 Z315 15)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4940 u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2370 u42 42),Z5623,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3253 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4356,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5054,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2652,Z5870,Z2652,Z2652⟩,⟨Z3491,(R Z7191 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R Z719 u110 110),Z4590,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1905,Z5192,Z1905,Z1905⟩,⟨Z2855,(R Z6303 u92 92),Z2855,Z2855⟩,⟨Z3706,(R Z7368 u83 83),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R Z3996 u26 26),(R (R Z7717 u40 40) u104 104),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1083,(R Z4816 u26 26),Z1083,Z1083⟩,⟨(R u108 Z2225 108),(R Z5517 u26 26),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3138 63),Z6712,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4172,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z4966 u26 26),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5702,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),Z7026,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4406 u26 26),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5099,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z6080,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R Z7246 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z745 79),Z4644,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1942,(R (R Z5337 u26 26) u86 86),Z1942,Z1942⟩,⟨(R u49 Z2927 49),Z6426,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3760,(R Z7432 u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4042,(R (R Z7776 u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),Z4864,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5551 u26 26),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3197,(R Z6911 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z426 1),(R Z4274 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,Z4990,Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z5784,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7079 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z618,Z4452,Z618,Z618⟩,⟨Z1782,Z5128,Z1782,Z1782⟩,⟨Z2775,Z6140,Z2775,Z2775⟩,⟨Z3614,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z762 15),Z4712,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R Z5362 u86 86),Z1977,Z1977⟩,⟨(R Z2987 u26 26),(R (R Z6506 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3810,(R (R Z7483 u110 110) u116 116),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z4724,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1999 u40 40),(R Z5379 u86 86),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2992,Z6530,Z2992,Z2992⟩⟩,⟨⟨Z259,Z4052,(R (R Z7791 u110 110) u116 116),Z259⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4871,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2295,(R Z5557 u26 26),Z2295,Z2295⟩,⟨Z3203,(R (R Z6920 u83 83) u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z446 65),(R Z4284 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,Z5001,Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z5791,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3376,(R (R Z7114 u92 92) u110 110),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z645 79),Z4464,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,Z5148,Z1798,Z1798⟩,⟨Z2787,Z6148,Z2787,Z2787⟩,⟨Z3619,(R Z7282 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R Z7651 u92 92),(R u65 Z29 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4748,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z2108 u42 42),(R Z5408 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),Z6608,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4104,(R (R Z7821 u40 40) u104 104),(R Z294 u86 86)⟩,⟨Z1277,(R Z4907 u26 26),Z1277,Z1277⟩,⟨Z2350,(R Z5585 u26 26),Z2350,Z2350⟩,⟨(R u63 Z3235 63),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z491,Z4324,Z491,Z491⟩,⟨(R u32 Z1516 32),Z5033,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2573 113),Z5824,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3439,(R (R Z7156 u40 40) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z693,Z4510,Z693,Z693⟩,⟨Z1871,Z5179,Z1871,Z1871⟩,⟨(R u63 Z2821 63),(R (R Z6218 u82 82) u110 110),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3672,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,Z7689,(R u1 Z104 1)⟩,⟨Z1048,(R Z4791 u86 86),Z1048,Z1048⟩,⟨(R u106 Z2182 106),Z5464,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3086,(R (R Z6651 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z331 79),Z4138,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R Z4948 u86 86),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5652,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4366,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z5076 u86 86),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨Z2668,Z6050,Z2668,Z2668⟩,⟨Z3500,(R (R Z7215 u82 82) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),Z4608,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1920,(R Z5323 u86 86),Z1920,Z1920⟩,⟨(R (R Z2883 u24 24) u40 40),Z6320,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3733,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,Z4012,(R (R Z7741 u40 40) u104 104),Z194⟩,⟨Z1094,(R Z4823 u26 26),Z1094,Z1094⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5524 u26 26),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3154 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4182,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4974 u26 26),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2511 49),Z5759,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),(R Z7035 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4414 u26 26),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1735,(R Z5107 u26 26),Z1735,Z1735⟩,⟨(R u113 Z2743 113),(R Z6102 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,(R (R Z7254 u82 82) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z750 79),Z4684,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1948 u40 40),(R Z5344 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2946 113),(R Z6450 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3765,Z7443,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R (R Z7617 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z4732,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2016,(R Z5384 u86 86),Z2016,Z2016⟩,⟨(R u106 Z3001 106),(R (R Z6543 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z264,(R Z4068 u26 26),(R (R (R Z7800 u40 40) u104 104) u116 116),Z264⟩,⟨Z1235,Z4878,Z1235,Z1235⟩,⟨Z2312,(R Z5565 u26 26),Z2312,Z2312⟩,⟨Z3214,Z6933,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z452 65),(R Z4296 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,Z5017,Z1495,Z1495⟩,⟨Z2541,Z5805,Z2541,Z2541⟩,⟨Z3393,Z7122,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z656 79),Z4476,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1813,Z5155,Z1813,Z1813⟩,⟨Z2796,Z6162,Z2796,Z2796⟩,⟨Z3635,(R (R Z7290 u82 82) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R (R Z7663 u92 92) u110 110),(R u1 Z40 1)⟩,⟨Z934,(R Z4754 u26 26),Z934,Z934⟩,⟨(R u106 Z2115 106),(R Z5412 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3049 127),(R (R Z6631 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4108,(R (R (R Z7829 u40 40) u104 104) u110 110),(R Z298 u86 86)⟩,⟨Z1286,Z4917,Z1286,Z1286⟩,⟨Z2357,Z5611,Z2357,Z2357⟩,⟨(R u63 Z3244 63),(R Z6980 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z497,Z4338,Z497,Z497⟩,⟨Z1533,Z5045,Z1533,Z1533⟩,⟨(R u49 Z2597 49),Z5837,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R Z7170 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z703,Z4572,Z703,Z703⟩,⟨Z1893,Z5185,Z1893,Z1893⟩,⟨(R u127 Z2840 127),(R Z6260 u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,(R (R Z7342 u83 83) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R (R Z7698 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R Z4797 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2204,Z5476,Z2204,Z2204⟩,⟨(R u108 Z3100 108),Z6668,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4152,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1355,(R Z4952 u26 26),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5670,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4384 u26 26),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1659,(R Z5083 u86 86),Z1659,Z1659⟩,⟨(R Z2672 u20 20),Z6059,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3519,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z732 15),Z4618,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1929,(R (R Z5328 u26 26) u86 86),Z1929,Z1929⟩,⟨(R u88 Z2900 88),Z6326,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3742,(R (R Z7416 u40 40) u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4026,(R (R Z7752 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R Z1102 u24 24),Z4834,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u108 Z2275 108),(R Z5531 u26 26),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3165 127),(R (R Z6901 u82 82) u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4254 u86 86),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1454,(R Z4978 u26 26),Z1454,Z1454⟩,⟨(R u49 Z2524 49),Z5766,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4420 u26 26),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1750,(R Z5113 u26 26),Z1750,Z1750⟩,⟨Z2753,Z6120,Z2753,Z2753⟩,⟨Z3591,(R Z7263 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z754 79),Z4696,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1969,(R Z5350 u86 86),Z1969,Z1969⟩,⟨(R u113 Z2955 113),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3774,(R (R Z7461 u40 40) u104 104),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3843,(R Z7637 u92 92),(R u65 Z21 65)⟩,⟨Z811,Z4738,Z811,Z811⟩,⟨(R Z2028 u104 104),(R Z5388 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3006,(R Z6554 u110 110),Z3006,Z3006⟩⟩,⟨⟨Z270,Z4076,Z7807,Z270⟩,⟨(R Z1260 u26 26),Z4895,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,(R Z5576 u26 26),Z2319,Z2319⟩,⟨(R Z3224 u110 110),(R Z6943 u116 116),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4304 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1500,Z5021,Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z5809,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,Z7135,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z660 79),Z4490,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1818,Z5160,Z1818,Z1818⟩,⟨(R Z2803 u86 86),(R Z6190 u82 82),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3642,(R (R Z7295 u83 83) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),Z4766,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5416 u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z6640 u40 40) u104 104) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4118,(R Z7838 u110 110),(R u15 Z308 15)⟩,⟨Z1324,(R Z4937 u86 86),Z1324,Z1324⟩,⟨Z2364,Z5616,Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R Z6989 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4350,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5051,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),Z5867,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R (R Z7186 u82 82) u83 83),Z3467,Z3467⟩⟩,⟨⟨Z711,Z4580,Z711,Z711⟩,⟨Z1899,Z5189,Z1899,Z1899⟩,⟨(R u127 Z2849 127),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3701,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3990,(R (R (R Z7714 u40 40) u104 104) u110 110),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1075,Z4811,Z1075,Z1075⟩,⟨(R u108 Z2219 108),(R Z5509 u26 26),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3127 63),(R Z6702 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,Z4160,Z349,Z349⟩,⟨(R (R Z1388 u83 83) u92 92),Z4962,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R (R Z2475 u40 40) u44 44),Z5679,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4400 u26 26),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5087 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R (R Z7237 u82 82) u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z742 79),Z4636,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1933,(R (R Z5334 u26 26) u86 86),Z1933,Z1933⟩,⟨(R u49 Z2917 49),Z6406,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3756,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,(R Z7767 u116 116),(R u65 Z227 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4847,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5547 u26 26),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3194,(R Z6907 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z414 1),(R Z4262 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1469 u31 31),Z4986,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2528 113),Z5780,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R (R Z7056 u83 83) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z604 108),Z4440,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1761,Z5123,Z1761,Z1761⟩,⟨Z2769,Z6132,Z2769,Z2769⟩,⟨Z3601,(R Z7270 u82 82),Z3601,Z3601⟩⟩,⟨⟨(R u15 Z759 15),Z4706,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5359 u86 86),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2965,(R Z6492 u92 92),Z2965,Z2965⟩,⟨Z3797,(R (R Z7472 u40 40) u104 104),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R Z7644 u92 92),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4743,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,(R Z5395 u86 86),Z2096,Z2096⟩,⟨(R u106 Z3010 106),Z6568,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z282,Z4088,(R Z7815 u116 116),Z282⟩,⟨Z1267,Z4899,Z1267,Z1267⟩,⟨(R Z2343 u110 110),(R Z5581 u26 26),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3228 u110 110),(R (R Z6964 u40 40) u104 104),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4314 u26 26),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1509,Z5026,Z1509,Z1509⟩,⟨(R u49 Z2549 49),Z5813,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,Z7150,Z3432,Z3432⟩⟩,⟨⟨Z689,Z4498,Z689,Z689⟩,⟨(R u108 Z1846 108),Z5164,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u63 Z2808 63),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3661,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3895,(R (R Z7683 u92 92) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1032,(R Z4786 u86 86),Z1032,Z1032⟩,⟨(R u106 Z2172 106),(R Z5427 u26 26),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3068,(R (R Z6646 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z317 15),Z4130,(R Z7852 u116 116),(R u15 Z317 15)⟩,⟨(R Z1337 u92 92),(R Z4942 u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2371 u42 42),Z5630,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3254 127),(R Z6997 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4358,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5055,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2655,Z5871,Z2655,Z2655⟩,⟨Z3493,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R Z720 u110 110),Z4592,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1906,(R (R Z5313 u26 26) u86 86),Z1906,Z1906⟩,⟨Z2859,Z6306,Z2859,Z2859⟩,⟨Z3716,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z3998,(R Z7728 u110 110),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1084,(R Z4817 u26 26),Z1084,Z1084⟩,⟨Z2229,(R Z5518 u26 26),Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R Z6884 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4174,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u32 Z1400 32),(R Z4969 u26 26),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u108 Z2499 108),Z5703,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7031 u110 110) u116 116),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z562,(R Z4408 u26 26),Z562,Z562⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5102 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6086 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3555,(R Z7247 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z746 79),Z4646,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1943,(R (R Z5338 u26 26) u86 86),Z1943,Z1943⟩,⟨(R u49 Z2930 49),Z6428,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3761,Z7436,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4044,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u65 Z238 65)⟩,⟨(R u88 Z1165 88),Z4865,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5553 u26 26),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3198,(R (R Z6913 u82 82) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z434 65),(R Z4276 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1479,Z4992,Z1479,Z1479⟩,⟨(R u113 Z2532 113),Z5785,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z7103 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z621 15),Z4454,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1788,Z5129,Z1788,Z1788⟩,⟨Z2776,(R (R Z6142 u40 40) u104 104),Z2776,Z2776⟩,⟨Z3615,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z763 15),Z4714,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1989,(R Z5373 u86 86),Z1989,Z1989⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6508 u40 40) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3811,(R Z7484 u110 110),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R (R Z7590 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4726,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z2001 u40 40),(R Z5380 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2995,Z6536,Z2995,Z2995⟩⟩,⟨⟨Z261,(R Z4058 u86 86),(R Z7792 u110 110),Z261⟩,⟨(R u88 Z1218 88),Z4872,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2300,(R Z5558 u26 26),Z2300,Z2300⟩,⟨Z3208,(R Z6921 u83 83),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z447 65),(R Z4290 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,Z5012,Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z5792,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,Z7119,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z646 79),Z4466,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,Z5152,Z1808,Z1808⟩,⟨Z2790,(R Z6154 u110 110),Z2790,Z2790⟩,⟨Z3620,(R (R (R Z7287 u82 82) u110 110) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),Z4749,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z2110 106),(R Z5409 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),Z6626,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z295,Z4105,(R (R Z7822 u40 40) u104 104),Z295⟩,⟨Z1282,Z4908,Z1282,Z1282⟩,⟨Z2351,(R Z5586 u26 26),Z2351,Z2351⟩,⟨(R u63 Z3237 63),(R Z6976 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4330,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1520,Z5034,Z1520,Z1520⟩,⟨(R u113 Z2575 113),Z5828,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R (R Z7157 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z694,Z4512,Z694,Z694⟩,⟨Z1873,Z5180,Z1873,Z1873⟩,⟨(R u63 Z2826 63),(R Z6226 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3677,(R (R Z7337 u83 83) u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3934,(R (R Z7690 u40 40) u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1063,(R Z4794 u86 86),Z1063,Z1063⟩,⟨(R (R u106 Z2187 106) u110 110),Z5469,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3092 u44 44),(R (R Z6652 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),Z4140,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,(R Z4949 u86 86),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5663,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z7010,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4368,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5078 u86 86),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2669 u20 20),Z6052,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3505,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),Z4610,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1922,(R Z5325 u86 86),Z1922,Z1922⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6322 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3735,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4014,(R (R Z7748 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1095,(R Z4824 u26 26),Z1095,Z1095⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5527 u26 26),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3162 127),Z6895,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u68 Z390 68),Z4184,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1447,(R Z4975 u26 26),Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z5760,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),Z7036,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4415 u26 26),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1736 u42 42),(R Z5110 u26 26),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2744 113),(R Z6104 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,(R Z7255 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z751 79),Z4688,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1956,(R Z5347 u86 86),Z1956,Z1956⟩,⟨(R u113 Z2947 113),(R Z6454 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3769,(R (R Z7446 u40 40) u104 104),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R Z7620 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z791 79),Z4733,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2024 u104 104),(R Z5385 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3002,(R (R Z6544 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z267,Z4070,(R (R Z7801 u40 40) u104 104),Z267⟩,⟨Z1247,Z4879,Z1247,Z1247⟩,⟨Z2314,(R Z5573 u26 26),Z2314,Z2314⟩,⟨Z3216,(R Z6934 u92 92),Z3216,Z3216⟩⟩,⟨⟨Z455,(R Z4298 u86 86),Z455,Z455⟩,⟨Z1496,Z5018,Z1496,Z1496⟩,⟨(R u49 Z2542 49),Z5806,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z7124 u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),Z4478,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1814,Z5156,Z1814,Z1814⟩,⟨Z2800,Z6164,Z2800,Z2800⟩,⟨Z3637,(R (R Z7291 u82 82) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R (R Z7664 u92 92) u116 116),(R u1 Z41 1)⟩,⟨Z935,Z4758,Z935,Z935⟩,⟨(R u106 Z2116 106),(R Z5413 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3050 127),(R (R Z6632 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4112,(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z299 u86 86)⟩,⟨Z1287,Z4918,Z1287,Z1287⟩,⟨Z2358,Z5613,Z2358,Z2358⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6981 u92 92),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4340,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1536,Z5046,Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z5863,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,(R (R Z7173 u82 82) u83 83),Z3462,Z3462⟩⟩,⟨⟨Z705,Z4574,Z705,Z705⟩,⟨Z1894,Z5186,Z1894,Z1894⟩,⟨(R u127 Z2841 127),(R Z6264 u83 83),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3980,(R Z7708 u110 110),(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),(R Z4798 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2212 u44 44),Z5477,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3109 108),Z6670,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4154,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1356,Z4953,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5671,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,(R (R (R Z7018 u40 40) u104 104) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z544 79),(R Z4386 u26 26),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5084 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u20 20),Z6062,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3527,(R (R (R Z7234 u82 82) u92 92) u110 110),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z735 15),Z4620,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1930,(R (R Z5330 u26 26) u86 86),Z1930,Z1930⟩,⟨(R (R Z2906 u104 104) u116 116),Z6328,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3745,Z7421,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4028,(R (R Z7753 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1129,Z4836,Z1129,Z1129⟩,⟨(R u108 Z2277 108),(R Z5542 u26 26),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3166 127),(R Z6902 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z406,(R Z4256 u86 86),Z406,Z406⟩,⟨Z1456,Z4981,Z1456,Z1456⟩,⟨(R u113 Z2525 113),Z5776,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),(R (R Z7049 u82 82) u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4422,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u106 Z1752 106),(R Z5114 u26 26),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2756,(R Z6122 u92 92),Z2756,Z2756⟩,⟨Z3594,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z755 79),Z4698,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5351 u86 86),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u113 Z2956 113),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3793,Z7466,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R (R Z7639 u92 92) u110 110),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4739,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R Z5389 u86 86),Z2029,Z2029⟩,⟨(R u106 Z3007 106),(R Z6558 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z272,Z4082,(R (R Z7812 u110 110) u116 116),Z272⟩,⟨Z1262,Z4896,Z1262,Z1262⟩,⟨Z2321,(R Z5577 u26 26),Z2321,Z2321⟩,⟨Z3225,Z6944,Z3225,Z3225⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4306 u86 86),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u32 Z1502 32),Z5023,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2546 49),Z5810,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R (R Z7138 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z669,Z4492,Z669,Z669⟩,⟨Z1821,Z5161,Z1821,Z1821⟩,⟨(R Z2804 u86 86),(R Z6196 u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3649,(R Z7296 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u1 Z45 1)⟩,⟨Z1023,Z4767,Z1023,Z1023⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5417 u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4120,(R Z7841 u116 116),(R u15 Z309 15)⟩,⟨Z1333,(R (R Z4938 u26 26) u86 86),Z1333,Z1333⟩,⟨Z2368,Z5620,Z2368,Z2368⟩,⟨(R u127 Z3251 127),Z6990,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z502,Z4352,Z502,Z502⟩,⟨(R (R Z1550 u86 86) u96 96),Z5052,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),Z5868,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R Z7189 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z714,Z4584,Z714,Z714⟩,⟨Z1900,Z5190,Z1900,Z1900⟩,⟨(R u127 Z2850 127),Z6299,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R Z7360 u83 83),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3992,(R (R (R Z7715 u40 40) u104 104) u116 116),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1081,(R Z4813 u26 26),Z1081,Z1081⟩,⟨(R u108 Z2223 108),(R Z5511 u26 26),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3128 63),(R Z6706 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,Z4168,Z353,Z353⟩,⟨(R (R Z1389 u83 83) u92 92),Z4963,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z2477 u44 44),Z5683,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7023 u110 110),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4402 u26 26),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5092,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z743 79),Z4638,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,(R (R Z5335 u26 26) u86 86),Z1934,Z1934⟩,⟨(R u49 Z2920 49),Z6410,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3758,(R (R Z7430 u92 92) u110 110),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4036,(R (R Z7769 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4848,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5548 u26 26),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3195,(R Z6909 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z415 1),(R Z4266 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1470 u31 31),Z4987,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2529 113),Z5782,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4448,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1765,Z5124,Z1765,Z1765⟩,⟨Z2773,Z6136,Z2773,Z2773⟩,⟨Z3602,(R Z7271 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z760 15),Z4708,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1975 u110 110),(R Z5360 u86 86),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2966,Z6494,Z2966,Z2966⟩,⟨Z3799,(R (R Z7473 u40 40) u104 104),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4745,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2104 u42 42),(R Z5396 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3011 106),(R (R Z6576 u40 40) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z284,Z4092,(R Z7816 u116 116),Z284⟩,⟨Z1268,Z4900,Z1268,Z1268⟩,⟨(R Z2344 u110 110),(R Z5582 u26 26),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3229 u110 110),(R Z6971 u92 92),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z486,(R Z4316 u26 26),Z486,Z486⟩,⟨Z1510,Z5027,Z1510,Z1510⟩,⟨(R u49 Z2550 49),Z5814,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3433,(R (R Z7152 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z690,Z4500,Z690,Z690⟩,⟨(R u68 Z1848 68),Z5168,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u63 Z2811 63),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3665,(R (R Z7332 u83 83) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3898,(R (R Z7684 u92 92) u110 110),(R u65 Z66 65)⟩,⟨Z1044,(R Z4787 u86 86),Z1044,Z1044⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5429 u26 26),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3071,(R (R Z6647 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z318 15),Z4132,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4943 u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2373 u42 42),Z5647,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3255 127),Z6999,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z506,Z4360,Z506,Z506⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5056,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,Z5872,Z2658,Z2658⟩,⟨Z3495,(R (R Z7198 u82 82) u110 110),Z3495,Z3495⟩⟩,⟨⟨(R Z721 u110 110),Z4600,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1912,(R Z5317 u86 86),Z1912,Z1912⟩,⟨(R Z2880 u40 40),Z6307,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3719,(R Z7375 u83 83),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4000,(R Z7730 u116 116),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1085,(R Z4818 u26 26),Z1085,Z1085⟩,⟨Z2230,(R Z5519 u26 26),Z2230,Z2230⟩,⟨(R u127 Z3151 127),(R Z6889 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4176,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R u32 Z1401 32),(R Z4970 u26 26),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2504 u104 104) u110 110),Z5753,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3272 63),(R Z7032 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z565,(R Z4410 u26 26),Z565,Z565⟩,⟨Z1712,(R Z5103 u26 26),Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R Z6090 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3559,(R Z7249 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z747 79),Z4648,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1944,(R (R Z5339 u26 26) u86 86),Z1944,Z1944⟩,⟨(R u49 Z2932 49),(R Z6434 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3762,(R (R Z7437 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4046,(R (R Z7780 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1171,Z4866,Z1171,Z1171⟩,⟨(R u108 Z2285 108),(R Z5554 u26 26),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3199,(R (R Z6914 u82 82) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z437 65),(R Z4278 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1480,Z4993,Z1480,Z1480⟩,⟨(R u113 Z2533 113),Z5786,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R Z7107 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z622 15),Z4456,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,Z5135,Z1789,Z1789⟩,⟨Z2778,(R (R Z6143 u40 40) u104 104),Z2778,Z2778⟩,⟨Z3616,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4716,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1990,(R Z5374 u86 86),Z1990,Z1990⟩,⟨(R (R Z2989 u26 26) u42 42),Z6512,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3813,(R Z7486 u116 116),Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34370 ok34370)
